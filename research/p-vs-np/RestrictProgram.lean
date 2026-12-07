import TM2FiniteAlphabet
import MultistackCnf

/-!
# Restrict TM2 statements to their supported stack alphabets

AI agents by Baris Ari

Every push has a membership proof and each read forgets that proof. The bounded
interpreter commutes with forgetting membership, including when a push overflows.
-/

namespace OMA.S_opg_p_vs_np.CookLevinVerifierCnf

open Turing TM2Tableau TM2FiniteAlphabet
open Function (update)

section Restriction

variable {K Λ σ : Type} {Γ : K → Type} [DecidableEq K]
variable {A : ∀ k, Finset (Γ k)} {w : ℕ}

/-- A statement writes only symbols in the restricted alphabet at each push site. -/
abbrev WritesSupported (A : ∀ k, Finset (Γ k)) (q : TM2.Stmt Γ Λ σ) : Prop :=
  ∀ k f, f ∈ pushFns k q → ∀ v, f v ∈ A k

/-- Reinterpret a statement over subtypes for the exact supported stack alphabets. -/
def restrictStmt : (q : TM2.Stmt Γ Λ σ) → WritesSupported A q →
    TM2.Stmt (fun k => ↥(A k)) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v, h k f (by simp [pushFns]) v⟩)
      (restrictStmt q (fun j g hg => h j g (by by_cases e : k = j <;> simp [pushFns, e, hg])))
  | .peek k f q, h => .peek k (fun v x => f v (x.map Subtype.val)) (restrictStmt q h)
  | .pop k f q, h => .pop k (fun v x => f v (x.map Subtype.val)) (restrictStmt q h)
  | .load f q, h => .load f (restrictStmt q h)
  | .branch f q r, h => .branch f
      (restrictStmt q (fun k g hg => h k g (by simp [pushFns, hg])))
      (restrictStmt r (fun k g hg => h k g (by simp [pushFns, hg])))
  | .goto f, _ => .goto f
  | .halt, _ => .halt

/-- Forget membership certificates in all the cells of a row. -/
def eraseRow (r : Row (fun k => ↥(A k)) Λ σ w) : Row Γ Λ σ w :=
  ⟨r.label, r.state, fun k i => (r.stack k i).map Subtype.val⟩

omit [DecidableEq K] in
/-- Restricting the window alphabet distinguishes all restricted rows after erasure. -/
theorem eraseRow_injective : Function.Injective (eraseRow (A := A) (Λ := Λ) (σ := σ) (w := w)) :=
  fun _ _ h => TM2MultistackCnf.row_ext fun s => by
    cases s with
    | label => exact congrArg (fun r : Row Γ Λ σ w => r.label) h
    | state => exact congrArg (fun r : Row Γ Λ σ w => r.state) h
    | cell k i =>
      exact Option.map_injective Subtype.val_injective (congrArg (fun r => r.stack k i) h)

private theorem map_extend (f : α → β) (s : Fin w → Option α) (i : ℕ) :
    (extend s i).map f = extend (fun j => (s j).map f) i := by
  by_cases hi : i < w <;> simp [extend, hi]

private theorem map_push (f : α → β) (a : α) (s : Fin w → Option α) (i : Fin w) :
    (pushWindow a s i).map f = pushWindow (f a) (fun j => (s j).map f) i := by
  rcases i with ⟨i, hi⟩
  cases i <;> simp [pushWindow, map_extend]

private theorem map_update (s : ∀ k, Fin w → Cell (A k)) (k : K)
    (t : Fin w → Cell (A k)) :
    (fun j i => (update s k t j i).map Subtype.val) =
      update (fun j i => (s j i).map Subtype.val) k (fun i => (t i).map Subtype.val) := by
  funext j i
  by_cases e : j = k
  · subst j
    simp
  · simp [Function.update_of_ne e]

/-- Restriction preserves the exact bounded result, with the same overflow test. -/
theorem runStmt_restrict (q : TM2.Stmt Γ Λ σ) (h : WritesSupported A q)
    (v : σ) (s : ∀ k, Fin w → Cell (A k)) :
    (runStmt w (restrictStmt q h) v s).map eraseRow =
      runStmt w q v (fun k i => (s k i).map Subtype.val) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [restrictStmt, runStmt, ← map_extend Subtype.val, Option.isNone_map]
    split
    · rw [ih, map_update]
      simp only [map_push]
    · rfl
  | peek k f q ih =>
    simp only [restrictStmt, runStmt, map_extend]
    exact ih h _ _
  | pop k f q ih =>
    simp only [restrictStmt, runStmt, map_extend]
    refine (ih h _ _).trans ?_
    rw [map_update]
    simp only [popWindow, map_extend]
    rfl
  | load f q ih => exact ih h _ _
  | branch f q r ihq ihr =>
    simp only [restrictStmt, runStmt]
    split
    · exact ihq _ _ _
    · exact ihr _ _ _
  | goto f | halt => rfl

end Restriction

variable (tm : FinTM2)

/-- The original labelled program with exactly the seed and push-generated alphabets. -/
noncomputable def restrictProgram (seed : ∀ k, Finset (tm.Γ k)) (q : tm.Λ) :
    TM2.Stmt (fun k => ↥(alphabet tm seed k)) tm.Λ tm.σ :=
  letI := tm.kDecidableEq
  restrictStmt (tm.m q) (fun k _ hf v => push_mem_alphabet tm seed q k hf v)

/-- A bounded transition of the restricted program is equivalent to the original transition. -/
theorem nextRow_restrict_iff (seed : ∀ k, Finset (tm.Γ k)) {w : ℕ}
    (r t : Row (fun k => ↥(alphabet tm seed k)) tm.Λ tm.σ w) :
    letI := tm.kDecidableEq
    TM2MultistackCnf.nextRow (restrictProgram tm seed) r = some t ↔
      TM2Multistack.rowStep tm (eraseRow r) = some (eraseRow t) := by
  let inst := tm.kDecidableEq
  change @TM2MultistackCnf.nextRow _ _ _ _ _ inst (restrictProgram tm seed) r = some t ↔ _
  have h : (TM2MultistackCnf.nextRow (restrictProgram tm seed) r).map eraseRow =
      TM2Multistack.rowStep tm (eraseRow r) := by
    rcases r with ⟨_ | q, v, s⟩
    · rfl
    · exact runStmt_restrict (tm.m q) _ v s
  rw [← h]
  exact (Option.map_injective eraseRow_injective).eq_iff.symm

#print axioms runStmt_restrict
#print axioms nextRow_restrict_iff

end OMA.S_opg_p_vs_np.CookLevinVerifierCnf
