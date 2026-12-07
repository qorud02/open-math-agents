import TM2Tableau

/-!
# Whole-statement tableaux for Mathlib TM2 machines

AI agents by Baris Ari

Each row stores the label, register and bounded windows on all typed stacks. The checked
window interpreter executes the complete statement for a live label. A halted row repeats.
A uniform push budget bounds every intermediate stack, even inside a statement. The first
row comes from a fixed input prefix and a free bounded witness. The last row specifies
Mathlib's exact output configuration, including the register and the other stacks.
-/

namespace OMA.S_opg_p_vs_np.TM2Multistack

open Function Turing TM2Tableau

/-- Totalise a partial step by repeating its argument when the machine has halted. -/
def padded {S : Type} (f : S → Option S) (a : S) : S := (f a).getD a

/-- Reaching a stopped configuration within the time cap gives exactly the padded endpoint. -/
private theorem padded_iterate_iff {S : Type} (f : S → Option S) {a b : S}
    (hb : f b = none) (n : ℕ) :
    (padded f)^[n] a = b ↔ ∃ j ≤ n, (flip Option.bind f)^[j] (some a) = some b := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply]
    cases ha : f a with
    | none =>
      have hfix : padded f a = a := by simp [padded, ha]
      rw [hfix, iterate_fixed hfix]
      constructor
      · intro h
        exact ⟨0, Nat.zero_le _, congrArg some h⟩
      · rintro ⟨_ | j, _, h⟩
        · exact Option.some.inj h
        · rw [iterate_succ_apply] at h
          change (flip Option.bind f)^[j] (f a) = some b at h
          rw [ha, iterate_fixed (rfl : flip Option.bind f none = none)] at h
          contradiction
    | some c =>
      have hc : padded f a = c := by simp [padded, ha]
      rw [hc, ih]
      constructor
      · rintro ⟨j, hj, h⟩
        refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
        rw [iterate_succ_apply]
        change (flip Option.bind f)^[j] (f a) = some b
        rwa [ha]
      · rintro ⟨_ | j, hj, h⟩
        · have he : a = b := Option.some.inj h
          rw [he, hb] at ha
          contradiction
        · rw [iterate_succ_apply] at h
          change (flip Option.bind f)^[j] (f a) = some b at h
          rw [ha] at h
          exact ⟨j, Nat.le_of_succ_le_succ hj, h⟩

variable (tm : FinTM2)

/-- A uniform per-statement push bound over the machine's finite set of labels. -/
def machineBudget : ℕ := (@Finset.univ tm.Λ tm.ΛFin).sup fun q => pushBudget (tm.m q)

/-- Each actual statement uses at most the uniform push budget. -/
theorem pushBudget_le (q : tm.Λ) : pushBudget (tm.m q) ≤ machineBudget tm :=
  Finset.le_sup (f := fun l => pushBudget (tm.m l)) (@Finset.mem_univ tm.Λ tm.ΛFin q)

/-- A row transition executes a complete statement on its typed windows, or stutters. -/
def rowStep {w : ℕ} (r : Row tm.Γ tm.Λ tm.σ w) : Option (Row tm.Γ tm.Λ tm.σ w) :=
  match r.label with
  | none => some r
  | some q => runStmt w (tm.m q) r.state r.stack

/-- Any local transition from a packed configuration yields the packed actual successor. -/
theorem rowStep_sound {w : ℕ} {a : tm.Cfg} {r : Row tm.Γ tm.Λ tm.σ w}
    (ha : Fits w a.stk) (h : rowStep tm (pack w a) = some r) :
    Fits w (padded tm.step a).stk ∧ r = pack w (padded tm.step a) := by
  rcases a with ⟨_ | q, v, s⟩
  · exact ⟨ha, (Option.some.inj h).symm⟩
  · exact runStmt_sound (tm.m q) ha h

/-- The full statement fits when each starting stack has room for the largest push budget. -/
theorem rowStep_complete {w : ℕ} {a : tm.Cfg}
    (ha : ∀ k, (a.stk k).length + machineBudget tm ≤ w) :
    rowStep tm (pack w a) = some (pack w (padded tm.step a)) := by
  rcases a with ⟨_ | q, v, s⟩
  · rfl
  · exact runStmt_complete (tm.m q) (fun k =>
      (Nat.add_le_add_left (pushBudget_le tm q) _).trans (ha k))

/-- A single actual step grows each stack by at most the uniform push budget. -/
theorem padded_fits {d : ℕ} {a : tm.Cfg} (ha : Fits d a.stk) :
    Fits (d + machineBudget tm) (padded tm.step a).stk :=
  (rowStep_sound tm (fun k => (ha k).trans (Nat.le_add_right ..))
    (rowStep_complete tm (fun k => Nat.add_le_add_right (ha k) _))).1

/-- After i whole statements the stack bound has grown by at most i times the budget. -/
theorem padded_iterate_fits {d : ℕ} {a : tm.Cfg} (ha : Fits d a.stk) (i : ℕ) :
    Fits (d + i * machineBudget tm) (((padded tm.step)^[i]) a).stk := by
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    rw [iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact padded_fits tm ih

/-- Every stack is empty except for the designated input or output stack. -/
private theorem init_halt_fit {w : ℕ} {input : List (tm.Γ tm.k₀)}
    {output : List (tm.Γ tm.k₁)} (hi : input.length ≤ w) (ho : output.length ≤ w) :
    Fits w (initList tm input).stk ∧ Fits w (haltList tm output).stk := by
  constructor
  · intro k
    by_cases h : k = tm.k₀
    · subst k
      simpa [initList] using hi
    · simp [initList, h]
  · intro k
    by_cases h : k = tm.k₁
    · subst k
      simpa [haltList] using ho
    · simp [haltList, h]

/-- The tableau has n + 1 rows, exact endpoints and a whole-statement check between rows. -/
def Tableau (n w : ℕ) (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) : Prop :=
  ∃ r : Fin (n + 1) → Row tm.Γ tm.Λ tm.σ w,
    r 0 = pack w (initList tm input) ∧ r (Fin.last n) = pack w (haltList tm output) ∧
      ∀ i : Fin n, rowStep tm (r i.castSucc) = some (r i.succ)

/-- Soundness only needs the two endpoint words to fit. -/
theorem tableau_sound {n w : ℕ} {input : List (tm.Γ tm.k₀)} {output : List (tm.Γ tm.k₁)}
    (hi : input.length ≤ w) (ho : output.length ≤ w) (h : Tableau tm n w input output) :
    Nonempty (TM2OutputsInTime tm input (some output) n) := by
  obtain ⟨r, hfirst, hlast, hstep⟩ := h
  obtain ⟨hinit, hhalt⟩ := init_halt_fit tm hi ho
  let a (i : Fin (n + 1)) : TM2.Cfg tm.Γ tm.Λ tm.σ :=
    (padded tm.step)^[i.val] (initList tm input)
  have rows (i : Fin (n + 1)) : Fits w (a i).stk ∧ r i = pack w (a i) := by
    induction i using Fin.induction with
    | zero => exact ⟨hinit, hfirst⟩
    | succ i ih =>
      have h := hstep i
      rw [ih.2] at h
      have hs : a i.succ = padded tm.step (a i.castSucc) :=
        iterate_succ_apply' (padded tm.step) i.val (initList tm input)
      rw [hs]
      exact rowStep_sound tm ih.1 h
  have hend := rows (Fin.last n)
  have he := pack_injective hend.1 hhalt (hend.2.symm.trans hlast)
  have hub : tm.step (haltList tm output) = none := rfl
  obtain ⟨j, hj, h⟩ := (padded_iterate_iff tm.step hub n).mp he
  exact ⟨⟨⟨j, h⟩, hj⟩⟩

/-- Once the output is reached, every padded evaluation to the time cap ends there. -/
private theorem padded_endpoint {n : ℕ} {input : List (tm.Γ tm.k₀)} {output : List (tm.Γ tm.k₁)}
    (h : TM2OutputsInTime tm input (some output) n) :
    (padded tm.step)^[n] (initList tm input) = haltList tm output :=
  (padded_iterate_iff tm.step rfl n).mpr ⟨h.steps, h.steps_le_m, h.evals_in_steps⟩

/-- The uniform width suffices to represent any run up to the time cap, with padding. -/
theorem tableau_complete {n w : ℕ} {input : List (tm.Γ tm.k₀)} {output : List (tm.Γ tm.k₁)}
    (hw : input.length + n * machineBudget tm ≤ w)
    (h : Nonempty (TM2OutputsInTime tm input (some output) n)) : Tableau tm n w input output := by
  obtain ⟨h⟩ := h
  have hinit : Fits input.length (initList tm input).stk :=
    (init_halt_fit tm (output := []) le_rfl (Nat.zero_le _)).1
  let a (i : Fin (n + 1)) : TM2.Cfg tm.Γ tm.Λ tm.σ :=
    (padded tm.step)^[i.val] (initList tm input)
  refine ⟨fun i => pack w (a i), rfl, congrArg (pack w) (padded_endpoint tm h), fun i => ?_⟩
  change rowStep tm (pack w (a i.castSucc)) = some (pack w (a i.succ))
  have hs : a i.succ = padded tm.step (a i.castSucc) :=
    iterate_succ_apply' (padded tm.step) i.val (initList tm input)
  rw [hs]
  apply rowStep_complete
  intro k
  calc
    ((a i.castSucc).stk k).length + machineBudget tm ≤
        input.length + i.val * machineBudget tm + machineBudget tm :=
      Nat.add_le_add_right (padded_iterate_fits tm hinit i.val k) _
    _ = input.length + (i.val + 1) * machineBudget tm := by rw [Nat.succ_mul, Nat.add_assoc]
    _ ≤ w := (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)) _).trans hw

/-- Uniform width for all witnesses, also large enough to pin the exact output. -/
def tableauWidth (n b : ℕ) (first : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) : ℕ :=
  max (first.length + b + n * machineBudget tm) output.length

/-- A multi-stack tableau exists exactly when some bounded witness makes the verifier accept. -/
theorem witness_tableau_iff (n b : ℕ) (first : List (tm.Γ tm.k₀))
    (output : List (tm.Γ tm.k₁)) :
    (∃ u : List (tm.Γ tm.k₀), u.length ≤ b ∧
      Tableau tm n (tableauWidth tm n b first output) (first ++ u) output) ↔
    ∃ u : List (tm.Γ tm.k₀), u.length ≤ b ∧
      Nonempty (TM2OutputsInTime tm (first ++ u) (some output) n) := by
  have width (u : List (tm.Γ tm.k₀)) (hu : u.length ≤ b) :
      (first ++ u).length + n * machineBudget tm ≤ tableauWidth tm n b first output := by
    rw [List.length_append]
    exact (Nat.add_le_add_right (Nat.add_le_add_left hu _) _).trans (le_max_left ..)
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, tableau_sound tm ((Nat.le_add_right ..).trans (width u hu)) (le_max_right ..) h⟩
  · rintro ⟨u, hu, h⟩
    exact ⟨u, hu, tableau_complete tm (width u hu) h⟩

open Computability

/-- The bit-pair encoding has a fixed prefix and an unmodified witness suffix. -/
def VerifierTableau {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime encodeBitPair encodeBool R) (x : List Bool) (b : ℕ) : Prop :=
  let first := (encodeBitsWithEnd x).map M.inputAlphabet.symm
  let yes := (encodeBool true).map M.outputAlphabet.symm
  let n := M.time.eval ((encodeBitsWithEnd x).length + b)
  ∃ u : List Bool, u.length ≤ b ∧
    Tableau M.tm n (tableauWidth M.tm n b first yes) (first ++ u.map M.inputAlphabet.symm) yes

/-- For any pinned polynomial-time verifier, the tableau recognises the bounded witnesses. -/
theorem verifierTableau_iff {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime encodeBitPair encodeBool R) (x : List Bool) (b : ℕ) :
    VerifierTableau M x b ↔ ∃ u : List Bool, u.length ≤ b ∧ R (x, u) = true := by
  let first := (encodeBitsWithEnd x).map M.inputAlphabet.symm
  let yes := (encodeBool true).map M.outputAlphabet.symm
  let n := M.time.eval ((encodeBitsWithEnd x).length + b)
  let w := tableauWidth M.tm n b first yes
  change (∃ u : List Bool, u.length ≤ b ∧
    Tableau M.tm n w (first ++ u.map M.inputAlphabet.symm) yes) ↔ _
  have room (u : List Bool) (hu : u.length ≤ b) :
      (first ++ u.map M.inputAlphabet.symm).length + n * machineBudget M.tm ≤ w := by
    simp only [List.length_append, List.length_map]
    exact (Nat.add_le_add_right (Nat.add_le_add_left hu _) _).trans (le_max_left ..)
  have run (u : List Bool) (hu : u.length ≤ b) :
      TM2OutputsInTime M.tm (first ++ u.map M.inputAlphabet.symm)
        (some ((encodeBool (R (x, u))).map M.outputAlphabet.symm)) n := by
    have hsize : (encodeBitPair (x, u)).length ≤ (encodeBitsWithEnd x).length + b := by
      simpa [encodeBitPair] using hu
    have htime : M.time.eval (encodeBitPair (x, u)).length ≤ n := by
      simp only [n, Polynomial.eval_eq_sum, Polynomial.sum]
      exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize i)
    have h := M.outputsFun (x, u)
    simpa only [first, encodeBitPair, List.map_append, Equiv.invFun_as_coe] using
      (show TM2OutputsInTime M.tm _ _ n from ⟨h.toEvalsTo, h.steps_le_m.trans htime⟩)
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨ha⟩ := tableau_sound M.tm ((Nat.le_add_right ..).trans (room u hu))
      (le_max_right ..) h
    have he := (padded_endpoint M.tm (run u hu)).symm.trans (padded_endpoint M.tm ha)
    have hout := congrArg (fun c : M.tm.Cfg => c.stk M.tm.k₁) he
    exact ⟨u, hu, by simpa [haltList, yes, encodeBool] using hout⟩
  · rintro ⟨u, hu, hr⟩
    have h := run u hu
    rw [hr] at h
    exact ⟨u, hu, tableau_complete M.tm (room u hu) ⟨h⟩⟩

#print axioms rowStep_sound
#print axioms rowStep_complete
#print axioms padded_iterate_fits
#print axioms tableau_sound
#print axioms tableau_complete
#print axioms witness_tableau_iff
#print axioms verifierTableau_iff

end OMA.S_opg_p_vs_np.TM2Multistack
