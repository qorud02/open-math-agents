import LengthGate
import ManyOneReductions

/-!
# Strict monomial witness normal form for the canonical verifier

AI agents by Baris Ari

The gate forwards a tagged canonical pair only if both lengths and the
padding pass. The second machine either returns false or removes the tag
and invokes the existing padded verifier.
-/

namespace OMA.S_opg_p_vs_np.LengthGate

open Computability Function StateTransition Turing WitnessNormalForm Scanner

noncomputable section

private abbrev TagState (M : FinTM2) := Option (M.Γ M.k₀) × M.σ
private abbrev TagStmt (M : FinTM2) := TM2.Stmt M.Γ (Option M.Λ) (TagState M)

/-- Lift original instructions without changing their stacks. -/
private def liftStmt {M : FinTM2} : M.Stmt → TagStmt M
  | .push k f q => .push k (fun s => f s.2) (liftStmt q)
  | .peek k f q => .peek k (fun s b => (s.1, f s.2 b)) (liftStmt q)
  | .pop k f q => .pop k (fun s b => (s.1, f s.2 b)) (liftStmt q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftStmt q)
  | .branch f p q => .branch (fun s => f s.2) (liftStmt p) (liftStmt q)
  | .goto f => .goto (fun s => some (f s.2))
  | .halt => .halt

/-- Absent inputs return false, and present inputs run the original verifier. -/
private abbrev tagged (M : FinTM2) (read : M.Γ M.k₀ → Bool) (no : M.Γ M.k₁) : FinTM2 where
  K := M.K
  kDecidableEq := M.kDecidableEq
  kFin := M.kFin
  k₀ := M.k₀
  k₁ := M.k₁
  Γ := M.Γ
  Λ := Option M.Λ
  main := none
  ΛFin := letI := M.ΛFin; inferInstanceAs (Fintype (Option M.Λ))
  σ := TagState M
  initialState := (none, M.initialState)
  σFin :=
    letI := M.Γk₀Fin
    letI := M.σFin
    inferInstanceAs (Fintype (TagState M))
  Γk₀Fin := M.Γk₀Fin
  m
    | some l => liftStmt (M.m l)
    | none =>
      .pop M.k₀ (fun s b => (b, s.2)) (.branch (fun s => (s.1.map read).getD false)
        (.load (fun s => (none, s.2)) (.goto (fun _ => some M.main)))
        (.load (fun s => (none, s.2)) (.push M.k₁ (fun _ => no) .halt)))

private def liftCfg {M : FinTM2} (read : M.Γ M.k₀ → Bool) (no : M.Γ M.k₁) (c : M.Cfg) :
    (tagged M read no).Cfg := ⟨c.l.map some, (none, c.var), c.stk⟩

/-- The lifted statement has the old stack and control behaviour. -/
private theorem liftStmt_correct {M : FinTM2} (read : M.Γ M.k₀ → Bool) (no : M.Γ M.k₁)
    (q : M.Stmt) (s : M.σ) (t : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt q) (none, s) t = liftCfg read no (TM2.stepAux q s t) := by
  change TM2.Stmt M.Γ M.Λ M.σ at q
  induction q generalizing s t with
  | push k f q ih => simp [liftStmt, ih]; rfl
  | peek k f q ih => simp [liftStmt, ih]; rfl
  | pop k f q ih => simp [liftStmt, ih]; rfl
  | load f q ih => simp [liftStmt, ih]; rfl
  | branch f p q ihp ihq => cases h : f s <;> (simp [liftStmt, h, ihp, ihq]; rfl)
  | goto f => rfl
  | halt => rfl

/-- The tag wrapper simulates the old machine one step for one step. -/
private theorem iterate_lift {M : FinTM2} (read : M.Γ M.k₀ → Bool) (no : M.Γ M.k₁)
    (n : ℕ) (c : Option M.Cfg) :
    (flip bind (tagged M read no).step)^[n] (c.map (liftCfg read no)) =
      ((flip bind M.step)^[n] c).map (liftCfg read no) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply', ih]
    rcases (flip bind M.step)^[n] c with _ | ⟨_ | l, v, s⟩
    · rfl
    · rfl
    · exact congrArg some (liftStmt_correct read no (M.m l) v s)

private theorem pop_input (M : FinTM2) (tag : M.Γ M.k₀) (xs : List (M.Γ M.k₀)) :
    update (initList M (tag :: xs)).stk M.k₀ ((initList M (tag :: xs)).stk M.k₀).tail =
      (initList M xs).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst k
    simp [initList]
  · rw [update_of_ne h]
    simp [initList, h]

/-- The leading true symbol is removed before the original main label. -/
private theorem start_some {M : FinTM2} (read : M.Γ M.k₀ → Bool) (no : M.Γ M.k₁)
    (tag : M.Γ M.k₀) (h : read tag = true) (xs : List (M.Γ M.k₀)) :
    (tagged M read no).step (initList (tagged M read no) (tag :: xs)) =
      some (liftCfg read no (initList M xs)) := by
  have head : ((initList M (tag :: xs)).stk M.k₀).head? = some tag := by simp [initList]
  change some (TM2.stepAux ((tagged M read no).m none) (none, M.initialState)
    (initList M (tag :: xs)).stk) = _
  simp only [tagged, TM2.stepAux, head, Option.map_some, Option.getD_some, h, cond_true,
    pop_input]
  rfl

/-- The leading false symbol on an absent input produces the singleton false output. -/
private theorem start_none {M : FinTM2} (read : M.Γ M.k₀ → Bool) (no : M.Γ M.k₁)
    (tag : M.Γ M.k₀) (h : read tag = false) :
    (tagged M read no).step (initList (tagged M read no) [tag]) =
      some (haltList (tagged M read no) [no]) := by
  have head : ((initList M [tag]).stk M.k₀).head? = some tag := by simp [initList]
  have hx (k : M.K) : (initList M []).stk k = [] := by
    by_cases hk : k = M.k₀
    · subst k
      simp [initList]
    · simp [initList, hk]
  have outStk : update (initList M []).stk M.k₁ (no :: (initList M []).stk M.k₁) =
      (haltList (tagged M read no) [no]).stk := by
    funext k
    by_cases hk : k = M.k₁
    · subst k
      simp [haltList, hx]
    · simp [haltList, hk, hx]
  change some (TM2.stepAux ((tagged M read no).m none) (none, M.initialState)
    (initList M [tag]).stk) = _
  simp only [tagged, TM2.stepAux, head, Option.map_some, Option.getD_some, h, cond_false,
    pop_input, outStk]
  rfl

/-- A tagged verifier returns false on absent inputs. -/
private def taggedVerifier {R : List Bool × List Bool → Bool}
    (V : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    TM2ComputableInPolyTime encodeGated encodeBool (fun a => (a.map R).getD false) where
  tm := tagged V.tm V.inputAlphabet (V.outputAlphabet.symm false)
  inputAlphabet := V.inputAlphabet
  outputAlphabet := V.outputAlphabet
  time := V.time + 1
  outputsFun a := by
    let read := V.inputAlphabet
    let no := V.outputAlphabet.symm false
    cases a with
    | none =>
      change EvalsToInTime (tagged V.tm read no).step (initList _ [read.symm false])
        (some (haltList _ [no])) ((V.time + 1).eval 1)
      exact Code.widen (Code.prepend (start_none read no _ (read.apply_symm_apply false))
        (EvalsToInTime.refl _ _)) (by simp)
    | some a =>
      let xs := (encodeBitPair a).map read.symm
      let output := (encodeBool (R a)).map V.outputAlphabet.symm
      let r := V.outputsFun a
      change EvalsToInTime (tagged V.tm read no).step (initList _ (read.symm true :: xs))
        (some (haltList _ output)) ((V.time + 1).eval ((encodeBitPair a).length + 1))
      have run : EvalsToInTime (tagged V.tm read no).step (liftCfg read no (initList V.tm xs))
          (some (haltList _ output)) (V.time.eval (encodeBitPair a).length) := by
        refine ⟨⟨r.steps, ?_⟩, r.steps_le_m⟩
        exact (iterate_lift read no r.steps (some (initList V.tm xs))).trans
          (congrArg (Option.map (liftCfg read no)) r.evals_in_steps)
      exact Code.widen (Code.prepend (start_some read no _ (read.apply_symm_apply true) xs) run)
        (by simpa using Nat.add_le_add_right (evalMono V.time (Nat.le_succ _)) 1)

/-- Guard the old verifier with the exact monomial length, original bound and padding checks. -/
def monomialVerifier (p : Polynomial ℕ) (d : ℕ) {R : List Bool × List Bool → Bool}
    (V : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    TM2ComputableInPolyTime encodeBitPair encodeBool
      (fun a => accepts p (Polynomial.X ^ d + Polynomial.C d) a &&
        R (a.1, decodeWitness a.2)) := by
  let q : Polynomial ℕ := Polynomial.X ^ d + Polynomial.C d
  have h : ((fun a => (Option.map (fun a => R (a.1, decodeWitness a.2)) a).getD false) ∘
      (fun a => if accepts p q a then some a else none)) =
      (fun a => accepts p q a && R (a.1, decodeWitness a.2)) := by
    funext a
    cases hb : accepts p q a <;> simp [hb]
  change TM2ComputableInPolyTime encodeBitPair encodeBool
    (fun a => accepts p q a && R (a.1, decodeWitness a.2))
  rw [← h]
  exact compose (tagValid p q) (taggedVerifier (paddedVerifier V))

/-- Every canonical NP language has a verifier that rejects every off-length witness. -/
theorem npClass_exactMonomial {L : List Bool → Bool} (h : L ∈ NPClass) :
    ∃ (d : ℕ) (S : List Bool × List Bool → Bool),
      IsPolyTimeVerifier S ∧
      (∀ x z : List Bool, S (x, z) = true → z.length = x.length ^ d + d) ∧
      ∀ x, L x = true ↔ ∃ z, z.length = x.length ^ d + d ∧ S (x, z) = true := by
  obtain ⟨p, R, ⟨V⟩, spec⟩ := h
  obtain ⟨d, bound⟩ := exists_monomial_bound (2 * p + 1)
  let q : Polynomial ℕ := Polynomial.X ^ d + Polynomial.C d
  let S : List Bool × List Bool → Bool :=
    fun a => accepts p q a && R (a.1, decodeWitness a.2)
  have acceptSpec (x z : List Bool) : S (x, z) = true ↔
      witnessDefects z = 0 ∧ (decodeWitness z).length ≤ p.eval x.length ∧
        z.length = x.length ^ d + d ∧ R (x, decodeWitness z) = true := by
    simp [S, q, accepts, and_assoc]
  refine ⟨d, S, ⟨monomialVerifier p d V⟩, fun x z hz => ((acceptSpec x z).1 hz).2.2.1, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨w, hw, hr⟩ := (spec x).1 hx
    have fit : 2 * w.length + 1 ≤ x.length ^ d + d := by
      have hb : 2 * p.eval x.length + 1 ≤ x.length ^ d + d := by simpa using bound x.length
      omega
    let z := padWitness (x.length ^ d + d) w
    have hz : z.length = x.length ^ d + d := padWitness_length _ _ fit
    have dec : decodeWitness z = w := decodeWitness_encode _ _
    exact ⟨z, hz, (acceptSpec x z).2 ⟨witnessDefects_padWitness _ _,
      by simpa only [dec] using hw, hz, by simpa only [dec] using hr⟩⟩
  · rintro ⟨z, _, hz⟩
    obtain ⟨_, hbound, _, hr⟩ := (acceptSpec x z).1 hz
    exact (spec x).2 ⟨decodeWitness z, hbound, hr⟩

end
end OMA.S_opg_p_vs_np.LengthGate

#print axioms OMA.S_opg_p_vs_np.LengthGate.monomialVerifier
#print axioms OMA.S_opg_p_vs_np.LengthGate.npClass_exactMonomial
