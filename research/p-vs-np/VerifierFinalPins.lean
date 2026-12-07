import FinalPinMachine
import VerifierCnf

/-!
# Final-row emission for the canonical verifier

AI agents by Baris Ari

Use the same atom permutation on the initial, path and final clauses. The writer
emits the exact final suffix in this numbering. Translating every literal back
recovers the old numbered formula, including clause order and polarity.
-/

namespace OMA.S_opg_p_vs_np.FinalEmitter

open CnfSat Computability Function Turing Polynomial TM2Tableau TM2FiniteAlphabet
open CookLevinParameters CookLevinVerifierCnf

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {R : Bits × Bits → Bool}
variable (M : TM2ComputableInPolyTime encodeBitPair encodeBool R)
variable {n w : ℕ}

/-- The verifier's finite stack enumeration contains each key once. -/
private theorem keys_nodup : (encoderAlphabet M).keys.Nodup :=
  Finset.nodup_toList _

/-- The computable list construction specialised to the existing finite alphabet data. -/
def verifierEnumeration (n w : ℕ) :
    List (TM2MultistackCnf.Atom (fun k => ↥(verifierAlphabet M k)) M.tm.Λ M.tm.σ n w) := by
  classical
  exact enumeration (n := n) (encoderAlphabet M) (acceptingRow M w)

private def verifierEquiv (n w : ℕ) :
    InitialWitness.VerifierAtom M n w ≃ Fin (verifierEnumeration M n w).length := by
  classical
  exact (encoderAtom M).symm.trans
    (indexEquiv (encoderAlphabet M) (keys_nodup M) (acceptingRow M w))

/-- A common index for every typed atom in the verifier formula. -/
def verifierIndex (a : InitialWitness.VerifierAtom M n w) : ℕ :=
  (verifierEquiv M n w a).val

/-- Convert an emitted index to the original dense unary index, with an inverse. -/
def atomRenaming (n w : ℕ) :
    Fin (verifierEnumeration M n w).length ≃
      Fin (atomCount M.tm (verifierAlphabet M) n w) :=
  (verifierEquiv M n w).symm.trans (Fintype.equivFinOfCardEq (atom_card M.tm _ n w))

/-- Total index translation for formula literals. Every generated index is in range. -/
def originalIndex (n w j : ℕ) : ℕ :=
  if h : j < (verifierEnumeration M n w).length then (atomRenaming M n w ⟨j, h⟩).val else j

/-- Translating the new index of a typed atom recovers its original index. -/
private theorem originalIndex_verifierIndex (a : InitialWitness.VerifierAtom M n w) :
    originalIndex M n w (verifierIndex M a) = unaryIndex a := by
  unfold originalIndex verifierIndex
  rw [dif_pos (verifierEquiv M n w a).isLt]
  change (Fintype.equivFinOfCardEq (atom_card M.tm _ n w)
    ((verifierEquiv M n w).symm (verifierEquiv M n w a))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The same translation recovers the original indices for any clause block. -/
theorem renaming_numbered_formula (f : Clauses (InitialWitness.VerifierAtom M n w)) :
    (number (verifierIndex M) f).map (List.map fun l =>
      (⟨originalIndex M n w l.index, l.polarity⟩ : Literal)) = number unaryIndex f := by
  simp only [number, List.map_map, Function.comp_def, originalIndex_verifierIndex]

/-- The original final row in the common typed atom family. -/
def finalClauses (n w : ℕ) : Clauses (InitialWitness.VerifierAtom M n w) :=
  relabel (TM2MultistackCnf.pinRow (encoderAlphabet M) (TM2MultistackCnf.rowVars (Fin.last n))
    (acceptingRow M w)) (encoderAtom M)

/-- The final block is identical, in clause order, to the machine's positive units. -/
theorem finalClauses_numbered (n w : ℕ) :
    number (verifierIndex M) (finalClauses M n w) =
      units 0 (2 + (encoderAlphabet M).keys.length * w) := by
  classical
  have hindex (a : TM2MultistackCnf.Atom (fun k => ↥(verifierAlphabet M k)) M.tm.Λ M.tm.σ n w) :
      verifierIndex M (encoderAtom M a) = index (encoderAlphabet M) (acceptingRow M w) a := by
    change index (encoderAlphabet M) (acceptingRow M w) ((encoderAtom M).symm (encoderAtom M a)) = _
    rw [Equiv.symm_apply_apply]
  rw [← number_pinRow (n := n) (encoderAlphabet M) (keys_nodup M) (acceptingRow M w)]
  simp only [finalClauses, relabel, number, List.map_map, Function.comp_def, hindex]

/-- Serialize all the original clauses with the common replacement numbering. -/
def renumbered (b : Polynomial ℕ) (x : Bits) : Bits :=
  let n := (stepLimit M.time b).eval x.length
  let w := (stackWidth M.time b (TM2Multistack.machineBudget M.tm)).eval x.length
  encodeFormula (number (verifierIndex M) (clauses M x (b.eval x.length) n w))

/-- The replacement numbering preserves exactly the canonical bounded-witness predicate. -/
theorem sat_renumbered_iff (b : Polynomial ℕ) (x : Bits) :
    sat (renumbered M b x) ↔ ∃ u : Bits, u.length ≤ b.eval x.length ∧ R (x, u) = true := by
  rw [← sat_verifierCnf_iff M b x]
  simp only [renumbered, verifierCnf, CookLevinVerifierCnf.encode, sat_unaryIndex_iff M.tm]
  exact sat_number_iff (Fin.val_injective.comp (verifierEquiv M _ _).injective) _

/-- The new enumeration has the same dense range size. -/
theorem verifierIndex_lt (a : InitialWitness.VerifierAtom M n w) :
    verifierIndex M a < atomCount M.tm (verifierAlphabet M) n w := by
  have h := Fintype.card_congr (atomRenaming M n w)
  simp only [Fintype.card_fin] at h
  simpa only [verifierIndex, ← h] using (verifierEquiv M n w a).isLt

/-- The same size polynomial bounds the canonically sized renumbered formula. -/
theorem renumbered_length_le (b : Polynomial ℕ) (x : Bits) :
    (renumbered M b x).length ≤ (cnfSizePolynomial M b).eval x.length := by
  let n := (stepLimit M.time b).eval x.length
  let w := (stackWidth M.time b (TM2Multistack.machineBudget M.tm)).eval x.length
  have size := clauses_size M x (b.eval x.length) n w
  unfold renumbered
  refine (encoded_length_le (verifierIndex M) _ _ _ (verifierIndex_lt M) size.width_le).trans
    ((Nat.mul_le_mul_right _ size.count_le).trans ?_)
  simp [cnfSizePolynomial, Polynomial.eval_finsetSum, clauseCount, atomCount,
    TM2MultistackCnf.tableauCount, TM2MultistackCnf.rowSlots, TM2MultistackCnf.leafCount, n, w]

/-- Serialising an appended block concatenates its bits after the preceding formula. -/
private theorem encodeFormula_append (f g : Formula) :
    encodeFormula (f ++ g) = encodeFormula f ++ encodeFormula g := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [encodeFormula, ih, List.append_assoc]

/-- The entire canonical-size formula ends in the machine's emitted bit block. -/
theorem renumbered_eq_append (b : Polynomial ℕ) (x : Bits) :
    let w := (stackWidth M.time b (TM2Multistack.machineBudget M.tm)).eval x.length
    ∃ earlier, renumbered M b x = earlier ++ pinsBits (encoderAlphabet M).keys.length w := by
  classical
  let n := (stepLimit M.time b).eval x.length
  let w := (stackWidth M.time b (TM2Multistack.machineBudget M.tm)).eval x.length
  obtain ⟨before, hf⟩ : ∃ before, clauses M x (b.eval x.length) n w =
      before ++ finalClauses M n w := by
    simp only [clauses, path, TM2MultistackCnf.pathClauses, finalClauses, relabel,
      List.map_append, ← List.append_assoc]
    exact ⟨_, rfl⟩
  refine ⟨encodeFormula (number (verifierIndex M) before), ?_⟩
  change encodeFormula (number (verifierIndex M) (clauses M x (b.eval x.length) n w)) = _
  have hn : number (verifierIndex M) (before ++ finalClauses M n w) =
      number (verifierIndex M) before ++ number (verifierIndex M) (finalClauses M n w) :=
    List.map_append ..
  rw [hf, hn, encodeFormula_append, finalClauses_numbered, pinsBits]

/-- Given the width field, the TM2 emits exactly the renumbered canonical final block. -/
theorem run_verifier_final_pins (n w : ℕ) :
    let keys := (encoderAlphabet M).keys.length
    Nonempty (TM2OutputsInTime (pinsMachine keys).tm (encodeWidth w)
      (some (encodeFormula (number (verifierIndex M) (finalClauses M n w))))
      ((pinsTime keys).eval (encodeWidth w).length)) := by
  rw [finalClauses_numbered]
  exact run_pinsMachine _ _

#print axioms atomRenaming
#print axioms renaming_numbered_formula
#print axioms finalClauses_numbered
#print axioms sat_renumbered_iff
#print axioms renumbered_length_le
#print axioms renumbered_eq_append
#print axioms run_verifier_final_pins

end
end OMA.S_opg_p_vs_np.FinalEmitter
