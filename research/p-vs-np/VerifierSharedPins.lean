import SharedPinNumbering
import VerifierFinalPins
import InitialPins

/-!
# Shared numbering for the canonical verifier's pin streams

AI agents by Baris Ari

The typed coordinates are those of `InitialWitness` and `VerifierCnf`, based on the
Left to Solve `opg-p-vs-np` statement by @Ciphore and Mathlib's `FinTM2` model.
Use fixed ordered alphabet lists and decidable equalities for the executable lookup.
The canonical clause list uses the key order of `encoderAlphabet`. Its old unary
numbering is a specification, with an exact renaming from the shared numbering.
-/

namespace OMA.S_opg_p_vs_np.FinalEmitter

open CnfSat Computability Function Polynomial Turing TM2Tableau TM2FiniteAlphabet
open CookLevinParameters CookLevinVerifierCnf TM2MultistackCnf
open InitialEmitter (decodeAtom offset offsetEquiv originalPins pinSlots slots)
open InitialWitness (VerifierAtom bitCell inputAtom inputCellEquiv)

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {R : Bits × Bits → Bool}
variable (M : TM2ComputableInPolyTime encodeBitPair encodeBool R)
variable {n w : ℕ}

/-- The alphabet data for an executable instance of the verifier numbering. -/
abbrev SharedAlphabet := Alphabet (fun k => ↥(verifierAlphabet M k)) M.tm.Λ M.tm.σ

variable (A : SharedAlphabet M) [DecidableEq M.tm.Λ] [DecidableEq M.tm.σ]
  [∀ k, DecidableEq (↥(verifierAlphabet M k))]

private abbrev inputCode (s : Fin 3) := bitCell M (offsetEquiv.symm s)

/-- List every verifier atom in the shared numbering order, in encoder coordinates. -/
def sharedVerifierEnumeration (n w : ℕ) :=
  sharedEnumeration (n := n) A (acceptingRow M w) M.tm.k₀ (inputCode M)

/-- Compute the ID of any typed verifier atom. -/
def sharedVerifierIndex (a : VerifierAtom M n w) : ℕ :=
  sharedIndex A (acceptingRow M w) M.tm.k₀ (inputCode M) ((encoderAtom M).symm a)

/-- Compute both directions of lookup on the complete, duplicate-free enumeration. -/
def sharedVerifierEquiv (h : A.keys.Nodup) (n w : ℕ) :
    VerifierAtom M n w ≃ Fin (sharedVerifierEnumeration M A n w).length :=
  (encoderAtom M).symm.trans (sharedEquiv A (acceptingRow M w) M.tm.k₀ (inputCode M) h
    ((inputCellEquiv M).injective.comp offsetEquiv.symm.injective))

/-- Decode an initial writer ID through the same shared lookup at every tableau time. -/
def sharedInitialIndex (n w j : ℕ) : ℕ := sharedVerifierIndex M A (decodeAtom M n w j)

/-- An initial atom already present among final pins reuses its exact final ID. -/
theorem sharedVerifierIndex_of_mem_final {a : VerifierAtom M n w}
    (ha : (encoderAtom M).symm a ∈ pinAtoms A (acceptingRow M w)) :
    sharedVerifierIndex M A a = index A (acceptingRow M w) ((encoderAtom M).symm a) :=
  sharedIndex_of_mem_final A (acceptingRow M w) M.tm.k₀ (inputCode M) ha

/-- With distinct rows, the shared input atom ID is its local ID plus the final prefix length. -/
theorem sharedVerifierIndex_inputAtom (hn : 0 < n) (i : Fin w) (v : Option Bool) :
    sharedVerifierIndex M A (inputAtom M n w i v) =
      (2 + A.keys.length * w) + (3 * i.val + offset v) := by
  change sharedIndex (n := n) A (acceptingRow M w) M.tm.k₀ (inputCode M)
    (rowVars 0 (.cell M.tm.k₀ i) (bitCell M v)) = _ + (3 * i.val + (offsetEquiv v).val)
  simpa only [initialAtom, inputCode, Equiv.symm_apply_apply] using
    sharedIndex_initial (n := n) A (acceptingRow M w) M.tm.k₀ (inputCode M) hn
      ((inputCellEquiv M).injective.comp offsetEquiv.symm.injective) i (offsetEquiv v)

/-- On valid initial IDs, the disjoint-row translation is a single addition. -/
theorem sharedInitialIndex_add (hn : 0 < n) {j : ℕ} (hj : j < 3 * w) :
    sharedInitialIndex M A n w j = (2 + A.keys.length * w) + j := by
  rw [sharedInitialIndex, decodeAtom, dif_pos (show j / 3 < w by omega),
    sharedVerifierIndex_inputAtom M A hn]
  change _ + (3 * (j / 3) + (offsetEquiv (offsetEquiv.symm _)).val) = _
  rw [Equiv.apply_symm_apply]
  congr 1
  exact Nat.div_add_mod j 3

/-- Translate literal IDs without changing polarity, order or clause boundaries. -/
def renameIndices (f : Formula) (idx : ℕ → ℕ) : Formula :=
  f.map (List.map fun l => ⟨idx l.index, l.polarity⟩)

/-- Translating the existing initial writer's local IDs gives the exact ordered shared units. -/
theorem number_shared_initialPins (n w : ℕ) (x : Bits) (b : ℕ)
    (room : (encodeBitsWithEnd x).length + b ≤ w) :
    renameIndices (pinSlots 0 (slots x w b)) (sharedInitialIndex M A n w) =
      number (sharedVerifierIndex M A) (originalPins M n w x b) := by
  rw [← InitialEmitter.pinSlots_eq_original M n w x b room]
  simp only [renameIndices, sharedInitialIndex, number, List.map_map, Function.comp_def]

/-- For distinct rows every emitted initial unit can instead be translated by the offset. -/
theorem number_shared_initialPins_add (hn : 0 < n) (x : Bits) (b : ℕ)
    (room : (encodeBitsWithEnd x).length + b ≤ w) :
    renameIndices (pinSlots 0 (slots x w b)) ((2 + A.keys.length * w) + ·) =
      number (sharedVerifierIndex M A) (originalPins M n w x b) := by
  rw [← number_shared_initialPins M A n w x b room, renameIndices, renameIndices]
  apply List.map_congr_left
  intro cl hcl
  apply List.map_congr_left
  intro l hl
  rw [sharedInitialIndex_add M A hn (InitialEmitter.pinSlots_index_lt room hcl hl)]

/-- With canonical key order the old final emitter's exact ordered units are unchanged. -/
theorem number_shared_finalClauses (hkeys : A.keys = (encoderAlphabet M).keys) (n w : ℕ) :
    number (sharedVerifierIndex M A) (finalClauses M n w) =
      units 0 (2 + (encoderAlphabet M).keys.length * w) := by
  have h : A.keys.Nodup := hkeys ▸ Finset.nodup_toList _
  have hp : pinRow (encoderAlphabet M) (rowVars (Fin.last n)) (acceptingRow M w) =
      pinRow A (rowVars (Fin.last n)) (acceptingRow M w) := by
    simp only [pinRow, Alphabet.slots, hkeys]
  rw [← hkeys, ← number_shared_pinRow (n := n) A (acceptingRow M w) M.tm.k₀ (inputCode M) h,
    finalClauses, hp]
  simp only [number, relabel, List.map_map, Function.comp_def, sharedVerifierIndex,
    Equiv.symm_apply_apply]

/-- The existing final TM2 emits the units under the shared IDs, at its existing clock. -/
theorem run_shared_final_pins (hkeys : A.keys = (encoderAlphabet M).keys) (n w : ℕ) :
    let keys := (encoderAlphabet M).keys.length
    Nonempty (TM2OutputsInTime (pinsMachine keys).tm (encodeWidth w)
      (some (encodeFormula (number (sharedVerifierIndex M A) (finalClauses M n w))))
      ((pinsTime keys).eval (encodeWidth w).length)) := by
  rw [number_shared_finalClauses M A hkeys]
  exact run_pinsMachine _ _

/-- The permutation to the old unary IDs has an inverse on their common dense range. -/
noncomputable def sharedAtomRenaming (h : A.keys.Nodup) (n w : ℕ) :
    Fin (sharedVerifierEnumeration M A n w).length ≃
      Fin (atomCount M.tm (verifierAlphabet M) n w) :=
  (sharedVerifierEquiv M A h n w).symm.trans (Fintype.equivFinOfCardEq (atom_card M.tm _ n w))

/-- Translate a shared index back to the old unary ID. -/
noncomputable def sharedToOriginalIndex (h : A.keys.Nodup) (n w j : ℕ) : ℕ :=
  if hj : j < (sharedVerifierEnumeration M A n w).length then
    (sharedAtomRenaming M A h n w ⟨j, hj⟩).val else j

private theorem sharedToOriginalIndex_index (h : A.keys.Nodup) (a : VerifierAtom M n w) :
    sharedToOriginalIndex M A h n w (sharedVerifierIndex M A a) = unaryIndex a := by
  change sharedToOriginalIndex M A h n w (sharedVerifierEquiv M A h n w a).val = _
  simp only [sharedToOriginalIndex, dif_pos (sharedVerifierEquiv M A h n w a).isLt,
    sharedAtomRenaming, Equiv.trans_apply, Fin.eta, Equiv.symm_apply_apply]
  rfl

/-- One translation recovers the original ordered formula for every typed clause list. -/
theorem shared_renaming_number (h : A.keys.Nodup) (f : Clauses (VerifierAtom M n w)) :
    renameIndices (number (sharedVerifierIndex M A) f) (sharedToOriginalIndex M A h n w) =
      number unaryIndex f := by
  simp only [renameIndices, number, List.map_map, Function.comp_def, sharedToOriginalIndex_index]

/-- The shared and old unary numberings preserve exactly the same satisfiable clause lists. -/
theorem sat_shared_number_iff (h : A.keys.Nodup) (f : Clauses (VerifierAtom M n w)) :
    Satisfiable (number (sharedVerifierIndex M A) f) ↔ Satisfiable (number unaryIndex f) := by
  have hi : Injective (sharedVerifierIndex M A (n := n) (w := w)) :=
    Fin.val_injective.comp (sharedVerifierEquiv M A h n w).injective
  simp only [← sat_encode, sat_number_iff hi, sat_unaryIndex_iff M.tm]

/-- The ordered canonical-size verifier formula in the shared numbering. -/
noncomputable def sharedVerifierCnf (b : Polynomial ℕ) (x : Bits) : Bits :=
  let n := (stepLimit M.time b).eval x.length
  let w := (stackWidth M.time b (TM2Multistack.machineBudget M.tm)).eval x.length
  encodeFormula (number (sharedVerifierIndex M A) (clauses M x (b.eval x.length) n w))

/-- The translated initial bits and unchanged final bits occupy their original block positions. -/
theorem sharedVerifierCnf_eq_pinBlocks (hkeys : A.keys = (encoderAlphabet M).keys)
    (b : Polynomial ℕ) (x : Bits) :
    let n := (stepLimit M.time b).eval x.length
    let w := (stackWidth M.time b (TM2Multistack.machineBudget M.tm)).eval x.length
    ∃ before middle, sharedVerifierCnf M A b x =
      before ++ encodeFormula (renameIndices (pinSlots 0 (slots x w (b.eval x.length)))
        (sharedInitialIndex M A n w)) ++ middle ++ pinsBits (encoderAlphabet M).keys.length w := by
  let n := (stepLimit M.time b).eval x.length
  let w := (stackWidth M.time b (TM2Multistack.machineBudget M.tm)).eval x.length
  let idx := sharedVerifierIndex M A (n := n) (w := w)
  have room : (encodeBitsWithEnd x).length + b.eval x.length ≤ w := by
    simp [w, stackWidth, inputCap, prefix_length, Polynomial.eval_add]
  obtain ⟨before, hb⟩ := InitialEmitter.initial_eq_append M n w x (b.eval x.length)
  obtain ⟨middle, hm⟩ : ∃ middle, path M n w = middle ++ finalClauses M n w := by
    simp only [path, TM2MultistackCnf.pathClauses, finalClauses, relabel, List.map_append]
    exact ⟨_, rfl⟩
  refine ⟨encodeFormula (number idx before), encodeFormula (number idx middle), ?_⟩
  change encodeFormula (number idx (clauses M x (b.eval x.length) n w)) = _
  have ha (f g : Clauses (VerifierAtom M n w)) :
      number idx (f ++ g) = number idx f ++ number idx g := List.map_append ..
  rw [clauses, hb, hm]
  simp only [ha, InitialEmitter.encode_append, List.append_assoc]
  dsimp only [idx]
  rw [number_shared_finalClauses M A hkeys, number_shared_initialPins M A n w x _ room, pinsBits]

/-- The shared numbering preserves exactly the canonical bounded-witness predicate. -/
theorem sat_sharedVerifierCnf_iff (h : A.keys.Nodup) (b : Polynomial ℕ) (x : Bits) :
    sat (sharedVerifierCnf M A b x) ↔ ∃ u : Bits, u.length ≤ b.eval x.length ∧ R (x, u) = true := by
  rw [← sat_verifierCnf_iff M b x]
  simp only [sharedVerifierCnf, verifierCnf, CookLevinVerifierCnf.encode, sat_encode,
    sat_shared_number_iff M A h]

end OMA.S_opg_p_vs_np.FinalEmitter
