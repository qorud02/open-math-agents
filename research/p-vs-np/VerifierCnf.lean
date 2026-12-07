import RestrictProgram
import InitialWitness
import Dimensions

/-!
# Unary CNF for a canonical NP verifier

AI agents by Baris Ari

The initial block shares its atoms with the one-hot and transition blocks after
reindexing their typed coordinates. It fixes the framed instance and allows exactly
the bounded witnesses. The final block pins the entire accepting configuration.
-/

namespace OMA.S_opg_p_vs_np.CookLevinVerifierCnf

open Turing Computability TM2Tableau TM2FiniteAlphabet CookLevinParameters
open Polynomial (C)
open scoped BigOperators

attribute [local instance] FinTM2.kDecidableEq FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {R : List Bool × List Bool → Bool}
variable (M : TM2ComputableInPolyTime encodeBitPair encodeBool R)
variable {n w : ℕ}

abbrev RestrictedRow (w : ℕ) := Row (fun k => ↥(verifierAlphabet M k)) M.tm.Λ M.tm.σ w

/-- Interpret finite tableau rows as the encoder's records without changing coordinates. -/
def encoderRow : InitialWitness.VerifierRow M w ≃ RestrictedRow M w where
  toFun r := ⟨r.1, r.2.1, r.2.2⟩
  invFun r := (r.label, r.state, r.stack)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two atom representations name exactly the same coordinates and values. -/
def encoderAtom :
    TM2MultistackCnf.Atom (fun k => ↥(verifierAlphabet M k)) M.tm.Λ M.tm.σ n w ≃
      InitialWitness.VerifierAtom M n w where
  toFun
    | (t, ⟨.label, q⟩) => (t, .inl q)
    | (t, ⟨.state, v⟩) => (t, .inr (.inl v))
    | (t, ⟨.cell k i, c⟩) => InitialWitness.cellAtom M t k i c
  invFun
    | (t, .inl q) => (t, ⟨.label, q⟩)
    | (t, .inr (.inl v)) => (t, ⟨.state, v⟩)
    | (t, .inr (.inr ⟨k, i, c⟩)) => (t, ⟨.cell k i, c⟩)
  left_inv := by rintro ⟨t, ⟨s, v⟩⟩; cases s <;> rfl
  right_inv := by rintro ⟨t, q | v | ⟨k, i, c⟩⟩ <;> rfl

/-- Both one-hot predicates test the same atom under the shared assignment. -/
theorem realises_encoderAtom (a : InitialWitness.VerifierAtom M n w → Bool) (t : Fin (n + 1))
    (r : InitialWitness.VerifierRow M w) :
    TM2MultistackCnf.Realises (a ∘ encoderAtom M) (TM2MultistackCnf.rowVars t) (encoderRow M r) ↔
      InitialWitness.Realises M a t r := by
  constructor
  · intro h
    exact ⟨h .label, h .state, fun k i => h (.cell k i)⟩
  · rintro ⟨hq, hv, hs⟩ s
    cases s with
    | label => exact hq
    | state => exact hv
    | cell k i => exact hs k i

/-- Enumerate just the verifier's finite control and supported stack values. -/
noncomputable def encoderAlphabet :
    TM2MultistackCnf.Alphabet (fun k => ↥(verifierAlphabet M k)) M.tm.Λ M.tm.σ where
  keys := Finset.univ.toList
  labels := Finset.univ.toList
  states := Finset.univ.toList
  symbols _ := Finset.univ.toList
  mem_keys _ := by simp
  mem_labels _ := by simp
  mem_states _ := by simp
  mem_symbols _ _ := by simp
  cap := max (Fintype.card (Option M.tm.Λ)) (max (Fintype.card M.tm.σ)
    (Finset.univ.sup fun k => Fintype.card (Cell (verifierAlphabet M k))))
  labels_le := by simp
  states_le := by
    simp only [Finset.length_toList, Finset.card_univ]
    exact (le_max_left _ _).trans (le_max_right _ _)
  symbols_le k := by
    simp only [Finset.length_toList, Finset.card_univ]
    exact (Finset.le_sup (f := fun k => Fintype.card (Cell (verifierAlphabet M k)))
      (Finset.mem_univ k)).trans ((le_max_right _ _).trans (le_max_right _ _))

noncomputable abbrev program := restrictProgram M.tm (verifierSeed M)
abbrev acceptingOutput := (encodeBool true).map M.outputAlphabet.symm

/-- Pack the whole canonical halt configuration with its supported output cells. -/
def acceptingRow (w : ℕ) : RestrictedRow M w :=
  let c := haltList M.tm (acceptingOutput M)
  ⟨c.l, c.var, fun k i =>
    match h : (c.stk k)[i.val]? with
    | none => none
    | some v => some ⟨v, verifier_halt_supported M true k v (List.mem_of_getElem? h)⟩⟩

noncomputable section

/-- Erasure recovers the exact halt label, reset register and stacks. -/
theorem erase_acceptingRow (w : ℕ) :
    eraseRow (acceptingRow M w) = pack w (haltList M.tm (acceptingOutput M)) := by
  apply TM2MultistackCnf.row_ext
  intro s
  cases s with
  | label | state => rfl
  | cell k i =>
    simp only [TM2MultistackCnf.value, eraseRow, acceptingRow, pack, window]
    split <;> simp_all

/-- Relabel the encoder's atoms so its path shares the initial block's dense numbering. -/
def relabel (f : Clauses V) (φ : V → U) : Clauses U :=
  f.map (List.map fun l => (φ l.1, l.2))

/-- Relabelling pulls back the same assignment. -/
theorem holds_relabel (a : U → Bool) (f : Clauses V) (φ : V → U) :
    Holds a (relabel f φ) ↔ Holds (a ∘ φ) f := by
  simp only [Holds, relabel]
  constructor
  · intro h c hc
    obtain ⟨l, hl, hv⟩ := h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hl
    exact ⟨j, hj, hv⟩
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hl, hv⟩ := h _ hd
    exact ⟨_, List.mem_map.mpr ⟨l, hl, rfl⟩, hv⟩

/-- All rows and transitions, followed by the pins for the entire accepting output. -/
def path (n w : ℕ) : Clauses (InitialWitness.VerifierAtom M n w) := by
  classical
  exact relabel (TM2MultistackCnf.pathClauses (encoderAlphabet M) (program M) n
    (acceptingRow M w)) (encoderAtom M)

/-- The path clauses decode to finite rows and the original bounded transitions. -/
theorem holds_path (a : InitialWitness.VerifierAtom M n w → Bool) :
    Holds a (path M n w) ↔
      ∃ r : Fin (n + 1) → InitialWitness.VerifierRow M w,
        (∀ i, InitialWitness.Realises M a i (r i)) ∧
        erase (r (Fin.last n)) = pack w (haltList M.tm (acceptingOutput M)) ∧
        ∀ i : Fin n,
          TM2Multistack.rowStep M.tm (erase (r i.castSucc)) = some (erase (r i.succ)) := by
  classical
  rw [path, holds_relabel, TM2MultistackCnf.holds_pathClauses]
  constructor
  · rintro ⟨r, hreal, hstep, hlast⟩
    refine ⟨fun i => (encoderRow M).symm (r i), fun i => ?_, ?_, fun i => ?_⟩
    · exact (realises_encoderAtom M a i _).mp (hreal i)
    · exact (congrArg eraseRow hlast).trans (erase_acceptingRow M w)
    · exact (nextRow_restrict_iff M.tm (verifierSeed M) _ _).mp (hstep i)
  · rintro ⟨r, hreal, hlast, hstep⟩
    refine ⟨fun i => encoderRow M (r i), fun i => (realises_encoderAtom M a i _).mpr (hreal i),
      fun i => (nextRow_restrict_iff M.tm (verifierSeed M) _ _).mpr (hstep i), ?_⟩
    exact eraseRow_injective (hlast.trans (erase_acceptingRow M w).symm)

/-- Replace the fixed initial endpoint with the exact arbitrary bounded witness clauses. -/
def clauses (x : List Bool) (b n w : ℕ) : Clauses (InitialWitness.VerifierAtom M n w) :=
  InitialWitness.initialClauses M n w x b ++ path M n w

/-- Serialize the shared atom family as unary CNF. -/
def encode (x : List Bool) (b n w : ℕ) : List Bool :=
  CnfSat.encodeFormula (number unaryIndex (clauses M x b n w))

/-- The free initial row and path share one assignment, so their row zero must agree. -/
theorem sat_encode_iff (x : List Bool) (b : ℕ) (hw : (encodeBitsWithEnd x).length + b ≤ w) :
    CnfSat.sat (encode M x b n w) ↔ ∃ u : List Bool, u.length ≤ b ∧
      FiniteTableau (verifierAlphabet M) n w ((encodeBitPair (x, u)).map M.inputAlphabet.symm)
        (acceptingOutput M) := by
  classical
  simp only [encode, clauses, sat_unaryIndex_iff M.tm, holds_append,
    InitialWitness.holds_initialClauses_packed M _ x b hw, holds_path M]
  constructor
  · rintro ⟨a, ⟨u, hu, s, hs, hinit⟩, r, hreal, hlast, hstep⟩
    have he := TM2MultistackCnf.Realises.unique
      ((realises_encoderAtom M a 0 _).mpr (hreal 0)) ((realises_encoderAtom M a 0 s).mpr hs)
    exact ⟨u, hu, r, (congrArg eraseRow he).trans hinit, hlast, hstep⟩
  · rintro ⟨u, hu, r, hinit, hlast, hstep⟩
    let a := TM2MultistackCnf.assignment (fun i => encoderRow M (r i)) ∘ (encoderAtom M).symm
    have ha (i : Fin (n + 1)) : InitialWitness.Realises M a i (r i) := by
      apply (realises_encoderAtom M a i _).mp
      simp only [a, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      exact TM2MultistackCnf.assignment_realises _ i
    exact ⟨a, ⟨u, hu, r 0, ha 0, hinit⟩, r, ha, hlast, hstep⟩

/-- The unary formula at the exact dimensions of the parameter stage. -/
def verifierCnf (b : Polynomial ℕ) (x : List Bool) : List Bool :=
  encode M x (b.eval x.length) ((stepLimit M.time b).eval x.length)
    ((stackWidth M.time b (TM2Multistack.machineBudget M.tm)).eval x.length)

/-- The bounded witness gives a real run with the exact accepting configuration. -/
theorem sat_verifierCnf_run_iff (b : Polynomial ℕ) (x : List Bool) :
    CnfSat.sat (verifierCnf M b x) ↔ ∃ u : List Bool, u.length ≤ b.eval x.length ∧
      Nonempty (TM2OutputsInTime M.tm ((encodeBitPair (x, u)).map M.inputAlphabet.symm)
        (some (acceptingOutput M)) ((stepLimit M.time b).eval x.length)) := by
  classical
  let n := (stepLimit M.time b).eval x.length
  let w := TM2Multistack.tableauWidth M.tm n (b.eval x.length)
    ((encodeBitsWithEnd x).map M.inputAlphabet.symm) (acceptingOutput M)
  unfold verifierCnf
  rw [stackWidth_eq, sat_encode_iff M x _ (InitialWitness.verifier_room M x _ n)]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  have room : ((encodeBitPair (x, u)).map M.inputAlphabet.symm).length +
      n * TM2Multistack.machineBudget M.tm ≤ w := by
    simp only [w, TM2Multistack.tableauWidth, encodeBitPair, List.length_map, List.length_append]
    exact (Nat.add_le_add_right (Nat.add_le_add_left hu _) _).trans (le_max_left ..)
  have hi := (Nat.le_add_right ..).trans room
  rw [finiteTableau_iff (verifierSeed M) hi (verifier_init_supported M _)]
  exact ⟨TM2Multistack.tableau_sound M.tm hi (le_max_right ..),
    TM2Multistack.tableau_complete M.tm room⟩

/-- The assembled canonical unary CNF is satisfiable exactly for an accepting bounded witness. -/
theorem sat_verifierCnf_iff (b : Polynomial ℕ) (x : List Bool) :
    CnfSat.sat (verifierCnf M b x) ↔ ∃ u : List Bool, u.length ≤ b.eval x.length ∧
      R (x, u) = true := by
  unfold verifierCnf
  rw [stackWidth_eq, sat_encode_iff M x _ (InitialWitness.verifier_room M x _ _)]
  simpa only [FiniteVerifierTableau, stepLimit_eval, prefix_length, encodeBitPair, List.map_append]
    using finiteVerifierTableau_iff M x (b.eval x.length)

/-- An upper bound on the combined clause count at the given dimensions. -/
def clauseCount (n w : ℕ) : ℕ :=
  atomCount M.tm (verifierAlphabet M) 0 w + 9 * w +
    TM2MultistackCnf.tableauCount (encoderAlphabet M) (program M) n w

/-- Both initial and path clauses have width bounded by a verifier-dependent constant. -/
def clauseWidth : ℕ := max 3 (TM2MultistackCnf.tableauWidth (encoderAlphabet M) (program M))

/-- Reuse the path bound by dropping the fixed-input pins from the full tableau bound. -/
theorem clauses_size (x : List Bool) (b n w : ℕ) :
    TM2MultistackCnf.SizeBound (clauses M x b n w) (clauseCount M n w) (clauseWidth M) := by
  classical
  let A := encoderAlphabet M
  let last := acceptingRow M w
  let f := TM2MultistackCnf.pathClauses A (program M) n last
  have size := TM2MultistackCnf.tableauClauses_size A (program M) n last last
  constructor
  · have hp : f.length ≤ TM2MultistackCnf.tableauCount A (program M) n w := by
      exact (List.prefix_append f _).length_le.trans size.count_le
    simpa only [clauses, clauseCount, List.length_append, path, relabel, List.length_map] using
      Nat.add_le_add (InitialWitness.initialClauses_count_le M n w x b) hp
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact (InitialWitness.initialClauses_width_le M x b h).trans (le_max_left ..)
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      rw [List.length_map]
      exact (size.width_le d (List.mem_append_left _ hd)).trans (le_max_right ..)

/-- The unary representation accounts for each literal's index as well as its polarity. -/
theorem encode_length_le (x : List Bool) (b n w : ℕ) :
    (encode M x b n w).length ≤ clauseCount M n w *
      (clauseWidth M * (atomCount M.tm (verifierAlphabet M) n w + 3) + 1) := by
  have size := clauses_size M x b n w
  exact (unary_encoded_length_le M.tm _ size.width_le).trans (Nat.mul_le_mul_right _ size.count_le)

/-- A natural-coefficient polynomial bounds the actual unary CNF length in the instance length. -/
def cnfSizePolynomial (b : Polynomial ℕ) : Polynomial ℕ :=
  let A := encoderAlphabet M
  let n := stepLimit M.time b
  let w := stackWidth M.time b (TM2Multistack.machineBudget M.tm)
  let slots := 2 + C A.keys.length * w
  let perRow := C (Fintype.card M.tm.Λ + 1) +
    (C (Fintype.card M.tm.σ) + w * C (∑ k, ((verifierAlphabet M k).card + 1)))
  let leaf := 2 + C A.keys.length * (w * C (A.cap + 1))
  let count := perRow + C 9 * w + ((n + 1) * (slots * C (1 + A.cap ^ 2)) +
    n * (C (TM2MultistackCnf.stepPatterns A (program M)) * leaf) + slots + slots)
  count * (C (clauseWidth M) * ((n + 1) * perRow + 3) + 1)

/-- The polynomial size bound applies to the exact unary bitstring in the SAT equivalence. -/
theorem verifierCnf_length_le (b : Polynomial ℕ) (x : List Bool) :
    (verifierCnf M b x).length ≤ (cnfSizePolynomial M b).eval x.length := by
  unfold verifierCnf
  apply (encode_length_le M x _ _ _).trans
  simp [cnfSizePolynomial, Polynomial.eval_finsetSum, clauseCount, atomCount,
    TM2MultistackCnf.tableauCount,
    TM2MultistackCnf.rowSlots, TM2MultistackCnf.leafCount]

#print axioms realises_encoderAtom
#print axioms erase_acceptingRow
#print axioms holds_path
#print axioms sat_encode_iff
#print axioms sat_verifierCnf_run_iff
#print axioms sat_verifierCnf_iff
#print axioms clauses_size
#print axioms verifierCnf_length_le

end
end OMA.S_opg_p_vs_np.CookLevinVerifierCnf
