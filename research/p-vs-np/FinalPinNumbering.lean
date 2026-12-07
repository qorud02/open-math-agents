import MultistackCnf

/-!
# A computable numbering with the accepting units first

AI agents by Baris Ari

List the atoms pinned in the last row in encoder order, then append each remaining
atom once. The final-row clauses are consequently the positive units at consecutive
indices starting at zero. The same numbering can be used for every tableau block.
-/

namespace OMA.S_opg_p_vs_np.FinalEmitter

open Function TM2Tableau TM2MultistackCnf

variable {K Λ σ : Type} {Γ : K → Type}
variable (A : Alphabet Γ Λ σ) {n w : ℕ}

/-- The atom pinned at a slot of the last row. -/
def pinAtom (r : Row Γ Λ σ w) (s : Slot K w) : Atom Γ Λ σ n w :=
  rowVars (Fin.last n) s (value r s)

/-- The atoms of the final positive units, in clause order. -/
def pinAtoms (r : Row Γ Λ σ w) : List (Atom Γ Λ σ n w) :=
  (A.slots w).map (pinAtom r)

/-- The label, register and all stack cells each contribute one pin. -/
theorem pinAtoms_length (r : Row Γ Λ σ w) :
    (pinAtoms A (n := n) r).length = 2 + A.keys.length * w := by
  simp [pinAtoms, Alphabet.slots, List.length_flatMap, List.map_const', List.sum_replicate]
  omega

/-- Distinct keys give disjoint lists of cells, separate from the two control slots. -/
private theorem slots_nodup (h : A.keys.Nodup) : (A.slots w).Nodup := by
  unfold Alphabet.slots
  simp only [List.nodup_cons, List.mem_cons, List.mem_flatMap, List.mem_map]
  refine ⟨by simp, by simp, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
  · intro k _
    exact (List.nodup_finRange w).map fun _ _ h => Slot.cell.inj h |>.2
  · apply h.imp
    intro j k hjk
    change List.Disjoint ((List.finRange w).map (Slot.cell j))
      ((List.finRange w).map (Slot.cell k))
    simp only [List.disjoint_left, List.mem_map]
    rintro _ ⟨i, _, rfl⟩ ⟨l, _, he⟩
    exact hjk (Slot.cell.inj he).1.symm

/-- Unique stack keys give one distinct pinned atom at each slot. -/
theorem pinAtoms_nodup (h : A.keys.Nodup) (r : Row Γ Λ σ w) :
    (pinAtoms A (n := n) r).Nodup :=
  (slots_nodup A h).map fun _ _ e => congrArg (fun a => a.2.1) e

/-- Enumerate every typed atom before choosing a numbering. -/
def allAtoms (n w : ℕ) : List (Atom Γ Λ σ n w) :=
  (List.finRange (n + 1)).flatMap fun t =>
    (A.slots w).flatMap fun s => (A.values s).map (rowVars t s)

/-- Every row, slot and permitted value occurs in the underlying enumeration. -/
theorem mem_allAtoms (a : Atom Γ Λ σ n w) : a ∈ allAtoms A n w := by
  obtain ⟨t, s, v⟩ := a
  simp only [allAtoms, List.mem_flatMap, List.mem_finRange, List.mem_map, mem_slots,
    mem_values, true_and]
  exact ⟨t, s, v, rfl⟩

variable [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)]

/-- Complete a preferred prefix by listing the remaining atoms once. -/
def completeEnumeration (p : List (Atom Γ Λ σ n w)) : List (Atom Γ Λ σ n w) :=
  p ++ ((allAtoms A n w).filter (fun a => decide (a ∉ p))).dedup

/-- Every atom occurs, even when the preferred prefix mentions only some of them. -/
theorem mem_completeEnumeration (p : List (Atom Γ Λ σ n w)) (a : Atom Γ Λ σ n w) :
    a ∈ completeEnumeration A p := by
  by_cases h : a ∈ p
  · exact List.mem_append_left _ h
  · simp [completeEnumeration, h, mem_allAtoms]

/-- Completing a duplicate-free prefix preserves uniqueness. -/
theorem completeEnumeration_nodup {p : List (Atom Γ Λ σ n w)} (hp : p.Nodup) :
    (completeEnumeration A p).Nodup := by
  refine List.nodup_append'.mpr ⟨hp, List.nodup_dedup _, ?_⟩
  intro a ha hb
  exact (of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp hb)).2) ha

/-- Search and list lookup are inverse for any completed duplicate-free prefix. -/
def completeEquiv {p : List (Atom Γ Λ σ n w)} (hp : p.Nodup) :
    Atom Γ Λ σ n w ≃ Fin (completeEnumeration A p).length where
  toFun a := ⟨(completeEnumeration A p).idxOf a,
    List.idxOf_lt_length_iff.mpr (mem_completeEnumeration A p a)⟩
  invFun i := (completeEnumeration A p)[i.val]
  left_inv a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_completeEnumeration A p a))
  right_inv i := Fin.ext ((completeEnumeration_nodup A hp).idxOf_getElem i.val i.isLt)

/-- Completing a prefix leaves every identifier in the prefix unchanged. -/
theorem idxOf_completeEnumeration_of_mem {p : List (Atom Γ Λ σ n w)} {a : Atom Γ Λ σ n w}
    (ha : a ∈ p) : (completeEnumeration A p).idxOf a = p.idxOf a := by
  rw [completeEnumeration, List.idxOf_append_of_mem ha]

/-- Put the pinned atoms first and keep one copy of each remaining atom. -/
def enumeration (r : Row Γ Λ σ w) : List (Atom Γ Λ σ n w) :=
  completeEnumeration A (pinAtoms A r)

/-- The list contains every atom. -/
theorem mem_enumeration (r : Row Γ Λ σ w) (a : Atom Γ Λ σ n w) :
    a ∈ enumeration A r := mem_completeEnumeration A _ a

/-- With unique stack keys, the list enumerates every atom exactly once. -/
theorem enumeration_nodup (h : A.keys.Nodup) (r : Row Γ Λ σ w) :
    (enumeration A (n := n) r).Nodup :=
  completeEnumeration_nodup A (pinAtoms_nodup A h r)

/-- Compute the dense index by searching the finite list. -/
def index (r : Row Γ Λ σ w) (a : Atom Γ Λ σ n w) : ℕ :=
  (enumeration A r).idxOf a

/-- Index and list lookup are inverse on the entire tableau universe. -/
def indexEquiv (h : A.keys.Nodup) (r : Row Γ Λ σ w) :
    Atom Γ Λ σ n w ≃ Fin (enumeration A (n := n) r).length :=
  completeEquiv A (pinAtoms_nodup A h r)

/-- The pin at list position i receives index i. -/
theorem index_get_pin (h : A.keys.Nodup) (r : Row Γ Λ σ w)
    (i : Fin (pinAtoms A (n := n) r).length) :
    index A r (pinAtoms A r)[i.val] = i.val := by
  rw [index, enumeration, idxOf_completeEnumeration_of_mem A (List.getElem_mem i.isLt)]
  exact (pinAtoms_nodup A h r).idxOf_getElem i.val i.isLt

/-- The formula of consecutive positive units beginning at start. -/
def units (start : ℕ) : ℕ → CnfSat.Formula
  | 0 => []
  | count + 1 => [⟨start, true⟩] :: units (start + 1) count

/-- Consecutive units enumerate the indices in a finite range shifted by start. -/
private theorem units_eq_map (start count : ℕ) :
    units start count = (List.finRange count).map (fun i => [⟨start + i.val, true⟩]) := by
  induction count generalizing start with
  | zero => rfl
  | succ c ih =>
    simp only [units, List.finRange_succ, List.map_cons, Fin.val_zero, Nat.add_zero, ih,
      List.map_map, Function.comp_def, Fin.val_succ]
    simp [Nat.add_right_comm, Nat.add_assoc]

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)] in
/-- Any numbering with the final prefix gives the same ordered positive units. -/
theorem number_pinRow_of_index (r : Row Γ Λ σ w) (idx : Atom Γ Λ σ n w → ℕ)
    (hidx : ∀ i : Fin (pinAtoms A (n := n) r).length, idx (pinAtoms A r)[i.val] = i.val) :
    number idx (pinRow A (rowVars (Fin.last n)) r) =
      units 0 (2 + A.keys.length * w) := by
  have hp : pinRow A (rowVars (Fin.last n)) r =
      (pinAtoms A (n := n) r).map (fun a => [(a, true)]) := by
    unfold pinRow pinAtoms
    rw [List.map_map, List.map_eq_flatMap]
    rfl
  rw [hp, ← pinAtoms_length (n := n) A r, units_eq_map]
  simp only [number, List.map_map, Function.comp_def, List.map_cons, List.map_nil, Nat.zero_add]
  rw [← List.ofFn_getElem_eq_map, ← List.ofFn_eq_map]
  simp only [hidx]

/-- Numbering the encoder's final block gives these exact ordered positive units. -/
theorem number_pinRow (h : A.keys.Nodup) (r : Row Γ Λ σ w) :
    number (index A r) (pinRow A (rowVars (Fin.last n)) r) =
      units 0 (2 + A.keys.length * w) :=
  number_pinRow_of_index A r (index A r) (index_get_pin A h r)

#print axioms indexEquiv
#print axioms number_pinRow

end OMA.S_opg_p_vs_np.FinalEmitter
