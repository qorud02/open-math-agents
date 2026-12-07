import RowClauseMachine
import SharedPinNumbering
import VerifierCnf

/-!
# The exact shared-numbered multistack row clauses

AI agents by Baris Ari

The row clause order is the order of `Alphabet.slots`, then the value order of
each slot. The shared numbering gives distinct IDs to distinct typed values.
Here the IDs are prepared as data for the finite writer, whose input is unary.
-/

namespace OMA.S_opg_p_vs_np.TM2MultistackCnf

open CnfSat Function Turing TM2Multistack TM2Tableau FinalEmitter
open TM2Tableau.RowWriter.RowClauses

variable {K : Type} {Γ : K → Type} {Λ σ : Type} {n w : ℕ}
variable [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)]
variable (A : Alphabet Γ Λ σ)

/-- Form the writer input in slot and value order, with the alphabet's own arity cap. -/
def rowIDInput (idx : Vars Γ Λ σ w ℕ) (hn : ∀ s : Slot K w, (A.values s).Nodup)
    (hi : ∀ s, Injective (idx s)) : SlotInput A.cap :=
  ⟨(A.slots w).map (fun s => (A.values s).map (idx s)), by
    intro ids h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    exact ⟨by simpa using values_length_le A s, (hn s).map (hi s)⟩⟩

/-- The writer's formula is the typed row clause list with the supplied numbering. -/
theorem clauses_rowIDInput {V : Type} (v : Vars Γ Λ σ w V) (idx : V → ℕ)
    (hn : ∀ s : Slot K w, (A.values s).Nodup)
    (hi : ∀ s, Injective (fun x => idx (v s x))) :
    RowWriter.RowClauses.clauses (rowIDInput A (fun s x => idx (v s x)) hn hi).1 =
      number idx (rowClauses A v) := by
  simp only [rowIDInput, RowWriter.RowClauses.clauses, List.flatMap_map, rowClauses, number,
    List.map_flatMap]
  apply List.flatMap_congr
  intro s _
  change number id (oneHot ((A.values s).map (fun x => idx (v s x))) id) =
    number idx (oneHot (A.values s) (v s))
  rw [number_oneHot (A.values s) (v s) idx, oneHot_map _ _ _ (hi s).injOn]
  rfl

variable [DecidableEq K]
variable (last : Row Γ Λ σ w) (k : K) (c : Fin 3 → Option (Γ k))

private theorem sharedIndex_value_injective (t : Fin (n + 1)) (s : Slot K w) :
    Injective (fun x => sharedIndex A last k c (rowVars t s x)) := by
  intro x y h
  have he := (List.idxOf_inj (mem_sharedEnumeration A last k c (rowVars t s x))).mp h
  exact eq_of_heq (Sigma.mk.inj (congrArg Prod.snd he)).2

/-- The structured input supplying the shared IDs for a numbered row. -/
def sharedRowInput (hn : ∀ s : Slot K w, (A.values s).Nodup)
    (t : Fin (n + 1)) : SlotInput A.cap :=
  rowIDInput A (fun s x => sharedIndex A last k c (rowVars t s x)) hn
    (sharedIndex_value_injective A last k c t)

/-- The TM2 halts with the exact shared-numbered row clauses, within its quadratic clock. -/
theorem run_sharedRow (hn : ∀ s : Slot K w, (A.values s).Nodup) (t : Fin (n + 1)) :
    let xs := sharedRowInput A last k c hn t
    Nonempty (TM2OutputsInTime (rowMachine A.cap).tm (encodeSlots xs.1)
      (some (encodeFormula (number (sharedIndex A last k c) (rowClauses A (rowVars t)))))
      ((rowTime A.cap).eval (encodeSlots xs.1).length)) := by
  simpa [outputBits, sharedRowInput, clauses_rowIDInput] using
    run_rowMachine A.cap (sharedRowInput A last k c hn t)

/-- The canonical verifier lists meet the writer's distinctness condition. -/
theorem encoderValues_nodup {R : Bits × Bits → Bool}
    (M : TM2ComputableInPolyTime encodeBitPair Computability.encodeBool R) (s : Slot M.tm.K w) :
    ((CookLevinVerifierCnf.encoderAlphabet M).values s).Nodup := by
  cases s <;> exact Finset.nodup_toList _

end OMA.S_opg_p_vs_np.TM2MultistackCnf
