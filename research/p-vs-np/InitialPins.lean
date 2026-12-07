import InitialWitness
import Dimensions

/-!
# Ordered instance and padding pins for the initial tableau

AI agents by Baris Ari

Number the three row-zero input atoms of cell `i` as `3*i`, `3*i+1` and
`3*i+2`. Decode these numbers back to the very atoms used by the initial
block. The resulting clause list includes the complete framed instance and
every padding unit in the order used by that block.
-/

namespace OMA.S_opg_p_vs_np.InitialEmitter

open CnfSat TM2Tableau
open Turing Computability

/-- Offsets for empty, false and true in an input cell. -/
def offset : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

/-- The writer's offsets are exactly the three cell-value codes. -/
def offsetEquiv : Option Bool ≃ Fin 3 where
  toFun v := ⟨offset v, by cases v with | none => decide | some b => cases b <;> decide⟩
  invFun s := if s.val = 0 then none else some (s.val = 2)
  left_inv v := by cases v with | none => rfl | some b => cases b <;> rfl
  right_inv := by decide

/-- A positive unit at input cell `i`. -/
def pin (i : ℕ) (v : Option Bool) : Formula :=
  [[⟨3 * i + offset v, true⟩]]

/-- List the positive units in cell order, skipping unrestricted cells. -/
def pinSlots (i : ℕ) : List (Option (Option Bool)) → Formula
  | [] => []
  | none :: cs => pinSlots (i + 1) cs
  | some v :: cs => pin i v ++ pinSlots (i + 1) cs

/-- The framed instance, the free witness window, and the trailing empty cells. -/
def slots (x : Bits) (w b : ℕ) : List (Option (Option Bool)) :=
  (encodeBitsWithEnd x).map (fun bit => some (some bit)) ++
    List.replicate b none ++ List.replicate (w - (encodeBitsWithEnd x).length - b) (some none)

/-- Bit stream for the ordered unit subblock. -/
def pinsBits (x : Bits) (w b : ℕ) : Bits := encodeFormula (pinSlots 0 (slots x w b))

/-- Encoding concatenation emits consecutive clause blocks. -/
theorem encode_append (a b : Formula) :
    encodeFormula (a ++ b) = encodeFormula a ++ encodeFormula b := by
  induction a with
  | nil => rfl
  | cons c a ih => simp [encodeFormula, ih, List.append_assoc]

/-- Bits for a single positive unit, including both terminators. -/
theorem encode_pin (i : ℕ) (v : Option Bool) :
    encodeFormula (pin i v) = [true, true] ++
      List.replicate (3 * i + offset v) true ++ [false, false] := by
  simp [pin, encodeFormula, encodeLiteral, encodeIndex, List.append_assoc]

/-- Splitting a stream at a cell boundary advances the index by that many cells. -/
theorem pinSlots_append (i : ℕ) (a b : List (Option (Option Bool))) :
    pinSlots i (a ++ b) = pinSlots i a ++ pinSlots (i + a.length) b := by
  induction a generalizing i with
  | nil => simp [pinSlots]
  | cons c a ih =>
    cases c <;> simp [pinSlots, ih, List.append_assoc, Nat.add_left_comm, Nat.add_comm]

/-- Skipping the free witness cells produces no units. -/
@[simp] theorem pinSlots_free (i k : ℕ) : pinSlots i (List.replicate k none) = [] := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, pinSlots] using ih (i + 1)

private theorem pinSlots_enumerate (i : ℕ) (s : List (Option (Option Bool))) :
    pinSlots i s = (List.finRange s.length).flatMap fun j =>
      (s[j.val]).toList.flatMap (pin (i + j.val)) := by
  induction s generalizing i with
  | nil => rfl
  | cons a s ih =>
    simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ,
      Nat.add_zero]
    have ht : (List.finRange s.length).flatMap (fun j =>
        s[j.val].toList.flatMap (pin (i + (j.val + 1)))) = pinSlots (i + 1) s := by
      rw [ih (i + 1)]
      apply List.flatMap_congr
      intro j _
      rw [show i + (j.val + 1) = i + 1 + j.val by omega]
    rw [ht]
    cases a <;> rfl

private theorem slots_length {x : Bits} {w b : ℕ}
    (room : (encodeBitsWithEnd x).length + b ≤ w) : (slots x w b).length = w := by
  simp only [slots, List.length_append, List.length_map, List.length_replicate]
  omega

/-- Every literal the writer emits is in its local row-zero numbering range. -/
theorem pinSlots_index_lt {x : Bits} {w b : ℕ}
    (room : (encodeBitsWithEnd x).length + b ≤ w) {cl : List Literal} {l : Literal}
    (hcl : cl ∈ pinSlots 0 (slots x w b)) (hl : l ∈ cl) : l.index < 3 * w := by
  rw [pinSlots_enumerate] at hcl
  obtain ⟨i, _, hv⟩ := List.mem_flatMap.mp hcl
  obtain ⟨v, _, h⟩ := List.mem_flatMap.mp hv
  obtain rfl := List.mem_singleton.mp h
  obtain rfl := List.mem_singleton.mp hl
  have hi := lt_of_lt_of_eq i.isLt (slots_length room)
  have hs := (offsetEquiv v).isLt
  change offset v < 3 at hs
  simp only [Nat.zero_add]
  omega

private theorem slots_get {x : Bits} {w b : ℕ} (i : ℕ) (hi : i < (slots x w b).length) :
    (slots x w b)[i] =
      if i < (encodeBitsWithEnd x).length then some (encodeBitsWithEnd x)[i]?
      else if (encodeBitsWithEnd x).length + b ≤ i then some none else none := by
  by_cases hp : i < (encodeBitsWithEnd x).length
  · rw [if_pos hp]
    simp [slots, hp]
  · rw [if_neg hp]
    simp only [slots] at hi ⊢
    split
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    · rw [List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simpa using Nat.le_of_not_gt hp), List.getElem_replicate]

variable {R : Bits × Bits → Bool}
variable (M : TM2ComputableInPolyTime encodeBitPair encodeBool R)

open InitialWitness (VerifierAtom inputAtom)

/-- Decode the emitted index to exactly the corresponding verifier input atom. -/
def decodeAtom (n w j : ℕ) : VerifierAtom M n w :=
  if h : j / 3 < w then
    inputAtom M n w ⟨j / 3, h⟩ (offsetEquiv.symm ⟨j % 3, Nat.mod_lt _ (by decide)⟩)
  else (0, .inl none)

/-- Every pin index has the correct cell and value, including the empty marker. -/
theorem decodeAtom_address (n w : ℕ) (i : Fin w) (v : Option Bool) :
    decodeAtom M n w (3 * i.val + offset v) = inputAtom M n w i v := by
  have hs : offset v < 3 := (offsetEquiv v).isLt
  have hd : (3 * i.val + offset v) / 3 = i.val := by omega
  simp [decodeAtom, hd, i.isLt, Nat.add_mod, Nat.mod_eq_of_lt hs]
  exact congrArg (inputAtom M n w i) (offsetEquiv.symm_apply_apply v)

/-- The units after the no-holes block in the original initial constraints. -/
noncomputable def originalPins (n w : ℕ) (x : Bits) (b : ℕ) : Clauses (VerifierAtom M n w) :=
  (List.finRange w).flatMap fun i =>
    if i.val < (encodeBitsWithEnd x).length then
      unit (inputAtom M n w i (encodeBitsWithEnd x)[i.val]?, true)
    else if (encodeBitsWithEnd x).length + b ≤ i.val then
      unit (inputAtom M n w i none, true)
    else []

/-- The literal decodings give the exact ordered clauses from the existing block. -/
theorem pinSlots_eq_original (n w : ℕ) (x : Bits) (b : ℕ)
    (room : (encodeBitsWithEnd x).length + b ≤ w) :
    (pinSlots 0 (slots x w b)).map
      (List.map fun l => (decodeAtom M n w l.index, l.polarity)) =
      originalPins M n w x b := by
  rw [pinSlots_enumerate, List.map_flatMap]
  generalize hs : slots x w b = s
  have hget (i : Fin s.length) := slots_get (x := x) (w := w) (b := b) i.val (hs ▸ i.isLt)
  have hlen := slots_length room
  rw [hs] at hlen
  subst w
  unfold originalPins
  apply List.flatMap_congr
  intro i _
  have hh := congrArg (fun a : List (Option (Option Bool)) => a[i.val]?) hs
  have hsi : i.val < (slots x s.length b).length := by rw [hs]; exact i.isLt
  rw [List.getElem?_eq_getElem hsi, List.getElem?_eq_getElem i.isLt] at hh
  injection hh with hh'
  rw [← hh', hget i, Nat.zero_add]
  split
  · simp [pin, unit, decodeAtom_address M n _ i]
  · split
    · simp [pin, unit, decodeAtom_address M n _ i]
    · rfl

/-- The emitted units occupy the final, consecutive subblock of the initial formula. -/
theorem initial_eq_append (n w : ℕ) (x : Bits) (b : ℕ) :
    ∃ before, InitialWitness.initialClauses M n w x b = before ++ originalPins M n w x b := by
  let fixed := InitialWitness.fixedClauses M n w
  let hot := windowClauses [none, some false, some true] (inputAtom M n w)
  let holes := TM2Control.noHoleClauses (inputAtom M n w)
  refine ⟨fixed ++ hot ++ holes, ?_⟩
  change fixed ++ (hot ++ (holes ++ originalPins M n w x b)) = _
  simp only [List.append_assoc]

/-- Replacing the concrete pin indices by the established unary indices gives the exact bits. -/
theorem established_numbering (n w : ℕ) (x : Bits) (b : ℕ)
    (room : (encodeBitsWithEnd x).length + b ≤ w) :
    encodeFormula ((pinSlots 0 (slots x w b)).map (List.map fun l =>
      ⟨TM2FiniteAlphabet.unaryIndex (decodeAtom M n w l.index), l.polarity⟩)) =
      encodeFormula (number TM2FiniteAlphabet.unaryIndex (originalPins M n w x b)) := by
  rw [← pinSlots_eq_original M n w x b room]
  simp only [number, List.map_map, Function.comp_def]

#print axioms pinSlots_eq_original
#print axioms initial_eq_append
#print axioms established_numbering

end OMA.S_opg_p_vs_np.InitialEmitter
