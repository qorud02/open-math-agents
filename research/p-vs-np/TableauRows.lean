import TM2Tableau

/-!
# The one-hot prefix of the restricted unary tableau

AI agents by Baris Ari

A stack over `Unit` has two possible cell values: empty and occupied. The existing encoder
emits three clauses per cell, in row-major order. Its variable indices for cell `i` are
`2 * i` and `2 * i + 1`. We identify that prefix exactly, including both orders of the two
negative literals, so a writer can generate it from the dimensions alone.
-/

namespace OMA.S_opg_p_vs_np.TM2Tableau.RowWriter

open CnfSat

/-- Number empty cells first and occupied cells second. -/
def symbols : Option Unit ≃ Fin 2 where
  toFun := fun x => if x.isSome then 1 else 0
  invFun := fun x => if x = 0 then none else some ()
  left_inv := by rintro (_ | ⟨⟩) <;> rfl
  right_inv := by decide

/-- The positive clause precedes the two ordered exclusion clauses. -/
def polarity (stage : Fin 6) : Bool := decide (stage.val < 2)

/-- Stages 1, 3 and 4 use the occupied-cell variable. -/
def high (stage : Fin 6) : Bool := decide (stage = 1 ∨ stage = 3 ∨ stage = 4)

/-- Every second literal finishes its clause. -/
def closes (stage : Fin 6) : Bool := decide (stage.val % 2 = 1)

/-- A literal, followed by the clause delimiter when appropriate. -/
def token (base : ℕ) (stage : Fin 6) : Bits :=
  encodeLiteral ⟨base + (high stage).toNat, polarity stage⟩ ++
    if closes stage then [false] else []

/-- The six literal emissions for one cell. -/
def block (base : ℕ) : Bits :=
  token base 0 ++ token base 1 ++ token base 2 ++ token base 3 ++
    token base 4 ++ token base 5

/-- Emit `count` consecutive one-hot blocks starting at `base`. -/
def blocks (base : ℕ) : ℕ → Bits
  | 0 => []
  | count + 1 => block base ++ blocks (base + 2) count

/-- The structural bits depend only on row count and window width. -/
def rowsBits (dimensions : ℕ × ℕ) : Bits := blocks 0 (dimensions.1 * dimensions.2)

/-- Each of the two indices appears three times, with literal headers and clause delimiters. -/
theorem block_length (base : ℕ) : (block base).length = 6 * base + 24 := by
  simp only [block, token, encodeLiteral, encodeIndex, List.length_append, List.length_cons,
    List.length_replicate, List.length_nil]
  simp (config := { decide := true }) [high]
  omega

/-- Exact unary output length, including each clause delimiter. -/
theorem blocks_length (base count : ℕ) :
    (blocks base count).length = count * (6 * base + 18 + 6 * count) := by
  induction count generalizing base with
  | zero => simp [blocks]
  | succ count ih => simp only [blocks, List.length_append, block_length, ih]; ring

/-- Formula concatenation is raw concatenation in the existing CNF encoder. -/
private theorem encode_append (xs ys : Clauses V) (index : V → ℕ) :
    encodeFormula (number index (xs ++ ys)) =
      encodeFormula (number index xs) ++ encodeFormula (number index ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [number, List.cons_append, List.map_cons, encodeFormula] at ih ⊢
    rw [ih, List.append_assoc, List.cons_append]

/-- Clause enumeration can be encoded one component at a time. -/
private theorem encode_flatMap (xs : List X) (f : X → Clauses V) (index : V → ℕ) :
    encodeFormula (number index (xs.flatMap f)) =
      xs.flatMap (fun x => encodeFormula (number index (f x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, encode_append, ih]

/-- Adjacent runs of blocks split at the corresponding unary variable index. -/
private theorem blocks_append (base a b : ℕ) :
    blocks base (a + b) = blocks base a ++ blocks (base + 2 * a) b := by
  induction a generalizing base with
  | zero => simp [blocks]
  | succ a ih =>
    rw [Nat.succ_add, blocks, blocks, ih]
    simp only [List.append_assoc, show base + 2 + 2 * a = base + 2 * (a + 1) by omega]

/-- A run of blocks is the enumeration of its consecutive cell addresses. -/
private theorem blocks_flatMap (base count : ℕ) :
    blocks base count = (List.finRange count).flatMap (fun i => block (base + 2 * i.val)) := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
    rw [blocks, List.finRange_succ, List.flatMap_cons, List.flatMap_map, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    exact List.flatMap_congr fun i _ => congrArg block (by omega)

/-- Flattening the rectangle preserves row-major address order. -/
private theorem blocks_rectangle (base rows w : ℕ) :
    blocks base (rows * w) = (List.finRange rows).flatMap (fun i =>
      (List.finRange w).flatMap (fun j => block (base + 2 * (j.val + w * i.val)))) := by
  induction rows generalizing base with
  | zero => simp [blocks]
  | succ rows ih =>
    rw [Nat.succ_mul, Nat.add_comm (rows * w) w, blocks_append, ih, blocks_flatMap,
      List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    exact List.flatMap_congr fun i _ => List.flatMap_congr fun j _ =>
      congrArg block (by ring)

/-- The two-symbol cell block is exactly the original numbered one-hot clause list. -/
private theorem encode_oneHot {n w : ℕ} (i : Fin (n + 1)) (j : Fin w) :
    encodeFormula (number ((↑) ∘ traceNumbering symbols)
      (oneHot (alphabet symbols) (fun x => (i, j, x)))) = block (2 * (j.val + w * i.val)) := by
  have hs : alphabet symbols = [none, some ()] := rfl
  have low : (traceNumbering symbols (i, j, none)).val = 2 * (j.val + w * i.val) := by
    change 0 + 2 * j.val + (w * 2) * i.val = _
    ring
  have top : (traceNumbering symbols (i, j, some ())).val =
      2 * (j.val + w * i.val) + 1 := by
    change 1 + 2 * j.val + (w * 2) * i.val = _
    ring
  simp (config := { decide := true }) [hs, oneHot, number, encodeFormula, low, top, block,
    token, high, polarity, List.append_assoc]

/-- The writer's output is the encoder's complete one-hot prefix, in the same order. -/
theorem rows_eq_encoder (n w : ℕ) :
    rowsBits (n + 1, w) = encodeFormula (number ((↑) ∘ traceNumbering symbols)
      ((List.finRange (n + 1)).flatMap fun i =>
        windowClauses (alphabet symbols) (fun (j : Fin w) x => (i, j, x)))) := by
  rw [rowsBits, blocks_rectangle, encode_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  rw [windowClauses, encode_flatMap]
  exact List.flatMap_congr fun j _ => by simpa using (encode_oneHot i j).symm

/-- The remaining encoder bits are the transition and two endpoint blocks. -/
def traceSuffix {n : ℕ} (w : ℕ) (ops : Fin n → StackOp Unit) (first last : List Unit) : Bits :=
  let slot (i : Fin (n + 1)) (j : Fin w) (x : Option Unit) : TraceAtom n w Unit := (i, j, x)
  encodeFormula (number ((↑) ∘ traceNumbering symbols)
    (((List.finRange n).flatMap fun i =>
      stackClauses (alphabet symbols) (slot i.castSucc) (slot i.succ) (ops i)) ++
      pinWindow (slot 0) (window w first) ++ pinWindow (slot (Fin.last n)) (window w last)))

/-- Equality holds for every fixed schedule and pair of endpoint words. -/
theorem encodeTrace_eq_rows_append {n : ℕ} (w : ℕ) (ops : Fin n → StackOp Unit)
    (first last : List Unit) :
    encodeTrace symbols w ops first last = rowsBits (n + 1, w) ++ traceSuffix w ops first last := by
  rw [rows_eq_encoder]
  simp only [encodeTrace, traceClauses, traceSuffix, List.append_assoc, encode_append]

#print axioms rows_eq_encoder
#print axioms encodeTrace_eq_rows_append

end OMA.S_opg_p_vs_np.TM2Tableau.RowWriter
