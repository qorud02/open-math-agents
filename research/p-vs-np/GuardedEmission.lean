import MultistackCnf
import Lean

/-!
# Ordered emission of guarded multi-stack transitions

AI agents by Baris Ari

Compile the general transition once at a given width, using a two-row symbolic address space.
Instantiate the template in clause order, computing variable numbers from a single row layout.
-/

namespace OMA.S_opg_p_vs_np.GuardedEmission

open Turing TM2Tableau TM2MultistackCnf

-- Refer to the pinned encoder's private helpers in the correspondence proofs.
open Lean Elab Command in
run_cmd
  let ns := Name.mkNum `_private.MultistackCnf 0 ++ `OMA.S_opg_p_vs_np.TM2MultistackCnf
  for name in [`whenValue, `emitCell, `emitLeaf] do
    elabCommand (← `(private abbrev $(mkIdent name):ident := @$(mkCIdent (ns ++ name)):ident))

variable {K Λ σ : Type} {Γ : K → Type} {w : ℕ}
variable (A : Alphabet Γ Λ σ)

/-- Change the variables of a CNF while preserving the order and polarity of all literals. -/
def rename (f : V → U) (cs : Clauses V) : Clauses U :=
  cs.map (List.map fun (a, p) => (f a, p))

/-- Renaming distributes over ordered enumeration. -/
private theorem rename_flatMap (f : V → U) (xs : List X) (cs : X → Clauses V) :
    rename f (xs.flatMap cs) = xs.flatMap (fun x => rename f (cs x)) :=
  List.map_flatMap

/-- Renaming distributes over concatenation. -/
@[simp] private theorem rename_append (f : V → U) (cs ds : Clauses V) :
    rename f (cs ++ ds) = rename f cs ++ rename f ds :=
  List.map_append

/-- A unit clause retains its polarity. -/
@[simp] private theorem rename_unit (f : V → U) (l : V × Bool) :
    rename f (unit l) = unit (f l.1, l.2) := rfl

/-- Guarding commutes with renaming both the conditions and the consequent. -/
@[simp] private theorem rename_guard (f : V → U) (g : List (V × Bool)) (cs : Clauses V) :
    rename f (guard g cs) = guard (g.map fun (a, p) => (f a, p)) (rename f cs) := by
  simp [rename, TM2Tableau.guard, List.map_map, Function.comp_def]

/-- An observation tests the same constant or guards the renamed source cell. -/
@[simp] private theorem rename_observation [DecidableEq α] (f : V → U)
    (src : Fin w → Option α → V) (e : Expr α w) (x : Option α) (cs : Clauses V) :
    rename f (whenValue src e x cs) =
      whenValue (fun i y => f (src i y)) e x (rename f cs) := by
  cases e with
  | inl y =>
    change rename f (if y = x then cs else []) = if y = x then rename f cs else []
    split <;> rfl
  | inr i => exact rename_guard f [(src i x, true)] cs

/-- Renaming preserves both constant writes and dependent copies. -/
private theorem rename_cell (f : V → U) (xs : List (Option α))
    (src dst : Fin w → Option α → V) (j : Fin w) (e : Expr α w) :
    rename f (emitCell xs src dst j e) =
      emitCell xs (fun i x => f (src i x)) (fun i x => f (dst i x)) j e := by
  cases e with
  | inl x => rfl
  | inr i =>
    change rename f (copyCell xs src dst i.val j) =
      copyCell xs (fun i x => f (src i x)) (fun i x => f (dst i x)) i.val j
    simp [copyCell, i.isLt, rename_flatMap]

/-- The leaf writes the same successor values at their renamed addresses. -/
@[simp] private theorem rename_leaf (f : V → U) (src dst : Vars Γ Λ σ w V)
    (q : Option Λ) (v : σ) (s : Windows Γ w) :
    rename f (emitLeaf A src dst q v s) =
      emitLeaf A (fun a x => f (src a x)) (fun a x => f (dst a x)) q v s := by
  change rename f (unit (dst .label q, true) ++ unit (dst .state v, true) ++
    A.keys.flatMap (fun k => (List.finRange w).flatMap fun i =>
      emitCell (A.symbols k) (fun j => src (.cell k j)) (fun j => dst (.cell k j)) i (s k i))) = _
  simp only [rename_append, rename_unit, rename_flatMap, rename_cell]
  rfl

variable [DecidableEq K] [∀ k, DecidableEq (Γ k)]

/-- Renaming preserves the exact literal and clause order of every guarded statement. -/
theorem rename_stmtClauses (f : V → U) (src dst : Vars Γ Λ σ w V)
    (q : TM2.Stmt Γ Λ σ) (v : σ) (s : Windows Γ w) :
    rename f (stmtClauses A src dst q v s) =
      stmtClauses A (fun a x => f (src a x)) (fun a x => f (dst a x)) q v s := by
  induction q generalizing v s with
  | push k g q ih =>
    by_cases hw : 0 < w
    · simp only [stmtClauses, if_pos hw, rename_flatMap]
      apply List.flatMap_congr
      intro x _
      by_cases hx : x = none
      · simp only [if_pos hx, rename_observation, ih]
      · simp only [if_neg hx, rename_observation]; rfl
    · simp [stmtClauses, hw, rename]
  | peek k g q ih | pop k g q ih =>
    simp only [stmtClauses, rename_flatMap, rename_observation, ih]
  | load g q ih => exact ih _ _
  | branch g q r ihq ihr => cases h : g v <;> simp [stmtClauses, h, ihq, ihr]
  | goto g | halt => simp only [stmtClauses, rename_leaf]

/-- A coordinate and a value, with no row number yet attached. -/
abbrev Coordinate (Γ : K → Type) (Λ σ : Type) (w : ℕ) :=
  Σ a : Slot K w, Value Γ Λ σ a

/-- False selects the source row and true selects its successor. -/
abbrev Address (Γ : K → Type) (Λ σ : Type) (w : ℕ) := Bool × Coordinate Γ Λ σ w

private def relativeVars (side : Bool) : Vars Γ Λ σ w (Address Γ Λ σ w) :=
  fun a x => (side, ⟨a, x⟩)

/-- The same two-row template serves every transition at a given width. -/
def template (program : Λ → TM2.Stmt Γ Λ σ) (w : ℕ) : Clauses (Address Γ Λ σ w) :=
  stepClauses A program (relativeVars false) (relativeVars true)

/-- Materialise a relative address at two specified rows. -/
def place {n : ℕ} (i j : Fin (n + 1)) (a : Address Γ Λ σ w) : Atom Γ Λ σ n w :=
  (if a.1 then j else i, a.2)

/-- Instantiating the template gives exactly the original step clauses. -/
theorem place_template (program : Λ → TM2.Stmt Γ Λ σ) {n : ℕ} (i j : Fin (n + 1)) :
    rename (place i j) (template A program w) =
      stepClauses A program (rowVars i) (rowVars j) := by
  simp only [template, stepClauses, rename_flatMap, rename_guard, List.map_cons, List.map_nil]
  apply List.flatMap_congr
  intro q _
  apply List.flatMap_congr
  intro v _
  cases q with
  | none =>
    exact congrArg (guard _) (rename_leaf (w := w) A (place i j) (relativeVars false)
      (relativeVars true) none v identityWindows)
  | some q =>
    exact congrArg (guard _) (rename_stmtClauses (w := w) A (place i j) (relativeVars false)
      (relativeVars true) (program q) v identityWindows)

/-- The row-local list used by the original numbering, with its duplicates preserved. -/
def layout (w : ℕ) : List (Coordinate Γ Λ σ w) :=
  (A.slots w).flatMap fun a => (A.values a).map fun x => ⟨a, x⟩

omit [DecidableEq K] [∀ k, DecidableEq (Γ k)] in
/-- The row-local layout includes every well-typed coordinate. -/
theorem mem_layout (a : Coordinate Γ Λ σ w) : a ∈ layout A w :=
  List.mem_flatMap.mpr ⟨a.1, by simp, List.mem_map.mpr ⟨a.2, by simp, rfl⟩⟩

variable [DecidableEq Λ] [DecidableEq σ]

/-- Store a function on its finite enumeration and read its first matching entry. -/
private def tabulate [DecidableEq X] (xs : List X) (cover : ∀ x, x ∈ xs) (f : X → Y) :
    X → Y :=
  let entries := xs.map f
  fun x => entries[xs.idxOf x]'(by
    change xs.idxOf x < (xs.map f).length
    rw [List.length_map]
    exact List.idxOf_lt_length_of_mem (cover x))

/-- Looking up a covered entry recovers the original function. -/
@[simp] private theorem tabulate_eq [DecidableEq X] (xs : List X) (cover : ∀ x, x ∈ xs)
    (f : X → Y) : tabulate xs cover f = f := by
  funext x
  unfold tabulate
  rw [List.getElem_map, List.getElem_idxOf (List.idxOf_lt_length_of_mem (cover x))]

/-- Replace the operations at each statement node by finite lookups. -/
private def freezeStmt : TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | .push k f q => .push k (tabulate A.states A.mem_states f) (freezeStmt q)
  | .peek k f q => .peek k
      (tabulate A.states A.mem_states (fun v => tabulate (A.symbols k) (A.mem_symbols k) (f v)))
      (freezeStmt q)
  | .pop k f q => .pop k
      (tabulate A.states A.mem_states (fun v => tabulate (A.symbols k) (A.mem_symbols k) (f v)))
      (freezeStmt q)
  | .load f q => .load (tabulate A.states A.mem_states f) (freezeStmt q)
  | .branch f q r => .branch (tabulate A.states A.mem_states f) (freezeStmt q) (freezeStmt r)
  | .goto f => .goto (tabulate A.states A.mem_states f)
  | .halt => .halt

omit [DecidableEq K] [DecidableEq Λ] in
/-- Freezing the statement preserves each operation at each node. -/
@[simp] private theorem freezeStmt_eq (q : TM2.Stmt Γ Λ σ) : freezeStmt A q = q := by
  induction q <;> simp [freezeStmt, *]

/-- Build a template using width-independent program tables. -/
def tableTemplate (program : Λ → TM2.Stmt Γ Λ σ) (w : ℕ) :
    Clauses (Address Γ Λ σ w) :=
  let table := tabulate A.labels A.mem_labels (fun q => q.elim .halt (freezeStmt A ∘ program))
  template A (fun q => table (some q)) w

/-- Precomputing the program tables leaves the relative template unchanged. -/
@[simp] theorem tableTemplate_eq (program : Λ → TM2.Stmt Γ Λ σ) (w : ℕ) :
    tableTemplate A program w = template A program w := by
  simp [tableTemplate, Function.comp_def]

/-- Tagging every entry with the same row preserves its first occurrence. -/
private theorem idxOf_map_pair [DecidableEq R] [DecidableEq B] (r : R) (a : B)
    (xs : List B) : (xs.map (Prod.mk r)).idxOf (r, a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst x; simp
    · rw [List.map_cons, List.idxOf_cons_ne _ (by simpa using h), List.idxOf_cons_ne _ h, ih]

/-- First occurrence in a product enumeration splits into row and column. -/
private theorem idxOf_rows [DecidableEq R] [DecidableEq B] (r : R) (a : B)
    (xs : List B) (ha : a ∈ xs) (rs : List R) (hr : r ∈ rs) :
    (rs.flatMap fun s => xs.map (Prod.mk s)).idxOf (r, a) =
      rs.idxOf r * xs.length + xs.idxOf a := by
  induction rs with
  | nil => simp at hr
  | cons s rs ih =>
    by_cases h : s = r
    · subst s
      rw [List.flatMap_cons, List.idxOf_append_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)]
      simp [idxOf_map_pair]
    · have hn : (r, a) ∉ xs.map (Prod.mk s) := by simp [h]
      have htail := (List.mem_cons.mp hr).resolve_left (Ne.symm h)
      rw [List.flatMap_cons, List.idxOf_append_of_notMem hn, ih htail, List.idxOf_cons_ne rs h]
      simp only [List.length_map, Nat.succ_mul]
      omega

/-- Compute the original dense index by skipping whole rows and scanning one row. -/
theorem index_eq (a : Atom Γ Λ σ n w) :
    index A a = a.1.val * (layout A w).length + (layout A w).idxOf a.2 := by
  change (atoms A n w).idxOf (a.1, a.2) = _
  have rows : atoms A n w =
      (List.finRange (n + 1)).flatMap fun i => (layout A w).map (Prod.mk i) := by
    simp [atoms, layout, rowVars, List.map_flatMap, List.map_map, Function.comp_def]
  rw [rows, idxOf_rows _ _ _ (mem_layout A a.2) _ (List.mem_finRange _), List.idxOf_finRange]

omit [DecidableEq K] [∀ k, DecidableEq (Γ k)] [DecidableEq Λ] [DecidableEq σ] in
/-- A row has a linear-size layout even when an alphabet enumeration has duplicates. -/
theorem layout_length_le : (layout A w).length ≤ rowSlots A w * A.cap := by
  have h : (atoms A 0 w).length = (layout A w).length := by
    simp [atoms, List.finRange_succ, layout, rowVars, List.length_flatMap]
  simpa [h, atomBound] using atoms_length_le A 0 w

/-- Output and charged operations of the unary list emitter. -/
structure Emission where
  bits : CnfSat.Bits
  work : ℕ

private def charge (k : ℕ) (out : Emission) : Emission :=
  ⟨out.bits, out.work + k⟩

private def write (b : Bool) (out : Emission) : Emission :=
  ⟨b :: out.bits, out.work + 1⟩

private def copyOnes : List B → Emission → Emission
  | [], out => charge 1 out
  | _ :: bs, out => charge 1 (write true (copyOnes bs out))

/-- Copying the tally prepends one unary bit per entry. -/
private theorem copyOnes_bits (bs : List B) (out : Emission) :
    (copyOnes bs out).bits = List.replicate bs.length true ++ out.bits := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [copyOnes, charge, write, ih, List.replicate_succ]

/-- Each tally entry takes one visit and one write. -/
private theorem copyOnes_work (bs : List B) (out : Emission) :
    (copyOnes bs out).work = out.work + 2 * bs.length + 1 := by
  induction bs with
  | nil => simp [copyOnes, charge]
  | cons b bs ih => simp [copyOnes, charge, write, ih]; omega

/-- Each miss adds a unary bit. A visit charges up to `w + 1` for address equality. -/
private def seek (a : Coordinate Γ Λ σ w) :
    List (Coordinate Γ Λ σ w) → Emission → Emission
  | [], out => charge 1 out
  | b :: bs, out =>
    charge (w + 2) (if b = a then out else write true (seek a bs out))

/-- The local lookup spells the index of the first matching coordinate. -/
private theorem seek_bits (a : Coordinate Γ Λ σ w) (bs : List (Coordinate Γ Λ σ w))
    (out : Emission) :
    (seek a bs out).bits = List.replicate (bs.idxOf a) true ++ out.bits := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b = a <;>
      simp [seek, charge, write, h, ih, List.replicate_succ]

/-- A lookup visits at most the length of the row layout. -/
private theorem seek_work_le (a : Coordinate Γ Λ σ w) (bs : List (Coordinate Γ Λ σ w))
    (out : Emission) : (seek a bs out).work ≤ out.work + bs.length * (w + 3) + 1 := by
  induction bs with
  | nil => simp [seek, charge]
  | cons b bs ih =>
    by_cases h : b = a <;> simp [seek, charge, write, h, Nat.succ_mul] <;> omega

private def rowOffset (stride : List B) : ℕ → Emission
  | 0 => charge 1 ⟨[], 0⟩
  | r + 1 => charge 1 (copyOnes stride (rowOffset stride r))

/-- Repeating the stride yields the unary row offset. -/
private theorem rowOffset_length (stride : List B) (r : ℕ) :
    (rowOffset stride r).bits.length = r * stride.length := by
  induction r with
  | zero => simp [rowOffset, charge]
  | succ r ih => simp [rowOffset, charge, copyOnes_bits, ih, Nat.succ_mul, Nat.add_comm]

/-- Preparing the offset copies one complete stride per preceding row. -/
private theorem rowOffset_work (stride : List B) (r : ℕ) :
    (rowOffset stride r).work = r * (2 * stride.length + 2) + 1 := by
  induction r with
  | zero => simp [rowOffset, charge]
  | succ r ih => simp [rowOffset, charge, copyOnes_work, ih, Nat.succ_mul]; omega

private def emitLiteral (bs : List (Coordinate Γ Λ σ w)) (src dst : CnfSat.Bits)
    (l : Address Γ Λ σ w × Bool) (out : Emission) : Emission :=
  let offset := if l.1.1 then dst else src
  let suffix := seek l.1.2 bs (write false out)
  charge 1 (write true (write l.2 (copyOnes offset suffix)))

/-- The literal spelling uses the row offset plus the local index. -/
private theorem emitLiteral_bits (bs : List (Coordinate Γ Λ σ w)) (src dst : CnfSat.Bits)
    (l : Address Γ Λ σ w × Bool) (out : Emission) :
    (emitLiteral bs src dst l out).bits =
      CnfSat.encodeLiteral
        ⟨(if l.1.1 then dst else src).length + bs.idxOf l.1.2, l.2⟩ ++ out.bits := by
  simp [emitLiteral, charge, write, copyOnes_bits, seek_bits, CnfSat.encodeLiteral,
    CnfSat.encodeIndex, List.append_assoc]
  rw [List.replicate_add, List.append_assoc]

private def emitClause (bs : List (Coordinate Γ Λ σ w)) (src dst : CnfSat.Bits) :
    List (Address Γ Λ σ w × Bool) → Emission → Emission
  | [], out => charge 1 (write false out)
  | l :: ls, out => emitLiteral bs src dst l (emitClause bs src dst ls out)

/-- Emit the template by copying the row offset and scanning the shared row layout. -/
def emitTemplate (bs : List (Coordinate Γ Λ σ w)) (src dst : CnfSat.Bits) :
    Clauses (Address Γ Λ σ w) → Emission → Emission
  | [], out => charge 1 out
  | c :: cs, out => charge 1 (emitClause bs src dst c (emitTemplate bs src dst cs out))

/-- A clause charges one index computation and bit run for each literal. -/
private theorem emitClause_work_le (bs : List (Coordinate Γ Λ σ w)) (src dst : CnfSat.Bits)
    (c : List (Address Γ Λ σ w × Bool)) (out : Emission)
    {N R : ℕ} (hs : src.length ≤ N) (hd : dst.length ≤ N) (hb : bs.length ≤ R) :
    (emitClause bs src dst c out).work ≤
      out.work + c.length * (2 * N + R * (w + 3) + 6) + 2 := by
  induction c with
  | nil => simp [emitClause, charge, write]
  | cons l ls ih =>
    have hoff : (if l.1.1 then dst else src).length ≤ N := by split <;> assumption
    have hseek := (seek_work_le l.1.2 bs (write false (emitClause bs src dst ls out))).trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _) 1)
    simp only [emitClause, emitLiteral, charge, write, copyOnes_work, List.length_cons,
      Nat.succ_mul] at *
    omega

/-- Operation count for explicit ordered templates in the unary list model. -/
theorem emitTemplate_work_le (bs : List (Coordinate Γ Λ σ w)) (src dst : CnfSat.Bits)
    (cs : Clauses (Address Γ Λ σ w)) (out : Emission)
    {N R D : ℕ} (hs : src.length ≤ N) (hd : dst.length ≤ N) (hb : bs.length ≤ R)
    (hwidth : ∀ c ∈ cs, c.length ≤ D) :
    (emitTemplate bs src dst cs out).work ≤
      out.work + cs.length * (D * (2 * N + R * (w + 3) + 6) + 3) + 1 := by
  induction cs with
  | nil => simp [emitTemplate, charge]
  | cons c cs ih =>
    have htail := ih fun d hd => hwidth d (List.mem_cons_of_mem _ hd)
    have hc := emitClause_work_le bs src dst c (emitTemplate bs src dst cs out) hs hd hb
    have hw := Nat.mul_le_mul_right (2 * N + R * (w + 3) + 6) (hwidth c (by simp))
    simp only [emitTemplate, charge, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Emit every literal in order, followed by the clause delimiter. -/
private theorem emitClause_bits (bs : List (Coordinate Γ Λ σ w)) (src dst : CnfSat.Bits)
    (c : List (Address Γ Λ σ w × Bool)) (out : Emission) :
    let idx := fun a : Address Γ Λ σ w =>
      (if a.1 then dst else src).length + bs.idxOf a.2
    (emitClause bs src dst c out).bits =
      (c.flatMap fun l => CnfSat.encodeLiteral ⟨idx l.1, l.2⟩) ++ false :: out.bits := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp [emitClause, emitLiteral_bits, ih, List.append_assoc]

/-- The emitter agrees bit-for-bit with unary encoding under the row-local numbering. -/
theorem emitTemplate_bits (bs : List (Coordinate Γ Λ σ w)) (src dst : CnfSat.Bits)
    (cs : Clauses (Address Γ Λ σ w)) (out : Emission) :
    let idx := fun a : Address Γ Λ σ w =>
      (if a.1 then dst else src).length + bs.idxOf a.2
    (emitTemplate bs src dst cs out).bits = CnfSat.encodeFormula (number idx cs) ++ out.bits := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [emitTemplate, charge, emitClause_bits, ih, number, List.map_cons,
      CnfSat.encodeFormula, List.flatMap_map, List.append_assoc, List.cons_append]

/-- Compile a supplied finite template at adjacent rows, computing both unary offsets. -/
def emitAdjacent (cs : Clauses (Address Γ Λ σ w)) {n : ℕ} (i : Fin n) : Emission :=
  let bs := layout A w
  let src := rowOffset bs i.val
  let dst := copyOnes bs src
  emitTemplate bs src.bits dst.bits cs (charge dst.work ⟨[], 0⟩)

/-- Renaming followed by numbering is numbering by their composition. -/
private theorem number_rename (idx : U → ℕ) (f : V → U) (cs : Clauses V) :
    number idx (rename f cs) = number (fun a => idx (f a)) cs := by
  simp [number, rename, List.map_map, Function.comp_def]

/-- The emitted bits are the exact guarded block of the original consecutive rows. -/
theorem emitAdjacent_bits (program : Λ → TM2.Stmt Γ Λ σ) {n : ℕ} (i : Fin n) :
    (emitAdjacent A (tableTemplate A program w) i).bits =
      CnfSat.encodeFormula (number (index A (w := w))
        (stepClauses A program (rowVars i.castSucc) (rowVars i.succ))) := by
  rw [tableTemplate_eq, ← place_template A program i.castSucc i.succ, number_rename]
  unfold emitAdjacent
  rw [emitTemplate_bits]
  simp only [charge, List.append_nil]
  congr 2
  funext a
  rw [index_eq]
  rcases a with ⟨(_ | _), a⟩ <;>
    simp [place, copyOnes_bits, rowOffset_length, Nat.succ_mul, Nat.add_comm]

/-- Once the template and layout are prepared, the work bound is polynomial in n and w. -/
theorem emitAdjacent_work_le (program : Λ → TM2.Stmt Γ Λ σ) {n : ℕ} (i : Fin n) :
    let R := rowSlots A w * A.cap
    let N := (n + 1) * R
    let D := programDepth A program + 4
    let C := stepPatterns A program * leafCount A w
    (emitAdjacent A (tableTemplate A program w) i).work ≤
      2 * N + 2 * (n + 1) + C * (D * (2 * N + R * (w + 3) + 6) + 3) + 1 := by
  rw [tableTemplate_eq]
  let bs := layout A w
  let R := rowSlots A w * A.cap
  let N := (n + 1) * R
  have hb : bs.length ≤ R := layout_length_le A
  have hi : i.val + 1 ≤ n + 1 := by have := i.isLt; omega
  have hn : (i.val + 1) * bs.length ≤ N := Nat.mul_le_mul hi hb
  have hs : (rowOffset bs i.val).bits.length ≤ N := by
    rw [rowOffset_length]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hn
  have hd : (copyOnes bs (rowOffset bs i.val)).bits.length ≤ N := by
    simpa [copyOnes_bits, rowOffset_length, Nat.succ_mul, Nat.add_comm] using hn
  have hinit : (copyOnes bs (rowOffset bs i.val)).work ≤ 2 * N + 2 * (n + 1) := by
    rw [copyOnes_work, rowOffset_work]
    rw [Nat.succ_mul] at hn
    simp only [Nat.mul_add, Nat.mul_comm i.val 2, ← Nat.mul_assoc]
    have hmul : 2 * (i.val * bs.length + bs.length) ≤ 2 * N :=
      Nat.mul_le_mul_left 2 hn
    rw [Nat.mul_add, ← Nat.mul_assoc] at hmul
    omega
  have size := stepClauses_size (w := w) A program (relativeVars false) (relativeVars true)
  apply (emitTemplate_work_le bs _ _ (template A program w) _ hs hd hb size.width_le).trans
  have hc := Nat.mul_le_mul_right
    ((programDepth A program + 4) * (2 * N + R * (w + 3) + 6) + 3) size.count_le
  simpa only [charge, Nat.zero_add, template, bs, N, R] using
    Nat.add_le_add_right (Nat.add_le_add hinit hc) 1

#print axioms rename_stmtClauses
#print axioms place_template
#print axioms tableTemplate_eq
#print axioms index_eq
#print axioms emitTemplate_bits
#print axioms emitTemplate_work_le
#print axioms emitAdjacent_bits
#print axioms emitAdjacent_work_le

end OMA.S_opg_p_vs_np.GuardedEmission
