import TableauRows

/-!
# A polynomial TM2 writer for the one-hot tableau prefix

AI agents by Baris Ari

The machine reads two unary dimensions and counts their product by moving the width tally
out and back once per row. It consumes one tally mark per cell. For each literal it copies
and restores the current unary variable base, writes its one-bit offset if needed, and
adds the delimiters. The base increases by two per cell. A final reversal gives the encoder's
forward bit order, with all work stacks and the register cleared.
-/

namespace OMA.S_opg_p_vs_np.TM2Tableau.RowWriter

open CnfSat Computability Function StateTransition Turing

/-- Unary dimensions separated by a single zero. The width ends at end of input. -/
def encodeDimensions (x : ℕ × ℕ) : Bits :=
  List.replicate x.1 true ++ false :: List.replicate x.2 true

private inductive Key
  | raw | rows | temp | cells | index | rev
  deriving DecidableEq

private instance : Fintype Key where
  elems := {.raw, .rows, .temp, .cells, .index, .rev}
  complete k := by cases k <;> simp

private inductive Label
  | readRows | nextRow | copyWidth | restoreWidth | clearWidth | emit
  | write (stage : Fin 6) | copyIndex (stage : Fin 6) | restoreIndex (stage : Fin 6)
  | clearIndex | drain
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.readRows, .nextRow, .copyWidth, .restoreWidth, .clearWidth, .emit,
      .clearIndex, .drain} ∪
    Finset.univ.image Label.write ∪ Finset.univ.image Label.copyIndex ∪
    Finset.univ.image Label.restoreIndex
  complete l := by cases l <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Key => Bool) Label (Option Bool)

private def read (k : Key) (onEmpty : Stmt) (onBit : Bool → Stmt) : Stmt :=
  .pop k (fun _ b => b)
    (.branch Option.isSome (.branch (fun s => s.getD false) (onBit true) (onBit false)) onEmpty)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

private def put (k : Key) (b : Bool) (next : Stmt) : Stmt := .push k (fun _ => b) next

private def putIf (enable : Bool) (k : Key) (b : Bool) (next : Stmt) : Stmt :=
  if enable then put k b next else next

private def nextStage (stage : Fin 6) : Label :=
  if h : stage.val + 1 < 6 then .write ⟨stage.val + 1, h⟩ else .emit

private def advance (stage : Fin 6) : ℕ := if stage.val + 1 < 6 then 0 else 2

private def program : Label → Stmt
  | .readRows => read .raw (jump .nextRow) fun b =>
    if b then put .rows true (jump .readRows) else jump .nextRow
  | .nextRow => read .rows (jump .clearWidth) fun _ => jump .copyWidth
  | .copyWidth => read .raw (jump .restoreWidth) fun _ =>
    put .temp true (put .cells true (jump .copyWidth))
  | .restoreWidth => read .temp (jump .nextRow) fun _ => put .raw true (jump .restoreWidth)
  | .clearWidth => read .raw (jump .emit) fun _ => jump .clearWidth
  | .emit => read .cells (jump .clearIndex) fun _ => jump (.write 0)
  | .write p => put .rev true (put .rev (polarity p) (jump (.copyIndex p)))
  | .copyIndex p => read .index
      (putIf (high p) .rev true (put .rev false (putIf (closes p) .rev false
        (jump (.restoreIndex p))))) fun _ =>
    put .temp true (put .rev true (jump (.copyIndex p)))
  | .restoreIndex p => read .temp
      (if p.val + 1 < 6 then jump (nextStage p)
        else put .index true (put .index true (jump (nextStage p)))) fun _ =>
    put .index true (jump (.restoreIndex p))
  | .clearIndex => read .index (jump .drain) fun _ => jump .clearIndex
  | .drain => read .rev (.load (fun _ => none) .halt) fun b => put .raw b (jump .drain)

private abbrev machine : FinTM2 where
  K := Key
  k₀ := .raw
  k₁ := .raw
  Γ _ := Bool
  Λ := Label
  main := .readRows
  σ := Option Bool
  initialState := none
  m := program

private def contents (r s t c i o : Bits) : Key → Bits
  | .raw => r
  | .rows => s
  | .temp => t
  | .cells => c
  | .index => i
  | .rev => o

private def cfg (l : Label) (r s t c i o : Bits) : machine.Cfg :=
  ⟨some l, none, contents r s t c i o⟩

@[simp] private theorem set_raw (r s t c i o x : Bits) :
    update (contents r s t c i o) .raw x = contents x s t c i o := by
  funext k; cases k <;> rfl

@[simp] private theorem set_rows (r s t c i o x : Bits) :
    update (contents r s t c i o) .rows x = contents r x t c i o := by
  funext k; cases k <;> rfl

@[simp] private theorem set_temp (r s t c i o x : Bits) :
    update (contents r s t c i o) .temp x = contents r s x c i o := by
  funext k; cases k <;> rfl

@[simp] private theorem set_cells (r s t c i o x : Bits) :
    update (contents r s t c i o) .cells x = contents r s t x i o := by
  funext k; cases k <;> rfl

@[simp] private theorem set_index (r s t c i o x : Bits) :
    update (contents r s t c i o) .index x = contents r s t c x o := by
  funext k; cases k <;> rfl

@[simp] private theorem set_rev (r s t c i o x : Bits) :
    update (contents r s t c i o) .rev x = contents r s t c i x := by
  funext k; cases k <;> rfl

private theorem init_eq (x : Bits) : initList machine x = cfg .readRows x [] [] [] [] [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (x : Bits) :
    haltList machine x = ⟨none, none, contents x [] [] [] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

private abbrev Run (a b : machine.Cfg) (n : ℕ) := EvalsToInTime machine.step a (some b) n

private def prepend {a b c : machine.Cfg} {n : ℕ} (h : machine.step a = some b)
    (run : Run b c n) : Run a c (n + 1) :=
  ⟨⟨run.steps + 1, by rw [iterate_succ_apply]; exact (congrArg _ h).trans run.evals_in_steps⟩,
    Nat.succ_le_succ run.steps_le_m⟩

private def relax {a b : machine.Cfg} {m n : ℕ} (run : Run a b m) (h : m ≤ n) : Run a b n :=
  ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

private def followedBy {a b c : machine.Cfg} {m n : ℕ} (first : Run a b m)
    (next : Run b c n) : Run a c (m + n) :=
  relax (EvalsToInTime.trans _ _ _ _ _ _ first next) (by omega)

private abbrev ones (n : ℕ) : Bits := List.replicate n true

private theorem ones_succ (n : ℕ) : ones (n + 1) = true :: ones n :=
  List.replicate_succ

attribute [local simp] cfg program read jump put putIf

/-- Keep the row tally and leave the width on the input stack. -/
private def readRows (r s : ℕ) (w : Bits) :
    Run (cfg .readRows (ones r ++ false :: w) (ones s) [] [] [] [])
      (cfg .nextRow w (ones (s + r)) [] [] [] []) (r + 1) := by
  induction r generalizing s with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero]
    exact prepend (by simp [FinTM2.step, machine]; rfl) (EvalsToInTime.refl _ _)
  | succ r ih =>
    have h : machine.step (cfg .readRows (ones (r + 1) ++ false :: w) (ones s) [] [] [] []) =
        some (cfg .readRows (ones r ++ false :: w) (ones (s + 1)) [] [] [] []) := by
      simp [FinTM2.step, machine, ones_succ]; rfl
    rw [show s + (r + 1) = s + 1 + r by omega]
    exact prepend h (ih (s + 1))

/-- Add one cell tally per width mark while moving the width to the temporary stack. -/
private def copyWidth (w r t c : ℕ) :
    Run (cfg .copyWidth (ones w) (ones r) (ones t) (ones c) [] [])
      (cfg .restoreWidth [] (ones r) (ones (t + w)) (ones (c + w)) [] []) (w + 1) := by
  induction w generalizing t c with
  | zero =>
    simp only [List.replicate_zero, Nat.add_zero]
    exact prepend (by simp [FinTM2.step, machine]; rfl) (EvalsToInTime.refl _ _)
  | succ w ih =>
    have h : machine.step (cfg .copyWidth (ones (w + 1)) (ones r) (ones t) (ones c) [] []) =
        some (cfg .copyWidth (ones w) (ones r) (ones (t + 1)) (ones (c + 1)) [] []) := by
      simp [FinTM2.step, machine, ones_succ]; rfl
    rw [show t + (w + 1) = t + 1 + w by omega, show c + (w + 1) = c + 1 + w by omega]
    exact prepend h (ih (t + 1) (c + 1))

/-- Return the width tally to the input stack for the next row. -/
private def restoreWidth (t w r c : ℕ) :
    Run (cfg .restoreWidth (ones w) (ones r) (ones t) (ones c) [] [])
      (cfg .nextRow (ones (w + t)) (ones r) [] (ones c) [] []) (t + 1) := by
  induction t generalizing w with
  | zero =>
    simp only [List.replicate_zero, Nat.add_zero]
    exact prepend (by simp [FinTM2.step, machine]; rfl) (EvalsToInTime.refl _ _)
  | succ t ih =>
    have h : machine.step (cfg .restoreWidth (ones w) (ones r) (ones (t + 1)) (ones c) [] []) =
        some (cfg .restoreWidth (ones (w + 1)) (ones r) (ones t) (ones c) [] []) := by
      simp [FinTM2.step, machine, ones_succ]; rfl
    rw [show w + (t + 1) = w + 1 + t by omega]
    exact prepend h (ih (w + 1))

/-- The nested loops create a unary tally for the area of the tableau. -/
private def countCells (r w c : ℕ) :
    Run (cfg .nextRow (ones w) (ones r) [] (ones c) [] [])
      (cfg .clearWidth (ones w) [] [] (ones (c + r * w)) [] []) (r * (2 * w + 3) + 1) := by
  induction r generalizing c with
  | zero =>
    simp only [List.replicate_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
    exact prepend (by simp [FinTM2.step, machine]; rfl) (EvalsToInTime.refl _ _)
  | succ r ih =>
    have h : machine.step (cfg .nextRow (ones w) (ones (r + 1)) [] (ones c) [] []) =
        some (cfg .copyWidth (ones w) (ones r) [] (ones c) [] []) := by
      simp [FinTM2.step, machine, ones_succ]; rfl
    have hc := copyWidth w r 0 c
    have hr := restoreWidth w 0 r (c + w)
    simp only [List.replicate_zero, Nat.zero_add] at hc hr
    rw [show c + (r + 1) * w = c + w + r * w by rw [Nat.succ_mul]; omega]
    refine relax (prepend h (followedBy hc (followedBy hr (ih (c + w))))) ?_
    rw [Nat.succ_mul r (2 * w + 3)]
    omega

/-- Release the width stack once the area has been counted. -/
private def clearWidth (w c : ℕ) :
    Run (cfg .clearWidth (ones w) [] [] (ones c) [] [])
      (cfg .emit [] [] [] (ones c) [] []) (w + 1) := by
  induction w with
  | zero =>
    exact prepend (by simp [FinTM2.step, machine, List.replicate_zero]; rfl)
      (EvalsToInTime.refl _ _)
  | succ w ih =>
    exact prepend (by simp [FinTM2.step, machine, ones_succ]; rfl) ih

/-- Bits pushed at the end of a unary copy, in stack order. -/
private def trailer (p : Fin 6) : Bits :=
  (if closes p then [false] else []) ++ false :: (if high p then [true] else [])

/-- Copy the base to the reversed output and retain a tally for restoring it. -/
private def copyIndex (p : Fin 6) (n t c : ℕ) (o : Bits) :
    Run (cfg (.copyIndex p) [] [] (ones t) (ones c) (ones n) o)
      (cfg (.restoreIndex p) [] [] (ones (t + n)) (ones c) [] (trailer p ++ ones n ++ o))
      (n + 1) := by
  induction n generalizing t o with
  | zero =>
    simp only [List.replicate_zero, Nat.add_zero, List.append_nil]
    exact prepend (by
      cases hh : high p <;> cases hc : closes p <;>
        simp [FinTM2.step, machine, trailer, hh, hc] <;> rfl) (EvalsToInTime.refl _ _)
  | succ n ih =>
    have h : machine.step (cfg (.copyIndex p) [] [] (ones t) (ones c) (ones (n + 1)) o) =
        some (cfg (.copyIndex p) [] [] (ones (t + 1)) (ones c) (ones n) (true :: o)) := by
      simp [FinTM2.step, machine, ones_succ]; rfl
    have hbits : trailer p ++ ones n ++ true :: o = trailer p ++ ones (n + 1) ++ o := by
      have hs : ones (n + 1) = ones n ++ [true] := List.replicate_succ'
      simp only [hs, List.append_assoc, List.cons_append, List.nil_append]
    have hrun := prepend h (ih (t + 1) (true :: o))
    rw [hbits, show t + 1 + n = t + (n + 1) by omega] at hrun
    exact hrun

/-- Restore the base and advance it after the last literal of a cell. -/
private def restoreIndex (p : Fin 6) (t n c : ℕ) (o : Bits) :
    Run (cfg (.restoreIndex p) [] [] (ones t) (ones c) (ones n) o)
      (cfg (nextStage p) [] [] [] (ones c) (ones (n + t + advance p)) o) (t + 1) := by
  induction t generalizing n with
  | zero =>
    simp only [List.replicate_zero, Nat.add_zero]
    exact prepend (by
      by_cases hp : p.val + 1 < 6
      · simp [FinTM2.step, machine, advance, hp]; rfl
      · simp [FinTM2.step, machine, advance, hp, ones_succ]; rfl)
      (EvalsToInTime.refl _ _)
  | succ t ih =>
    have h : machine.step (cfg (.restoreIndex p) [] [] (ones (t + 1)) (ones c) (ones n) o) =
        some (cfg (.restoreIndex p) [] [] (ones t) (ones c) (ones (n + 1)) o) := by
      simp [FinTM2.step, machine, ones_succ]; rfl
    rw [show n + (t + 1) = n + 1 + t by omega]
    exact prepend h (ih (n + 1))

/-- The reversed trailer, base and header are exactly one encoder token. -/
private theorem token_reverse (p : Fin 6) (n : ℕ) :
    (token n p).reverse = trailer p ++ ones n ++ [polarity p, true] := by
  cases hh : high p <;> cases hc : closes p <;>
    simp [token, encodeLiteral, encodeIndex, trailer, hh, hc, List.reverse_cons,
      List.replicate_add, List.append_assoc]

/-- One literal is written in two passes over the unary base. -/
private def writeStage (p : Fin 6) (n c : ℕ) (o : Bits) :
    Run (cfg (.write p) [] [] [] (ones c) (ones n) o)
      (cfg (nextStage p) [] [] [] (ones c) (ones (n + advance p)) ((token n p).reverse ++ o))
      (2 * n + 3) := by
  have h : machine.step (cfg (.write p) [] [] [] (ones c) (ones n) o) =
      some (cfg (.copyIndex p) [] [] [] (ones c) (ones n) (polarity p :: true :: o)) := by
    simp [FinTM2.step, machine]; rfl
  have hc := copyIndex p n 0 c (polarity p :: true :: o)
  have hr := restoreIndex p n 0 c (trailer p ++ ones n ++ polarity p :: true :: o)
  simp only [Nat.zero_add, List.replicate_zero] at hc hr
  rw [token_reverse]
  simp only [List.append_assoc] at hc hr
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  exact relax (prepend h (followedBy hc hr)) (by omega)

/-- Six literal runs write all three clauses of a cell in their original order. -/
private def writeBlock (n c : ℕ) (o : Bits) :
    Run (cfg (.write 0) [] [] [] (ones c) (ones n) o)
      (cfg .emit [] [] [] (ones c) (ones (n + 2)) ((block n).reverse ++ o)) (12 * n + 18) := by
  have run := followedBy (writeStage 0 n c o) <|
    followedBy (writeStage 1 n c _) <| followedBy (writeStage 2 n c _) <|
    followedBy (writeStage 3 n c _) <| followedBy (writeStage 4 n c _) (writeStage 5 n c _)
  have hb : (2 * n + 3) + ((2 * n + 3) + ((2 * n + 3) + ((2 * n + 3) +
      ((2 * n + 3) + (2 * n + 3))))) ≤ 12 * n + 18 := by omega
  rw [show nextStage 5 = .emit from rfl, show advance 5 = 2 from rfl] at run
  simpa [block, List.reverse_append, List.append_assoc] using relax run hb

/-- A run of cells takes at most twice its emitted bit length, plus the final branch. -/
private def emitCells (c n : ℕ) (o : Bits) :
    Run (cfg .emit [] [] [] (ones c) (ones n) o)
      (cfg .clearIndex [] [] [] [] (ones (n + 2 * c)) ((blocks n c).reverse ++ o))
      (2 * (blocks n c).length + 1) := by
  induction c generalizing n o with
  | zero =>
    simp only [blocks, List.replicate_zero, Nat.mul_zero, Nat.add_zero, List.reverse_nil,
      List.nil_append, List.length_nil, Nat.zero_add]
    exact prepend (by simp [FinTM2.step, machine]; rfl) (EvalsToInTime.refl _ _)
  | succ c ih =>
    have h : machine.step (cfg .emit [] [] [] (ones (c + 1)) (ones n) o) =
        some (cfg (.write 0) [] [] [] (ones c) (ones n) o) := by
      simp [FinTM2.step, machine, ones_succ]; rfl
    rw [blocks, List.reverse_append, List.append_assoc, List.length_append, block_length,
      show n + 2 * (c + 1) = n + 2 + 2 * c by omega]
    exact relax (prepend h (followedBy (writeBlock n c o) (ih (n + 2) _))) (by omega)

/-- Release the base counter before reversing the completed output. -/
private def clearIndex (n : ℕ) (o : Bits) :
    Run (cfg .clearIndex [] [] [] [] (ones n) o) (cfg .drain [] [] [] [] [] o) (n + 1) := by
  induction n with
  | zero =>
    exact prepend (by simp [FinTM2.step, machine, List.replicate_zero]; rfl)
      (EvalsToInTime.refl _ _)
  | succ n ih =>
    exact prepend (by simp [FinTM2.step, machine, ones_succ]; rfl) ih

/-- Reverse the output and halt with the standard empty work stacks. -/
private def drain (r o : Bits) :
    Run (cfg .drain r [] [] [] [] o) (haltList machine (o.reverse ++ r)) (o.length + 1) := by
  induction o generalizing r with
  | nil =>
    exact prepend (by simp [FinTM2.step, machine, halt_eq]; rfl) (EvalsToInTime.refl _ _)
  | cons b o ih =>
    have h : machine.step (cfg .drain r [] [] [] [] (b :: o)) =
        some (cfg .drain (b :: r) [] [] [] [] o) := by
      cases b <;> simp [FinTM2.step, machine] <;> rfl
    simpa [List.reverse_cons, List.append_assoc] using prepend h (ih (b :: r))

/-- Uniform quartic-time writer on every pair of unary dimensions, including zero width. -/
noncomputable def rowsMachine : TM2ComputableInPolyTime encodeDimensions id rowsBits where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 18 * Polynomial.X ^ 4 + 59 * Polynomial.X ^ 2 + 5 * Polynomial.X + 6
  outputsFun := by
    rintro ⟨r, w⟩
    let L := (encodeDimensions (r, w)).length
    change Run (initList machine (List.map id (encodeDimensions (r, w))))
      (haltList machine (List.map id (rowsBits (r, w))))
      ((18 * Polynomial.X ^ 4 + 59 * Polynomial.X ^ 2 + 5 * Polynomial.X + 6).eval L)
    rw [List.map_id, List.map_id, init_eq]
    have hrows := readRows r 0 (ones w)
    have hc := countCells r w 0
    have he := emitCells (r * w) 0 []
    have hd := drain [] (blocks 0 (r * w)).reverse
    simp only [Nat.zero_add, List.replicate_zero, List.reverse_reverse, List.append_nil,
      List.length_reverse] at hrows hc he hd
    refine relax (followedBy hrows (followedBy hc (followedBy (clearWidth w (r * w))
      (followedBy he (followedBy (clearIndex (2 * (r * w)) _) hd))))) ?_
    have hL : L = r + w + 1 := by simp [L, encodeDimensions]; omega
    have hr : r ≤ L := by omega
    have hw : w ≤ L := by omega
    have harea : r * w ≤ L ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hr hw
    have hareaSq : (r * w) ^ 2 ≤ L ^ 4 := by
      simpa [← pow_mul] using Nat.pow_le_pow_left harea 2
    simp only [blocks_length, Nat.mul_zero, Nat.zero_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    nlinarith only [hr, hw, harea, hareaSq]

/-- The actual machine output is the exact prefix of every tableau with those dimensions. -/
theorem machine_outputs_encodeTrace_prefix {n : ℕ} (w : ℕ) (ops : Fin n → StackOp Unit)
    (first last : List Unit) :
    let input := encodeDimensions (n + 1, w)
    Nonempty (TM2OutputsInTime rowsMachine.tm input (some (rowsBits (n + 1, w)))
      (rowsMachine.time.eval input.length)) ∧
    encodeTrace symbols w ops first last = rowsBits (n + 1, w) ++ traceSuffix w ops first last := by
  refine ⟨⟨?_⟩, encodeTrace_eq_rows_append w ops first last⟩
  have run := rowsMachine.outputsFun (n + 1, w)
  change TM2OutputsInTime machine (List.map id (encodeDimensions (n + 1, w)))
    (some (List.map id (rowsBits (n + 1, w)))) _ at run
  rwa [List.map_id, List.map_id] at run

#print axioms rowsMachine
#print axioms machine_outputs_encodeTrace_prefix

end OMA.S_opg_p_vs_np.TM2Tableau.RowWriter
