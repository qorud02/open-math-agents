import OMAStatements.S_opg_p_vs_np

/-!
# CNF satisfiability in the Left to Solve P versus NP model

AI agents by Baris Ari

A literal for variable $i$ is encoded as a one, its polarity, then $i$ ones and a zero.
A zero at the start of a token ends the clause. The TM2 verifier decodes the model's pair framing,
then scans and restores the witness stack to look up each variable. Each scan and restore
is charged to the unary bits in that literal. A final pass clears the work stacks.
-/

namespace OMA.S_opg_p_vs_np.CnfSat

open Computability Function StateTransition Turing

/-- Bitstrings used for instances and certificates. -/
abbrev Bits := List Bool

/-- A literal has a zero-based variable and the value that makes it true. -/
structure Literal where
  index : ℕ
  polarity : Bool

/-- A list of clauses, each a list of literals. -/
abbrev Formula := List (List Literal)

/-- A unary index is a run of ones terminated by a zero. -/
def encodeIndex (n : ℕ) : Bits := List.replicate n true ++ [false]

/-- A literal starts with one and then contains the polarity and index. -/
def encodeLiteral (l : Literal) : Bits := true :: l.polarity :: encodeIndex l.index

/-- A clause ends with a zero. End of input at a clause boundary ends the formula. -/
def encodeFormula : Formula → Bits
  | [] => []
  | c :: f => c.flatMap encodeLiteral ++ false :: encodeFormula f

/-- Look up a unary index, returning the assignment bit and the unconsumed formula. -/
def probe : Bits → Bits → Option (Bool × Bits)
  | [], _ => none
  | false :: f, w => w.head?.map (fun b => (b, f))
  | true :: _, [] => none
  | true :: f, _ :: w => probe f w

/-- Evaluate the remaining stream. A missing clause flag means we are between clauses. -/
def check : ℕ → Bits → Bits → Option Bool → Bool
  | 0, _, _, _ => false
  | _ + 1, [], _, q => q.isNone
  | n + 1, false :: f, w, q => q.getD false && check n f w none
  | _ + 1, [true], _, _ => false
  | n + 1, true :: sign :: f, w, q =>
    match probe f w with
    | none => false
    | some (b, rest) => check n rest w (some (q.getD false || b == sign))

/-- The total verifier relation, with a bit of fuel for each possible iteration. -/
def verify (a : Bits × Bits) : Bool :=
  check (a.1.length + 1) a.1 a.2 none

private inductive Key
  | raw | formula | temp
  deriving DecidableEq

private instance : Fintype Key where
  elems := {.raw, .formula, .temp}
  complete k := by cases k <;> simp

private inductive Label
  | read | reverse
  | clause (q : Option Bool)
  | index (ok sign : Bool)
  | restore (ok : Bool)
  | clearRaw (answer : Bool)
  | clearFormula (answer : Bool)
  | clearTemp (answer : Bool)
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.read, .reverse} ∪ Finset.univ.image Label.clause ∪
    Finset.univ.image (fun p : Bool × Bool => Label.index p.1 p.2) ∪
    Finset.univ.image Label.restore ∪ Finset.univ.image Label.clearRaw ∪
    Finset.univ.image Label.clearFormula ∪ Finset.univ.image Label.clearTemp
  complete l := by cases l <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Key => Bool) Label (Option Bool)

/-- Save and dispatch a popped bit without retaining it in the TM2 local state. -/
private def readBit (k : Key) (onEmpty : Stmt) (onBit : Bool → Stmt) : Stmt :=
  .pop k (fun _ b => b)
    (.branch Option.isSome (.branch (fun s => s.getD false) (onBit true) (onBit false)) onEmpty)

/-- Start a label with a cleared local state. -/
private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

/-- Put a known bit on a stack. -/
private def put (k : Key) (b : Bool) (next : Stmt) : Stmt := .push k (fun _ => b) next

/-- Test the assignment head without popping it. -/
private def peekBit (k : Key) (onEmpty : Stmt) (onBit : Bool → Stmt) : Stmt :=
  .peek k (fun _ b => b)
    (.branch Option.isSome (.branch (fun s => s.getD false) (onBit true) (onBit false)) onEmpty)

/-- A rejected input is still drained to produce a canonical halt configuration. -/
private def reject : Stmt := jump (.clearRaw false)

/-- The complete finite program for framing, evaluation and cleanup. -/
private def program : Label → Stmt
  | .read =>
    readBit .raw reject fun marker =>
      if marker then
        readBit .raw reject fun b => put .temp b (jump .read)
      else jump .reverse
  | .reverse =>
    readBit .temp (jump (.clause none)) fun b => put .formula b (jump .reverse)
  | .clause q =>
    readBit .formula (jump (.clearRaw q.isNone)) fun marker =>
      if marker then
        readBit .formula reject fun sign => jump (.index (q.getD false) sign)
      else if q.getD false then jump (.clause none) else reject
  | .index ok sign =>
    readBit .formula reject fun more =>
      if more then readBit .raw reject fun b => put .temp b (jump (.index ok sign))
      else peekBit .raw reject fun b => jump (.restore (ok || b == sign))
  | .restore ok =>
    readBit .temp (jump (.clause (some ok))) fun b => put .raw b (jump (.restore ok))
  | .clearRaw b =>
    readBit .raw (jump (.clearFormula b)) fun _ => jump (.clearRaw b)
  | .clearFormula b =>
    readBit .formula (jump (.clearTemp b)) fun _ => jump (.clearFormula b)
  | .clearTemp b =>
    readBit .temp (.load (fun _ => none) (put .raw b .halt)) fun _ => jump (.clearTemp b)

/-- The verifier is a three-stack machine, with the input stack reused for the output. -/
private abbrev machine : FinTM2 where
  K := Key
  k₀ := .raw
  k₁ := .raw
  Γ _ := Bool
  Λ := Label
  main := .read
  σ := Option Bool
  initialState := none
  m := program

private def contents (w f t : Bits) : Key → Bits
  | .raw => w
  | .formula => f
  | .temp => t

/-- Configurations at label boundaries all have an empty local state. -/
private def cfg (l : Label) (w f t : Bits) : machine.Cfg :=
  ⟨some l, none, contents w f t⟩

/-- Replacing the raw stack preserves the formula and temporary stacks. -/
@[simp] private theorem update_raw (w f t x : Bits) :
    update (contents w f t) .raw x = contents x f t := by
  funext k
  cases k <;> rfl

/-- Replacing the formula stack preserves the raw and temporary stacks. -/
@[simp] private theorem update_formula (w f t x : Bits) :
    update (contents w f t) .formula x = contents w x t := by
  funext k
  cases k <;> rfl

/-- Replacing the temporary stack preserves the raw and formula stacks. -/
@[simp] private theorem update_temp (w f t x : Bits) :
    update (contents w f t) .temp x = contents w f x := by
  funext k
  cases k <;> rfl

/-- The raw stack holds the first list. -/
@[simp] private theorem stacks_raw (w f t) : contents w f t .raw = w := rfl
/-- The formula stack holds the second list. -/
@[simp] private theorem stacks_formula (w f t) : contents w f t .formula = f := rfl
/-- The temporary stack holds the third list. -/
@[simp] private theorem stacks_temp (w f t) : contents w f t .temp = t := rfl

/-- The initial configuration starts reading with both work stacks empty. -/
private theorem init_eq (w : Bits) : initList machine w = cfg .read w [] [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

/-- The halt configuration contains exactly the one-bit result. -/
private theorem halt_eq (b : Bool) : haltList machine [b] = ⟨none, none, contents [b] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

/-- One checked machine statement followed by a bounded run. -/
private def prepend {a b c : machine.Cfg} {n : ℕ} (h : machine.step a = some b)
    (run : EvalsToInTime machine.step b (some c) n) :
    EvalsToInTime machine.step a (some c) (n + 1) :=
  ⟨⟨run.steps + 1, by rw [iterate_succ_apply]; exact (congrArg _ h).trans run.evals_in_steps⟩,
    Nat.succ_le_succ run.steps_le_m⟩

/-- Relax the bound of a checked run. -/
private def relax {a c : machine.Cfg} {m n : ℕ}
    (run : EvalsToInTime machine.step a (some c) m) (h : m ≤ n) :
    EvalsToInTime machine.step a (some c) n :=
  ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

attribute [local simp] program cfg readBit peekBit put jump reject

/-- The pair delimiter leaves the witness on the raw stack. -/
private theorem read_pair_end (w t : Bits) :
    machine.step (cfg .read (false :: w) [] t) = some (cfg .reverse w [] t) := by
  simp [FinTM2.step, machine]; rfl

/-- One reading step moves the next framed formula bit to the temporary stack. -/
private theorem read_pair_bit (b : Bool) (f w t : Bits) :
    machine.step (cfg .read (true :: b :: f ++ w) [] t) =
      some (cfg .read (f ++ w) [] (b :: t)) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- Recover the formula bits in reverse order, leaving the witness in place. -/
private def readPair (f w t : Bits) :
    EvalsToInTime machine.step (cfg .read (encodeBitsWithEnd f ++ w) [] t)
      (some (cfg .reverse w [] (f.reverse ++ t))) (f.length + 1) := by
  induction f generalizing t with
  | nil => exact prepend (read_pair_end w t) (EvalsToInTime.refl _ _)
  | cons b f ih =>
    simpa [encodeBitsWithEnd, List.reverse_cons, List.append_assoc] using
      prepend (read_pair_bit b (encodeBitsWithEnd f) w t) (ih (b :: t))

/-- An empty temporary stack ends formula reversal. -/
private theorem reverse_end (w f : Bits) :
    machine.step (cfg .reverse w f []) = some (cfg (.clause none) w f []) := by
  simp [FinTM2.step, machine]; rfl

/-- One reversal step transfers a bit to the formula stack. -/
private theorem reverse_bit (b : Bool) (w f t : Bits) :
    machine.step (cfg .reverse w f (b :: t)) = some (cfg .reverse w (b :: f) t) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- Put the formula in forward order on the formula stack. -/
private def reverseFormula (w f t : Bits) :
    EvalsToInTime machine.step (cfg .reverse w f t)
      (some (cfg (.clause none) w (t.reverse ++ f) [])) (t.length + 1) := by
  induction t generalizing f with
  | nil => exact prepend (reverse_end w f) (EvalsToInTime.refl _ _)
  | cons b t ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      prepend (reverse_bit b w f t) (ih (b :: f))

/-- Once the final stack is empty the machine writes its result and halts. -/
private theorem clear_temp_end (answer : Bool) :
    machine.step (cfg (.clearTemp answer) [] [] []) = some (haltList machine [answer]) := by
  rw [halt_eq]
  simp [FinTM2.step, machine]; rfl

/-- One clearing step removes a temporary bit. -/
private theorem clear_temp_bit (answer b : Bool) (t : Bits) :
    machine.step (cfg (.clearTemp answer) [] [] (b :: t)) =
      some (cfg (.clearTemp answer) [] [] t) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- Drain the temporary stack and emit the result. -/
private def clearTemp (answer : Bool) (t : Bits) :
    EvalsToInTime machine.step (cfg (.clearTemp answer) [] [] t)
      (some (haltList machine [answer])) (t.length + 1) := by
  induction t with
  | nil => exact prepend (clear_temp_end answer) (EvalsToInTime.refl _ _)
  | cons b t ih => exact prepend (clear_temp_bit answer b t) ih

/-- An empty formula stack starts clearing the temporary stack. -/
private theorem clear_formula_end (answer : Bool) (t : Bits) :
    machine.step (cfg (.clearFormula answer) [] [] t) =
      some (cfg (.clearTemp answer) [] [] t) := by
  simp [FinTM2.step, machine]; rfl

/-- One clearing step removes a formula bit. -/
private theorem clear_formula_bit (answer b : Bool) (f t : Bits) :
    machine.step (cfg (.clearFormula answer) [] (b :: f) t) =
      some (cfg (.clearFormula answer) [] f t) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- Drain the formula and temporary stacks before halting. -/
private def clearFormula (answer : Bool) (f t : Bits) :
    EvalsToInTime machine.step (cfg (.clearFormula answer) [] f t)
      (some (haltList machine [answer])) (f.length + t.length + 2) := by
  induction f with
  | nil => simpa using prepend (clear_formula_end answer t) (clearTemp answer t)
  | cons b f ih =>
    simpa [Nat.add_right_comm] using prepend (clear_formula_bit answer b f t) ih

/-- An empty raw stack starts clearing the formula stack. -/
private theorem clear_raw_end (answer : Bool) (f t : Bits) :
    machine.step (cfg (.clearRaw answer) [] f t) =
      some (cfg (.clearFormula answer) [] f t) := by
  simp [FinTM2.step, machine]; rfl

/-- One clearing step removes a raw bit. -/
private theorem clear_raw_bit (answer b : Bool) (w f t : Bits) :
    machine.step (cfg (.clearRaw answer) (b :: w) f t) =
      some (cfg (.clearRaw answer) w f t) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- Drain all three work stacks before writing and halting. -/
private def clearRaw (answer : Bool) (w f t : Bits) :
    EvalsToInTime machine.step (cfg (.clearRaw answer) w f t)
      (some (haltList machine [answer])) (w.length + f.length + t.length + 3) := by
  induction w with
  | nil => simpa [Nat.add_assoc] using prepend (clear_raw_end answer f t) (clearFormula answer f t)
  | cons b w ih =>
    simpa [Nat.add_right_comm] using prepend (clear_raw_bit answer b w f t) ih


/-- A successful lookup consumes at least its terminating zero. -/
private theorem probe_length {f w : Bits} {b : Bool} {rest : Bits}
    (h : probe f w = some (b, rest)) : rest.length < f.length := by
  induction f generalizing w with
  | nil => simp [probe] at h
  | cons a f ih =>
    cases w with
    | nil => cases a <;> simp [probe] at h
    | cons c w =>
      cases a
      · simp [probe] at h
        simp [h.2]
      · exact Nat.lt_succ_of_lt (ih (w := w) h)

/-- Combine consecutive bounded computations. -/
private def followedBy {a b c : machine.Cfg} {m n : ℕ}
    (first : EvalsToInTime machine.step a (some b) m)
    (next : EvalsToInTime machine.step b (some c) n) :
    EvalsToInTime machine.step a (some c) (m + n) :=
  relax (EvalsToInTime.trans _ _ _ _ _ _ first next) (by omega)

/-- The restored witness is ready for the next clause token. -/
private theorem restore_end (ok : Bool) (w f : Bits) :
    machine.step (cfg (.restore ok) w f []) = some (cfg (.clause (some ok)) w f []) := by
  simp [FinTM2.step, machine]; rfl

/-- One restoration step puts a saved bit back on the witness stack. -/
private theorem restore_bit (ok b : Bool) (w f t : Bits) :
    machine.step (cfg (.restore ok) w f (b :: t)) =
      some (cfg (.restore ok) (b :: w) f t) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- Restore the witness after a successful lookup. -/
private def restore (ok : Bool) (w f t : Bits) :
    EvalsToInTime machine.step (cfg (.restore ok) w f t)
      (some (cfg (.clause (some ok)) (t.reverse ++ w) f [])) (t.length + 1) := by
  induction t generalizing w with
  | nil => exact prepend (restore_end ok w f) (EvalsToInTime.refl _ _)
  | cons b t ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      prepend (restore_bit ok b w f t) (ih (b :: w))

/-- The index terminator tests the current witness bit and starts restoration. -/
private theorem index_end (ok sign b : Bool) (w f t : Bits) :
    machine.step (cfg (.index ok sign) (b :: w) (false :: f) t) =
      some (cfg (.restore (ok || b == sign)) (b :: w) f t) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- Each unary one advances the witness cursor by one bit. -/
private theorem index_more (ok sign b : Bool) (w f t : Bits) :
    machine.step (cfg (.index ok sign) (b :: w) (true :: f) t) =
      some (cfg (.index ok sign) w f (b :: t)) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- End of input during an index starts rejection. -/
private theorem index_missing (ok sign : Bool) (w t : Bits) :
    machine.step (cfg (.index ok sign) w [] t) = some (cfg (.clearRaw false) w [] t) := by
  simp [FinTM2.step, machine]; rfl

/-- An exhausted witness during an index starts rejection. -/
private theorem index_short (ok sign b : Bool) (f t : Bits) :
    machine.step (cfg (.index ok sign) [] (b :: f) t) =
      some (cfg (.clearRaw false) [] f t) := by
  cases b <;> simp [FinTM2.step, machine] <;> rfl

/-- A successful lookup and its restoration cost at most two steps per consumed formula bit. -/
private def scanOk {ok sign b : Bool} {rest : Bits} (f w t : Bits)
    (h : probe f w = some (b, rest)) :
    EvalsToInTime machine.step (cfg (.index ok sign) w f t)
      (some (cfg (.clause (some (ok || b == sign))) (t.reverse ++ w) rest []))
      (2 * (f.length - rest.length) + t.length) := by
  induction f generalizing w t with
  | nil => simp [probe] at h
  | cons a f ih =>
    cases w with
    | nil => cases a <;> simp [probe] at h
    | cons c w =>
      cases a
      · simp [probe] at h
        obtain ⟨rfl, rfl⟩ := h
        exact relax (prepend (index_end ok sign c w f t) (restore _ _ _ _)) (by simp; omega)
      · have h' : probe f w = some (b, rest) := h
        have run := prepend (index_more ok sign c w f t) (ih w (c :: t) h')
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at run
        exact relax run (by have := probe_length h'; simp only [List.length_cons]; omega)

/-- A truncated index or a short witness takes the same bounded path to rejection. -/
private def scanNone (ok sign : Bool) (f w t : Bits) (h : probe f w = none) :
    EvalsToInTime machine.step (cfg (.index ok sign) w f t)
      (some (haltList machine [false])) (2 * f.length + w.length + t.length + 4) := by
  induction f generalizing w t with
  | nil =>
    exact relax (prepend (index_missing ok sign w t) (clearRaw false w [] t)) (by simp)
  | cons a f ih =>
    cases w with
    | nil =>
      exact relax (prepend (index_short ok sign a f t) (clearRaw false [] f t)) (by simp; omega)
    | cons b w =>
      cases a
      · simp [probe] at h
      · exact relax (prepend (index_more ok sign b w f t) (ih w (b :: t) h))
          (by simp only [List.length_cons]; omega)

/-- End of input accepts exactly at a clause boundary. -/
private theorem clause_end (q : Option Bool) (w : Bits) :
    machine.step (cfg (.clause q) w [] []) = some (cfg (.clearRaw q.isNone) w [] []) := by
  simp [FinTM2.step, machine]; rfl

/-- A clause separator requires a satisfied clause. -/
private theorem clause_sep (q : Option Bool) (w f : Bits) :
    machine.step (cfg (.clause q) w (false :: f) []) =
      some (cfg (if q.getD false then .clause none else .clearRaw false) w f []) := by
  cases h : q.getD false <;> simp [FinTM2.step, machine, h] <;> rfl

/-- A literal marker without a polarity is rejected. -/
private theorem clause_short (q : Option Bool) (w : Bits) :
    machine.step (cfg (.clause q) w [true] []) = some (cfg (.clearRaw false) w [] []) := by
  simp [FinTM2.step, machine]; rfl

/-- A literal marker and polarity start a unary-index scan. -/
private theorem clause_literal (q : Option Bool) (sign : Bool) (w f : Bits) :
    machine.step (cfg (.clause q) w (true :: sign :: f) []) =
      some (cfg (.index (q.getD false) sign) w f []) := by
  cases sign <;> simp [FinTM2.step, machine] <;> rfl

/-- Each literal is charged to the bits it consumes, even though the witness is reused. -/
private def evalRun (fuel : ℕ) (w f : Bits) (q : Option Bool) (enough : f.length < fuel) :
    EvalsToInTime machine.step (cfg (.clause q) w f [])
      (some (haltList machine [check fuel f w q])) (2 * f.length + w.length + 4) := by
  induction fuel generalizing f q with
  | zero => omega
  | succ fuel ih =>
    rcases f with _ | ⟨a, f⟩
    · exact relax (prepend (clause_end q w) (clearRaw q.isNone w [] [])) (by simp)
    cases a
    · cases h : q.getD false
      · have hs := clause_sep q w f
        rw [h] at hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        simp only [check, h, Bool.false_and]
        exact relax (prepend hs (clearRaw false w f [])) (by simp; omega)
      · have hs := clause_sep q w f
        rw [h] at hs
        simp only [↓reduceIte] at hs
        simp only [check, h, Bool.true_and]
        exact relax (prepend hs (ih f none (by simp at enough; omega))) (by simp)
    · rcases f with _ | ⟨sign, f⟩
      · exact relax (prepend (clause_short q w) (clearRaw false w [] [])) (by simp)
      · cases h : probe f w with
        | none =>
          simp only [check, h]
          exact relax (prepend (clause_literal q sign w f) (scanNone _ _ f w [] h))
            (by simp)
        | some result =>
          obtain ⟨b, rest⟩ := result
          simp only [check, h]
          have hl := probe_length h
          have first := scanOk (ok := q.getD false) (sign := sign) f w [] h
          simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at first
          have tail := ih rest (some (q.getD false || b == sign)) (by simp at enough; omega)
          exact relax (prepend (clause_literal q sign w f) (followedBy first tail))
            (by simp only [List.length_cons]; omega)

/-- The pair encoding doubles each formula bit and adds one delimiter. -/
private theorem framed_length (f w : Bits) :
    (encodeBitPair (f, w)).length = 2 * f.length + 1 + w.length := by
  simp only [encodeBitPair, List.length_append]
  congr 1
  induction f with
  | nil => rfl
  | cons b f ih =>
    simp only [encodeBitsWithEnd, List.length_cons]
    omega

/-- The verifier runs in at most twice the length of the framed input plus four TM2 steps. -/
noncomputable def verifierMachine : TM2ComputableInPolyTime encodeBitPair encodeBool verify where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2 * Polynomial.X + 4
  outputsFun := by
    rintro ⟨f, w⟩
    change EvalsToInTime machine.step (initList machine (List.map id (encodeBitPair (f, w))))
      (some (haltList machine (List.map id [verify (f, w)])))
      ((2 * Polynomial.X + 4).eval (encodeBitPair (f, w)).length)
    rw [List.map_id, List.map_id, init_eq]
    have rev := reverseFormula w [] f.reverse
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at rev
    have read := readPair f w []
    simp only [List.append_nil] at read
    exact relax (followedBy (followedBy read rev) (evalRun (f.length + 1) w f none (by omega)))
      (by simp [framed_length]; omega)


/-- An ordinary CNF formula is satisfiable if some total assignment satisfies every clause. -/
def Satisfiable (f : Formula) : Prop :=
  ∃ a : ℕ → Bool, ∀ c ∈ f, ∃ l ∈ c, a l.index = l.polarity

/-- A raw string is in the language precisely if it encodes an ordinary satisfiable CNF. -/
noncomputable def sat (x : Bits) : Bool :=
  @decide (∃ f, encodeFormula f = x ∧ Satisfiable f) (Classical.propDecidable _)

/-- Incrementing the variable index prepends one unary bit. -/
private theorem encodeIndex_succ (n : ℕ) : encodeIndex (n + 1) = true :: encodeIndex n := by
  simp [encodeIndex, List.replicate_succ]

/-- On a complete unary code, the scan agrees with zero-based list lookup. -/
private theorem probe_encode (n : ℕ) (rest w : Bits) :
    probe (encodeIndex n ++ rest) w = (w[n]?).map (fun b => (b, rest)) := by
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih =>
    rw [encodeIndex_succ]
    cases w with
    | nil => rfl
    | cons b w => exact ih w

/-- A successful scan identifies a complete unary code with an in-range variable. -/
private theorem probe_split {f w : Bits} {b : Bool} {rest : Bits}
    (h : probe f w = some (b, rest)) :
    ∃ n, f = encodeIndex n ++ rest ∧ w[n]? = some b := by
  induction f generalizing w with
  | nil => simp [probe] at h
  | cons a f ih =>
    cases w with
    | nil => cases a <;> simp [probe] at h
    | cons c w =>
      cases a
      · simp [probe] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨0, rfl, rfl⟩
      · obtain ⟨n, hn, hw⟩ := ih (w := w) h
        exact ⟨n + 1, by simp [encodeIndex_succ, hn], hw⟩

/-- Once enough fuel is supplied, the result is independent of the amount of fuel. -/
private theorem check_fuel (n m : ℕ) (f w : Bits) (q : Option Bool)
    (hn : f.length < n) (hm : f.length < m) : check n f w q = check m f w q := by
  induction n generalizing m f q with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rcases f with _ | ⟨a, f⟩
      · rfl
      cases a
      · simp only [check]
        rw [ih m f none (by simp at hn; omega) (by simp at hm; omega)]
      · rcases f with _ | ⟨sign, f⟩
        · rfl
        · cases hp : probe f w with
          | none => simp [check, hp]
          | some p =>
            have hl := probe_length hp
            simp only [check, hp]
            exact ih m p.2 _ (by simp at hn; omega) (by simp at hm; omega)

/-- Evaluate a stream with enough fuel for any well-formed or malformed input. -/
private def stream (f w : Bits) (q : Option Bool) : Bool := check (f.length + 1) f w q

/-- An empty stream is accepted exactly at a clause boundary. -/
@[simp] private theorem stream_nil (w : Bits) (q : Option Bool) :
    stream [] w q = q.isNone := rfl

/-- A separator requires the current clause and the remaining formula to pass. -/
private theorem stream_separator (f w : Bits) (q : Option Bool) :
    stream (false :: f) w q = (q.getD false && stream f w none) := rfl

/-- A literal checks its variable and updates the current clause flag. -/
private theorem stream_literal (f w : Bits) (q : Option Bool) (sign : Bool) :
    stream (true :: sign :: f) w q =
      match probe f w with
      | none => false
      | some (b, rest) => stream rest w (some (q.getD false || b == sign)) := by
  cases h : probe f w with
  | none => simp [stream, check, h]
  | some p =>
    have hl := probe_length h
    simp only [stream, List.length_cons, check, h]
    exact check_fuel _ _ _ _ _ (by omega) (by omega)

/-- An accepted stream has complete clauses and may be empty at a clause boundary. -/
private theorem stream_reencode (f w : Bits) (q : Option Bool) (h : stream f w q = true) :
    (∃ (c : List Literal) (tail : Formula),
      f = c.flatMap encodeLiteral ++ false :: encodeFormula tail) ∨
      (q = none ∧ f = []) := by
  induction len : f.length using Nat.strong_induction_on generalizing f q with
  | h len ih =>
    rcases f with _ | ⟨a, f⟩
    · exact Or.inr ⟨Option.isNone_iff_eq_none.mp h, rfl⟩
    cases a
    · rw [stream_separator, Bool.and_eq_true] at h
      obtain ⟨tail, rfl⟩ : ∃ tail, f = encodeFormula tail := by
        rcases ih f.length (by simp at len; omega) f none h.2 rfl with ⟨c, tail, hc⟩ | ⟨_, hf⟩
        · exact ⟨c :: tail, hc⟩
        · exact ⟨[], hf⟩
      exact Or.inl ⟨[], tail, rfl⟩
    · rcases f with _ | ⟨sign, f⟩
      · contradiction
      · rw [stream_literal] at h
        cases hp : probe f w with
        | none => simp [hp] at h
        | some p =>
          obtain ⟨b, rest⟩ := p
          rw [hp] at h
          have hl := probe_length hp
          obtain ⟨n, hn, _⟩ := probe_split hp
          rcases ih rest.length (by simp at len; omega) rest
            (some (q.getD false || b == sign)) h rfl with ⟨c, tail, ht⟩ | ⟨hq, _⟩
          · exact Or.inl ⟨⟨n, sign⟩ :: c, tail,
              by simp [encodeLiteral, List.flatMap_cons, hn, ht, List.append_assoc]⟩
          · contradiction

/-- An accepted raw instance has a complete CNF encoding. -/
theorem verify_reencode {f w : Bits} (h : verify (f, w) = true) :
    ∃ φ, encodeFormula φ = f := by
  rcases stream_reencode f w none h with ⟨c, tail, hc⟩ | ⟨_, hf⟩
  · exact ⟨c :: tail, hc.symm⟩
  · exact ⟨[], hf.symm⟩

/-- Every encoded literal is checked, and each clause needs a true literal. -/
private theorem stream_clause (c : List Literal) (rest w : Bits) (q : Option Bool) :
    stream (c.flatMap encodeLiteral ++ false :: rest) w q = true ↔
      (∀ l ∈ c, l.index < w.length) ∧
      (q.getD false = true ∨ ∃ l ∈ c, w[l.index]? = some l.polarity) ∧
      stream rest w none = true := by
  induction c generalizing q with
  | nil => simp [stream_separator, Bool.and_eq_true]
  | cons l c ih =>
    simp only [List.flatMap_cons, List.append_assoc, encodeLiteral, List.cons_append,
      stream_literal, probe_encode]
    cases h : w[l.index]? with
    | none =>
      have hn : ¬l.index < w.length := by simpa [List.getElem?_eq_none_iff] using h
      simp [hn]
    | some b =>
      have hn : l.index < w.length := by
        by_contra n
        have no : w[l.index]? = none := List.getElem?_eq_none_iff.mpr (by omega)
        simp [h] at no
      have split : (∃ x ∈ l :: c, w[x.index]? = some x.polarity) ↔
          b = l.polarity ∨ ∃ x ∈ c, w[x.index]? = some x.polarity := by
        constructor
        · rintro ⟨x, hx, hv⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl (Option.some.inj (h.symm.trans hv))
          · exact Or.inr ⟨x, hx, hv⟩
        · rintro (heq | ⟨x, hx, hv⟩)
          · exact ⟨l, List.mem_cons_self, h.trans (congrArg some heq)⟩
          · exact ⟨x, List.mem_cons_of_mem _ hx, hv⟩
      simp only [Option.map_some, ih, List.forall_mem_cons, hn, true_and, Option.getD_some,
        Bool.or_eq_true, beq_iff_eq, split]
      tauto

/-- The stream semantics on a valid encoding agrees with bounded assignment lookup. -/
theorem verify_encoded (f : Formula) (w : Bits) :
    verify (encodeFormula f, w) = true ↔
      (∀ c ∈ f, ∀ l ∈ c, l.index < w.length) ∧
      (∀ c ∈ f, ∃ l ∈ c, w[l.index]? = some l.polarity) := by
  change stream (encodeFormula f) w none = true ↔ _
  induction f with
  | nil => simp [encodeFormula]
  | cons c f ih =>
    rw [encodeFormula, stream_clause, ih]
    simp only [Option.getD_none, Bool.false_eq_true, false_or, List.forall_mem_cons]
    tauto

/-- The unary index of each literal is smaller than the full formula length. -/
theorem index_lt_encoded_length {f : Formula} {c : List Literal} {l : Literal}
    (hc : c ∈ f) (hl : l ∈ c) : l.index < (encodeFormula f).length := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hl
  have hclause : l.index < ((pre ++ l :: post).flatMap encodeLiteral).length := by
    simp [List.flatMap_append, encodeLiteral, encodeIndex]
    omega
  induction f with
  | nil => contradiction
  | cons hd f ih =>
    rcases List.mem_cons.mp hc with h | h
    · subst hd
      simp only [encodeFormula, List.length_append, List.length_cons]
      omega
    · have htail := ih h
      simp only [encodeFormula, List.length_append, List.length_cons]
      omega

/-- Any satisfying assignment restricts to a certificate of length the instance bit count. -/
private theorem witness_exists {f : Formula} (h : Satisfiable f) :
    ∃ w : Bits, w.length ≤ (encodeFormula f).length ∧ verify (encodeFormula f, w) = true := by
  obtain ⟨a, ha⟩ := h
  let w := List.ofFn (fun i : Fin (encodeFormula f).length => a i)
  have hlen : w.length = (encodeFormula f).length := List.length_ofFn
  refine ⟨w, hlen.le, (verify_encoded f w).2 ⟨?_, ?_⟩⟩
  · intro c hc l hl
    rw [hlen]
    exact index_lt_encoded_length hc hl
  · intro c hc
    obtain ⟨l, hl, heq⟩ := ha c hc
    have hi : l.index < w.length := by
      rw [hlen]
      exact index_lt_encoded_length hc hl
    refine ⟨l, hl, ?_⟩
    rw [List.getElem?_eq_getElem hi]
    simpa [w] using heq

/-- Any accepted assignment extends to a total satisfying assignment. -/
private theorem witness_sound {f : Formula} {w : Bits} (h : verify (encodeFormula f, w) = true) :
    Satisfiable f := by
  refine ⟨fun n => w[n]?.getD false, ?_⟩
  intro c hc
  obtain ⟨l, hl, heq⟩ := (verify_encoded f w).1 h |>.2 c hc
  exact ⟨l, hl, by simp [heq]⟩

/-- Across all bitstrings, membership is equivalent to an accepted linear-size certificate. -/
theorem sat_iff_verifier (x : Bits) :
    sat x ↔ ∃ w : Bits, w.length ≤ x.length ∧ verify (x, w) := by
  classical
  rw [sat, decide_eq_true_eq]
  constructor
  · rintro ⟨f, rfl, hf⟩
    exact witness_exists hf
  · rintro ⟨w, _, hw⟩
    obtain ⟨f, rfl⟩ := verify_reencode hw
    exact ⟨f, rfl, witness_sound hw⟩

/-- On a formula encoding, the bitstring language agrees with ordinary CNF satisfiability. -/
theorem sat_encode (f : Formula) : sat (encodeFormula f) ↔ Satisfiable f := by
  rw [sat_iff_verifier]
  exact ⟨fun ⟨_, _, h⟩ => witness_sound h, witness_exists⟩

/-- Unary-index CNF satisfiability belongs to the canonical Left to Solve NP class. -/
theorem sat_mem_NPClass : sat ∈ NPClass := by
  refine ⟨Polynomial.X, verify, ⟨verifierMachine⟩, fun x => ?_⟩
  simpa using sat_iff_verifier x

#print axioms verifierMachine
#print axioms verify_encoded
#print axioms verify_reencode
#print axioms sat_iff_verifier
#print axioms sat_encode
#print axioms sat_mem_NPClass

end OMA.S_opg_p_vs_np.CnfSat
