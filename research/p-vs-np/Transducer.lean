import BitReduction

/-!
# A polynomial-time TM2 for the unary-index CNF reduction

AI agents by Baris Ari

Four Boolean stacks hold the remaining input, work bits, a unary counter
and the reversed output. After counting the input, one sweep reads its
tokens. A split copies and restores the counter and increments it. At
end of input the machine drains the work stacks and writes either the
forward output or the encoding of one empty clause.
-/

namespace OMA.S_opg_p_vs_np.CnfSat.To3Cnf

open Computability Function StateTransition Turing

private inductive Key
  | raw | temp | counter | out
  deriving DecidableEq

private instance : Fintype Key where
  elems := {.raw, .temp, .counter, .out}
  complete k := by cases k <;> simp

private inductive Label
  | countInput | reverseInput
  | scan (mode : Mode)
  | emitPos | emitNeg
  | finish (ok : Bool)
  | drain (ok : Bool)
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.countInput, .reverseInput, .emitPos, .emitNeg} ∪
    Finset.univ.image Label.scan ∪ Finset.univ.image Label.finish ∪ Finset.univ.image Label.drain
  complete l := by cases l <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Key => Bool) Label (Option Bool)

private def read (k : Key) (onEmpty : Stmt) (onBit : Bool → Stmt) : Stmt :=
  .pop k (fun _ b => b)
    (.branch Option.isSome (.branch (fun s => s.getD false) (onBit true) (onBit false)) onEmpty)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

private def put (k : Key) (b : Bool) (next : Stmt) : Stmt := .push k (fun _ => b) next

/-- The scanner's next mode, including the clause restarted by a split. -/
private def nextMode (m : Mode) (b : Bool) : Mode :=
  match m with
  | .marker count =>
    if b then .sign (if count = .zero then .one else .two) else .marker .zero
  | .sign count => .index count
  | .index count => if b then .index count else .marker count

/-- Only the third literal marker in an output clause requires a split. -/
private def splitOn (m : Mode) (b : Bool) : Bool := b && decide (m = .marker .two)

private def program : Label → Stmt
  | .countInput =>
    read .raw (jump .reverseInput) fun b =>
      put .temp b (put .counter true (jump .countInput))
  | .reverseInput =>
    read .temp (jump (.scan (.marker .zero))) fun b => put .raw b (jump .reverseInput)
  | .scan m =>
    read .raw (jump (.finish (decide (m = .marker .zero)))) fun b =>
      if splitOn m b then put .out true (put .out true (jump .emitPos))
      else put .out b (jump (.scan (nextMode m b)))
  | .emitPos =>
    read .counter
      (put .out false (put .out false (put .out true (put .out false (jump .emitNeg)))))
      fun _ => put .temp true (put .out true (jump .emitPos))
  | .emitNeg =>
    read .temp (put .out false (put .out true (put .counter true (jump (.scan (.sign .two))))))
      fun _ => put .counter true (put .out true (jump .emitNeg))
  | .finish ok =>
    read .counter (jump (.drain ok)) fun _ => jump (.finish ok)
  | .drain ok =>
    if ok then read .out (.load (fun _ => none) .halt) fun b =>
      put .raw b (jump (.drain true))
    else read .out (.load (fun _ => none) (put .raw false .halt)) fun _ => jump (.drain false)

/-- A four-stack transducer with the raw stack reused for its final output. -/
private abbrev machine : FinTM2 where
  K := Key
  k₀ := .raw
  k₁ := .raw
  Γ _ := Bool
  Λ := Label
  main := .countInput
  σ := Option Bool
  initialState := none
  m := program

private def contents (r t n o : Bits) : Key → Bits
  | .raw => r
  | .temp => t
  | .counter => n
  | .out => o

private def cfg (l : Label) (r t n o : Bits) : machine.Cfg :=
  ⟨some l, none, contents r t n o⟩

@[simp] private theorem update_raw (r t n o x : Bits) :
    update (contents r t n o) .raw x = contents x t n o := by funext k; cases k <;> rfl

@[simp] private theorem update_temp (r t n o x : Bits) :
    update (contents r t n o) .temp x = contents r x n o := by funext k; cases k <;> rfl

@[simp] private theorem update_counter (r t n o x : Bits) :
    update (contents r t n o) .counter x = contents r t x o := by funext k; cases k <;> rfl

@[simp] private theorem update_out (r t n o x : Bits) :
    update (contents r t n o) .out x = contents r t n x := by funext k; cases k <;> rfl

@[simp] private theorem stacks_raw (r t n o) : contents r t n o .raw = r := rfl
@[simp] private theorem stacks_temp (r t n o) : contents r t n o .temp = t := rfl
@[simp] private theorem stacks_counter (r t n o) : contents r t n o .counter = n := rfl
@[simp] private theorem stacks_out (r t n o) : contents r t n o .out = o := rfl

private theorem init_eq (x : Bits) : initList machine x = cfg .countInput x [] [] [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (x : Bits) :
    haltList machine x = ⟨none, none, contents x [] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

private abbrev Run (a b : machine.Cfg) (n : ℕ) :=
  EvalsToInTime machine.step a (some b) n

private def prepend {a b c : machine.Cfg} {n : ℕ} (h : machine.step a = some b)
    (run : Run b c n) : Run a c (n + 1) :=
  ⟨⟨run.steps + 1, by rw [iterate_succ_apply]; exact (congrArg _ h).trans run.evals_in_steps⟩,
    Nat.succ_le_succ run.steps_le_m⟩

private def relax {a b : machine.Cfg} {m n : ℕ} (run : Run a b m) (h : m ≤ n) :
    Run a b n := ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

private def followedBy {a b c : machine.Cfg} {m n : ℕ}
    (first : Run a b m) (next : Run b c n) : Run a c (m + n) :=
  relax (EvalsToInTime.trans _ _ _ _ _ _ first next) (by omega)

private def tally (n : ℕ) : Bits := List.replicate n true

private theorem tally_succ (n : ℕ) : tally (n + 1) = true :: tally n := by
  simp [tally, List.replicate_succ]

private theorem tally_snoc (n : ℕ) : tally n ++ [true] = tally (n + 1) := by
  simp [tally, List.replicate_succ']

attribute [local simp] cfg program read put jump

/-- Move every input bit to the temporary stack while counting it in unary. -/
private def countInput (x t : Bits) (n : ℕ) :
    Run (cfg .countInput x t (tally n) [])
      (cfg .reverseInput [] (x.reverse ++ t) (tally (n + x.length)) []) (x.length + 1) := by
  induction x generalizing t n with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero]
    exact prepend (by simp [FinTM2.step, machine]; rfl) (EvalsToInTime.refl _ _)
  | cons b x ih =>
    have hstep : machine.step (cfg .countInput (b :: x) t (tally n) []) =
        some (cfg .countInput x (b :: t) (tally (n + 1)) []) := by
      cases b <;> simp [FinTM2.step, machine, tally_succ] <;> rfl
    have hrun := prepend hstep (ih (b :: t) (n + 1))
    rw [show n + 1 + x.length = n + (x.length + 1) by omega] at hrun
    simpa [List.reverse_cons, List.append_assoc] using hrun

/-- Put the counted input back in forward order and start scanning. -/
private def reverseInput (r t : Bits) (n : ℕ) :
    Run (cfg .reverseInput r t (tally n) [])
      (cfg (.scan (.marker .zero)) (t.reverse ++ r) [] (tally n) []) (t.length + 1) := by
  induction t generalizing r with
  | nil =>
    simpa using prepend (by simp [FinTM2.step, machine]; rfl) (EvalsToInTime.refl _ _)
  | cons b t ih =>
    have hstep : machine.step (cfg .reverseInput r (b :: t) (tally n) []) =
        some (cfg .reverseInput (b :: r) t (tally n) []) := by
      cases b <;> simp [FinTM2.step, machine] <;> rfl
    simpa [List.reverse_cons, List.append_assoc] using prepend hstep (ih (b :: r))

/-- Copy the counter to the output while moving it to the temporary stack. -/
private def emitPos (r o : Bits) (n t : ℕ) :
    Run (cfg .emitPos r (tally t) (tally n) o)
      (cfg .emitNeg r (tally (t + n)) [] (false :: true :: false :: false :: tally n ++ o))
      (n + 1) := by
  induction n generalizing o t with
  | zero =>
    change Run (cfg .emitPos r (tally t) [] o)
      (cfg .emitNeg r (tally t) [] (false :: true :: false :: false :: o)) 1
    exact prepend (by simp [FinTM2.step, machine]; rfl) (EvalsToInTime.refl _ _)
  | succ n ih =>
    have hstep : machine.step (cfg .emitPos r (tally t) (tally (n + 1)) o) =
        some (cfg .emitPos r (tally (t + 1)) (tally n) (true :: o)) := by
      simp [FinTM2.step, machine, tally_succ]; rfl
    have hrun := prepend hstep (ih (true :: o) (t + 1))
    rw [show t + 1 + n = t + (n + 1) by omega] at hrun
    simpa only [← tally_snoc n, List.cons_append, List.append_assoc, List.nil_append]
      using hrun

/-- Copy the counter again while restoring it, then increment it once. -/
private def emitNeg (r o : Bits) (n t : ℕ) :
    Run (cfg .emitNeg r (tally t) (tally n) o)
      (cfg (.scan (.sign .two)) r [] (tally (n + t + 1)) (true :: false :: tally t ++ o))
      (t + 1) := by
  induction t generalizing o n with
  | zero =>
    change Run (cfg .emitNeg r [] (tally n) o)
      (cfg (.scan (.sign .two)) r [] (tally (n + 1)) (true :: false :: o)) 1
    exact prepend (by simp [FinTM2.step, machine, tally_succ]; rfl) (EvalsToInTime.refl _ _)
  | succ t ih =>
    have hstep : machine.step (cfg .emitNeg r (tally (t + 1)) (tally n) o) =
        some (cfg .emitNeg r (tally t) (tally (n + 1)) (true :: o)) := by
      simp [FinTM2.step, machine, tally_succ]; rfl
    have hrun := prepend hstep (ih (true :: o) (n + 1))
    rw [show n + 1 + t + 1 = n + (t + 1) + 1 by omega] at hrun
    simpa only [← tally_snoc t, List.cons_append, List.append_assoc, List.nil_append]
      using hrun

/-- Emit both auxiliary names and the incoming literal's marker. -/
private def splitRun (x o : Bits) (n : ℕ) :
    Run (cfg (.scan (.marker .two)) (true :: x) [] (tally n) o)
      (cfg (.scan (.sign .two)) x [] (tally (n + 1)) ((splitBits n ++ [true]).reverse ++ o))
      (2 * n + 3) := by
  have hstep : machine.step (cfg (.scan (.marker .two)) (true :: x) [] (tally n) o) =
      some (cfg .emitPos x [] (tally n) (true :: true :: o)) := by
    simp [FinTM2.step, machine, splitOn]; rfl
  have first := emitPos x (true :: true :: o) n 0
  simp only [Nat.zero_add] at first
  have second := emitNeg x (false :: true :: false :: false :: tally n ++ true :: true :: o) 0 n
  simp only [Nat.zero_add] at second
  have hrun := prepend hstep (followedBy first second)
  simp [splitBits, encodeLiteral, fresh, encodeIndex, List.reverse_append, tally,
    List.append_assoc] at hrun ⊢
  exact relax hrun (by omega)

/-- Process a single ordinary bit without allocating an auxiliary name. -/
private theorem scan_normal (m : Mode) (b : Bool) (x o : Bits) (n : ℕ)
    (h : splitOn m b = false) :
    machine.step (cfg (.scan m) (b :: x) [] (tally n) o) =
      some (cfg (.scan (nextMode m b)) x [] (tally n) (b :: o)) := by
  cases b <;> simp [FinTM2.step, machine, h] <;> rfl

/-- The scanner's ordinary bit transition implements the corresponding pure equation. -/
private theorem scan_normal_eq (m : Mode) (b : Bool) (x : Bits) (n : ℕ)
    (h : splitOn m b = false) :
    scan n m (b :: x) = emit [b] (scan n (nextMode m b) x) := by
  cases m with
  | marker count => cases count <;> cases b <;> simp_all [scan, splitOn, nextMode]
  | sign count => cases b <;> rfl
  | index count => cases b <;> rfl

/-- A complete scanner transition consumes a bit and emits a bounded output block. -/
private structure ScanStep (m : Mode) (b : Bool) (x o : Bits) (n : ℕ) where
  mode : Mode
  index : ℕ
  block : Bits
  run : Run (cfg (.scan m) (b :: x) [] (tally n) o)
    (cfg (.scan mode) x [] (tally index) (block.reverse ++ o)) (2 * n + 8)
  index_le : index ≤ n + 1
  block_le : block.length ≤ 2 * n + 8
  spec : scan n m (b :: x) = emit block (scan index mode x)

private def scanStep (m : Mode) (b : Bool) (x o : Bits) (n : ℕ) :
    ScanStep m b x o n := by
  cases h : splitOn m b
  · exact ⟨nextMode m b, n, [b],
      relax (prepend (scan_normal m b x o n h) (EvalsToInTime.refl _ _)) (by omega),
      by omega, by simp, scan_normal_eq m b x n h⟩
  · simp only [splitOn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.sign .two, n + 1, splitBits n ++ [true],
      relax (splitRun x o n) (by omega), le_rfl, ?_, rfl⟩
    simp [splitBits, fresh]
    omega

private theorem emit_isSome (head : Bits) (tail : Option Bits) :
    (emit head tail).isSome = tail.isSome := by cases tail <;> rfl

private theorem scan_end (m : Mode) (o : Bits) (n : ℕ) :
    machine.step (cfg (.scan m) [] [] (tally n) o) =
      some (cfg (.finish (scan n m []).isSome) [] [] (tally n) o) := by
  have h : decide (m = .marker .zero) = (scan n m []).isSome := by
    cases m with
    | marker count => cases count <;> rfl
    | sign count => rfl
    | index count => rfl
  simp [FinTM2.step, machine, ← h]
  rfl

/-- The token sweep stores its output in reverse, with bounded counter and output lengths. -/
private structure ScanReport (cap n : ℕ) (m : Mode) (x o : Bits) where
  index : ℕ
  result : Bits
  run : Run (cfg (.scan m) x [] (tally n) o)
    (cfg (.finish (scan n m x).isSome) [] [] (tally index) result)
    ((2 * cap + 8) * x.length + 1)
  index_le : index ≤ cap
  result_le : result.length ≤ o.length + (2 * cap + 8) * x.length
  spec : ∀ y, scan n m x = some y → result = y.reverse ++ o

private def scanRun (cap n : ℕ) (m : Mode) (x o : Bits) (h : n + x.length ≤ cap) :
    ScanReport cap n m x o := by
  induction x generalizing n m o with
  | nil =>
    refine ⟨n, o, ?_, by simpa using h, by simp, ?_⟩
    · simpa using prepend (scan_end m o n) (EvalsToInTime.refl _ _)
    · intro y hy
      cases m with
      | marker count => cases count <;> simp_all [scan]
      | sign count => simp [scan] at hy
      | index count => simp [scan] at hy
  | cons b x ih =>
    let s := scanStep m b x o n
    have hi := s.index_le
    have hn : n ≤ cap := by simp only [List.length_cons] at h; omega
    let t := ih s.index s.mode (s.block.reverse ++ o) (by simp only [List.length_cons] at h; omega)
    refine ⟨t.index, t.result, ?_, t.index_le, ?_, ?_⟩
    · rw [s.spec, emit_isSome]
      exact relax (followedBy s.run t.run) (by simp only [List.length_cons, Nat.mul_succ]; omega)
    · have ht := t.result_le
      have hs := s.block_le
      simp only [List.length_append, List.length_reverse] at ht
      simp only [List.length_cons, Nat.mul_succ]
      omega
    · intro y hy
      rw [s.spec] at hy
      cases hx : scan s.index s.mode x with
      | none => simp [emit, hx] at hy
      | some suffix =>
        have hy' : s.block ++ suffix = y := by simpa [emit, hx] using hy
        rw [← hy', List.reverse_append, List.append_assoc]
        exact t.spec suffix hx

/-- Release the unary counter before producing a canonical halt configuration. -/
private def finish (ok : Bool) (o : Bits) (n : ℕ) :
    Run (cfg (.finish ok) [] [] (tally n) o) (cfg (.drain ok) [] [] [] o) (n + 1) := by
  induction n with
  | zero =>
    exact prepend (by simp [FinTM2.step, machine, tally]; rfl) (EvalsToInTime.refl _ _)
  | succ n ih =>
    exact prepend (by simp [FinTM2.step, machine, tally_succ]; rfl) ih

/-- Reverse good output, or discard a failed scan and emit a single empty clause. -/
private def drain (ok : Bool) (r o : Bits) :
    Run (cfg (.drain ok) r [] [] o) (haltList machine (if ok then o.reverse ++ r else false :: r))
      (o.length + 1) := by
  induction o generalizing r with
  | nil =>
    exact prepend (by cases ok <;> simp [FinTM2.step, machine, halt_eq] <;> rfl)
      (EvalsToInTime.refl _ _)
  | cons b o ih =>
    let r' := if ok then b :: r else r
    have hstep : machine.step (cfg (.drain ok) r [] [] (b :: o)) =
        some (cfg (.drain ok) r' [] [] o) := by
      cases ok <;> cases b <;> simp [FinTM2.step, machine, r'] <;> rfl
    have hrun := prepend hstep (ih r')
    cases ok <;> simpa [r', List.reverse_cons, List.append_assoc] using hrun

/-- On every bitstring the transducer emits the total raw reduction in quadratic time. -/
noncomputable def reduceBitsMachine : TM2ComputableInPolyTime id id reduceBits where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 8 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5
  outputsFun x := by
    change Run (initList machine (List.map id x)) (haltList machine (List.map id (reduceBits x)))
      ((8 * Polynomial.X ^ 2 + 20 * Polynomial.X + 5).eval x.length)
    rw [List.map_id, List.map_id, init_eq]
    have first := countInput x [] 0
    have reverse := reverseInput [] x.reverse x.length
    simp only [List.append_nil, Nat.zero_add, List.reverse_reverse, List.length_reverse]
      at first reverse
    let s := scanRun (2 * x.length) x.length (.marker .zero) x [] (by omega)
    let ok := (scan x.length (.marker .zero) x).isSome
    have last := followedBy (finish ok s.result s.index) (drain ok [] s.result)
    have he : (if ok then s.result.reverse ++ [] else [false]) = reduceBits x := by
      cases h : scan x.length (.marker .zero) x with
      | none => simp [ok, reduceBits, h]
      | some y => simp [ok, reduceBits, h, s.spec y h]
    rw [he] at last
    refine relax (followedBy (followedBy (followedBy first reverse) s.run) last) ?_
    have hi := s.index_le
    have ho := s.result_le
    simp only [List.length_nil, Nat.zero_add] at ho
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    have hpoly : (2 * (2 * x.length) + 8) * x.length =
        4 * x.length ^ 2 + 8 * x.length := by ring
    rw [hpoly] at ho ⊢
    omega

/-- CNF-SAT has a polynomial-time many-one reduction to unary three-CNF SAT. -/
theorem sat_reduces_to_satThree :
    ∃ f : Bits → Bits, Nonempty (TM2ComputableInPolyTime id id f) ∧
      ∀ x, sat x ↔ satThree (f x) :=
  ⟨reduceBits, ⟨reduceBitsMachine⟩, reduceBits_correct⟩

#print axioms reduceBitsMachine
#print axioms sat_reduces_to_satThree

end OMA.S_opg_p_vs_np.CnfSat.To3Cnf
