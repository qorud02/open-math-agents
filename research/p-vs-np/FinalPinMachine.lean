import FinalPinNumbering
import UnaryBlocks

/-!
# A polynomial-time TM2 for consecutive final-row units

AI agents by Baris Ari

The width field creates one counter mark for each stack cell and two marks for
control. A loop emits the positive unit at the current index and increments it.
The machine clears its work stacks and reverses the output before halting.
-/

namespace OMA.S_opg_p_vs_np.FinalEmitter

open CnfSat Turing Function Polynomial
open TM2Tableau.RowWriter TM2Tableau.RowWriter.Unary

/-- Unary width with a terminator. -/
def encodeWidth (w : ℕ) : Bits := ones w ++ [false]

/-- The expected bit stream for all final-row pins. -/
def pinsBits (keys width : ℕ) : Bits := encodeFormula (units 0 (2 + keys * width))

/-- Encoding peels off the first unit, including its clause terminator. -/
private theorem encode_units_succ (a c : ℕ) :
    encodeFormula (units a (c + 1)) =
      pinBits a false ++ encodeFormula (units (a + 1) c) := by
  simp [units, encodeFormula, pinBits, literalBits, encodeLiteral, encodeIndex,
    List.append_assoc]

/-- A positive unit uses one bit per unary mark and four framing bits. -/
private theorem unit_bits_length (a : ℕ) : (pinBits a false).length = a + 4 := by
  simp [pinBits, literalBits, encodeLiteral, encodeIndex]

/-- Bound the bit length by the number of units times the longest allowed encoding. -/
private theorem units_length_le (a c bound : ℕ) (h : a + c ≤ bound) :
    (encodeFormula (units a c)).length ≤ c * (bound + 4) := by
  induction c generalizing a with
  | zero => simp [units, encodeFormula]
  | succ c ih =>
    rw [encode_units_succ, List.length_append, unit_bits_length, Nat.succ_mul]
    have := ih (a + 1) (by omega)
    omega

/-- Unary work counters for the width, remaining units, current index and scratch. -/
private inductive Register
  | width | left | addr | tmp
  deriving DecidableEq

private instance : Fintype Register where
  elems := {.width, .left, .addr, .tmp}
  complete r := by cases r <;> simp

private abbrev S := Store Register
private abbrev B := Block Register

private def state (raw rev : Bits) (width left addr : ℕ) : S :=
  ⟨raw, rev, fun
    | .width => width
    | .left => left
    | .addr => addr
    | .tmp => 0⟩

private def writeAndAdvance : B := (literal .tmp .addr false true true).seq (mark [.addr])

/-- Emit the current positive unit and advance its address by one. -/
private theorem writeAndAdvance_run (raw rev : Bits) (w l a : ℕ) :
    Run writeAndAdvance (state raw rev w l a)
      (state raw ((pinBits a false).reverse ++ rev) w l (a + 1)) (4 * a + 5) := by
  let s := state raw ((pinBits a false).reverse ++ rev) w l a
  have h := literal_run (state raw rev w l a) .tmp .addr false true true (by decide) rfl
  have hm := mark_run s [.addr]
  have he : s.addMarks [.addr] 1 =
      state raw ((pinBits a false).reverse ++ rev) w l (a + 1) := by
    refine Store.ext rfl rfl (funext fun r => ?_)
    cases r <;> simp [s, state, Store.addMarks, List.count_cons]
  rw [he] at hm
  exact Code.Runs.seq (n := 1) h hm

private def writeUnits : B := .loop (.count .left) true skip writeAndAdvance

/-- The writing loop emits every remaining unit in order into the reverse buffer. -/
private theorem writeUnits_run (raw rev : Bits) (w l a bound : ℕ) (hb : a + l ≤ bound) :
    Run writeUnits (state raw rev w l a)
      (state raw ((encodeFormula (units a l)).reverse ++ rev) w 0 (a + l))
      (l * (4 * bound + 6) + 1) := by
  induction l generalizing a rev with
  | zero =>
    simp only [units, encodeFormula, List.reverse_nil, List.nil_append, Nat.add_zero, Nat.zero_mul]
    exact Code.Runs.loopEnd rfl
  | succ l ih =>
    let rev' := (pinBits a false).reverse ++ rev
    have hwrite := writeAndAdvance_run raw rev w l a
    have hread : (state raw rev w (l + 1) a).stacks (.count .left) = true :: ones l := by
      simp [state, Store.stacks, List.replicate_succ]
    have hbody : Code.Runs writeAndAdvance
        (update (state raw rev w (l + 1) a).stacks (.count .left) (ones l))
        (state raw rev' w l (a + 1)).stacks (4 * a + 5) := by
      rw [set_stack_count]
      convert hwrite using 2
      refine Store.ext rfl rfl (funext fun r => ?_)
      cases r <;> simp [state, Store.set]
    have hrest := ih rev' (a + 1) (by omega)
    have hrun := Code.Runs.loopTrue (f := skip) (p := true) hread hbody hrest
    have he : (a + 1) + l = a + (l + 1) := by omega
    rw [he] at hrun
    simp only [writeUnits, encode_units_succ, List.reverse_append, List.append_assoc]
    refine Code.Runs.weaken hrun ?_
    rw [Nat.add_mul, Nat.one_mul]
    omega

private def prepare (keys : ℕ) : B :=
  (parse .width).seq ((sweep .width (List.replicate keys .left)).seq (mark [.left, .left]))

/-- Parse the width and build one counter mark per cell and two for control. -/
private theorem prepare_run (keys w : ℕ) :
    Run (prepare keys) (state (encodeWidth w) [] 0 0 0)
      (state [] [] 0 (2 + keys * w) 0) (4 * w + 3) := by
  let s := state (encodeWidth w) [] 0 0 0
  let p := state [] [] w 0 0
  let q := state [] [] 0 (keys * w) 0
  have hp : ({s with raw := []}.set .width (s.count .width + w)) = p := by
    refine Store.ext rfl rfl (funext fun r => ?_)
    cases r <;> simp [s, p, state, Store.set]
  have hparse := parse_run s .width w [] rfl
  rw [hp] at hparse
  have hq : (p.set .width 0).addMarks (List.replicate keys .left) w = q := by
    refine Store.ext rfl rfl (funext fun r => ?_)
    cases r <;> simp [p, q, state, Store.addMarks, List.count_replicate, Nat.mul_comm]
  have hsweep := sweep_run p .width (List.replicate keys .left) (by simp)
  change Run _ _ ((p.set .width 0).addMarks (List.replicate keys .left) w) (2 * w + 1)
    at hsweep
  rw [hq] at hsweep
  have hmark : q.addMarks [.left, .left] 1 = state [] [] 0 (2 + keys * w) 0 := by
    refine Store.ext rfl rfl (funext fun r => ?_)
    cases r <;> simp [q, state, Store.addMarks, List.count_cons, Nat.add_comm]
  have hm := mark_run q [.left, .left]
  rw [hmark] at hm
  refine Code.Runs.weaken (Code.Runs.seq hparse (Code.Runs.seq hsweep hm)) ?_
  omega

private def writer (keys : ℕ) : B :=
  (prepare keys).seq (writeUnits.seq ((sweep .addr []).seq drain))

/-- Preparing, writing, clearing and draining leave only the forward output. -/
private theorem writer_run (keys w : ℕ) :
    Run (writer keys) (state (encodeWidth w) [] 0 0 0) (state (pinsBits keys w) [] 0 0 0)
      (let c := 2 + keys * w; c * (6 * c + 16) + 4 * w + 7) := by
  let c := 2 + keys * w
  let bits := pinsBits keys w
  have hprep := prepare_run keys w
  have hwrite : Run writeUnits (state [] [] 0 c 0) (state [] bits.reverse 0 0 c)
      (c * (4 * c + 6) + 1) := by
    simpa [bits, pinsBits, c] using writeUnits_run [] [] 0 c 0 c (by simp)
  have hclear : Run (sweep .addr []) (state [] bits.reverse 0 0 c)
      (state [] bits.reverse 0 0 0) (2 * c + 1) := by
    convert clear_run (state [] bits.reverse 0 0 c) .addr using 2
    all_goals try rfl
    refine Store.ext rfl rfl (funext fun r => ?_)
    cases r <;> simp [state, Store.set]
  have hdrain : Run drain (state [] bits.reverse 0 0 0) (state bits [] 0 0 0)
      (2 * bits.length + 1) := by
    simpa [state] using drain_run (state [] bits.reverse 0 0 0)
  have hlen : bits.length ≤ c * (c + 4) := units_length_le 0 c c (by simp)
  refine Code.Runs.weaken (Code.Runs.seq hprep (Code.Runs.seq hwrite
    (Code.Runs.seq hclear hdrain))) ?_
  change 4 * w + 3 + (c * (4 * c + 6) + 1 + (2 * c + 1 + (2 * bits.length + 1))) ≤
    c * (6 * c + 16) + 4 * w + 7
  have he : c * (6 * c + 16) = c * (4 * c + 6) + 2 * c * (c + 4) + 2 * c := by ring
  rw [he]
  nlinarith

/-- Empty registers and reverse buffer give the canonical input or output stacks. -/
private theorem state_stacks (raw : Bits) : (state raw [] 0 0 0).stacks = Code.io .raw raw := by
  funext k
  cases k with
  | raw | rev => rfl
  | count r => cases r <;> rfl

/-- The time bound in the length of the unary width field, including halt. -/
noncomputable def pinsTime (keys : ℕ) : Polynomial ℕ :=
  let c := 2 + C keys * X
  c * (6 * c + 16) + 4 * X + 8

/-- The input-length polynomial also pays for the final halt step. -/
private theorem writer_time_le (keys w : ℕ) :
    (let c := 2 + keys * w; c * (6 * c + 16) + 4 * w + 7) + 1 ≤
      (pinsTime keys).eval (encodeWidth w).length := by
  simp only [pinsTime, eval_add, eval_mul, eval_C, eval_X, eval_ofNat, encodeWidth,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil, Nat.zero_add]
  rw [Nat.add_assoc _ 7 1]
  have hw : w ≤ w + 1 := Nat.le_succ _
  gcongr
  omega

/-- Compile the bounded writer run to the standard TM2 input and halt configurations. -/
private theorem raw_run (keys w : ℕ) :
    Nonempty (TM2OutputsInTime (Code.machine (writer keys) .raw) (encodeWidth w)
      (some (pinsBits keys w)) ((pinsTime keys).eval (encodeWidth w).length)) := by
  have h := writer_run keys w
  simp only [Run, state_stacks] at h
  obtain ⟨r⟩ := h.outputs
  exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans (writer_time_le keys w)⟩⟩

/-- A single finite TM2 for each fixed stack count. -/
noncomputable def pinsMachine (keys : ℕ) :
    TM2ComputableInPolyTime encodeWidth id (pinsBits keys) where
  tm := Code.machine (writer keys) .raw
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := pinsTime keys
  outputsFun w := by
    let run (x y : Bits) := TM2OutputsInTime (Code.machine (writer keys) .raw) x (some y)
      ((pinsTime keys).eval (encodeWidth w).length)
    change run ((encodeWidth w).map id) ((pinsBits keys w).map id)
    rw [List.map_id, List.map_id]
    exact Classical.choice (raw_run keys w)

/-- The machine emits the exact unary bits and halts within the polynomial. -/
theorem run_pinsMachine (keys w : ℕ) :
    Nonempty (TM2OutputsInTime (pinsMachine keys).tm (encodeWidth w)
      (some (pinsBits keys w)) ((pinsTime keys).eval (encodeWidth w).length)) :=
  raw_run keys w

#print axioms pinsMachine
#print axioms run_pinsMachine

end OMA.S_opg_p_vs_np.FinalEmitter
