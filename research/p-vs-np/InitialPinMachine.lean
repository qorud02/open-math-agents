import InitialPins
import ParameterMachine
import UnaryBlocks

/-!
# Polynomial-time TM2 for the initial input pins

AI agents by Baris Ari

Read the instance frame and emit its units while retaining a count of its cells.
Consume the three unary parameters, subtract the framed length and witness bound
from the width, and emit one empty-cell unit for every remaining cell. No unit
is emitted at a free witness position. A final reversal restores clause order.
-/

namespace OMA.S_opg_p_vs_np.InitialEmitter

open CnfSat Computability Function Turing
open TM2Tableau.RowWriter TM2Tableau.RowWriter.Unary
open CookLevinParameters (encodeDimensions parameterWord rowCount stackWidth stepLimit)

inductive Register
  | index | scratch | framed | left
  deriving DecidableEq

instance : Fintype Register :=
  Fintype.ofEquiv (Fin 4) {
    toFun := fun i => match i.val with
      | 0 => .index
      | 1 => .scratch
      | 2 => .framed
      | _ => .left
    invFun := fun
      | .index => 0
      | .scratch => 1
      | .framed => 2
      | .left => 3
    left_inv := by decide
    right_inv := by intro r; cases r <;> rfl }

private abbrev S := Store Register
private abbrev BlockCode := Block Register

private def state (raw out : Bits) (i framed left : ℕ) : S :=
  ⟨raw, out, fun
    | .index => 3 * i
    | .scratch => 0
    | .framed => framed
    | .left => left⟩

private def withOutput (s : S) (out : Bits) : S := {s with rev := out.reverse ++ s.rev}

/-- Replacing the input stack preserves every counter and the reversed output. -/
private theorem state_raw (raw raw' out : Bits) (i f l : ℕ) :
    update (state raw out i f l).stacks .raw raw' = (state raw' out i f l).stacks :=
  set_stack_raw ..

/-- All literal lengths include a header, polarity and two terminators. -/
private theorem pin_length (i : ℕ) (v : Option Bool) :
    (encodeFormula (pin i v)).length ≤ 3 * i + 6 := by
  rw [encode_pin]
  cases v with
  | none => simp [offset]
  | some b => cases b <;> simp [offset]

/-- Copy a cell base into the output and restore it after adding the value offset. -/
private def writeUnit (v : Option Bool) : BlockCode :=
  (emit [true, true]).seq <| (sweep .index [.scratch] true).seq <|
    (emit (ones (offset v) ++ [false, false])).seq (sweep .scratch [.index])

private theorem writeUnit_run (raw out : Bits) (i f l : ℕ) (v : Option Bool) :
    Run (writeUnit v) (state raw out i f l)
      (withOutput (state raw out i f l) (encodeFormula (pin i v))) (12 * i + 4) := by
  let s := state raw out i f l
  let a := withOutput s [true, true]
  let b := (a.set .index 0).addMarks [.scratch] (3 * i) true
  let d := withOutput b (ones (offset v) ++ [false, false])
  have h₁ : Run (emit [true, true]) s a 1 := emit_run s _
  have h₂ : Run (sweep .index [.scratch] true) a b (2 * (3 * i) + 1) :=
    sweep_run a _ _ (by decide) true
  have h₃ : Run (emit (ones (offset v) ++ [false, false])) b d 1 := emit_run b _
  have hd : d.count .scratch = 3 * i := by
    simp [d, b, a, s, withOutput, state, Store.addMarks]
  have h₄ := sweep_run d .scratch [.index] (by decide)
  rw [hd] at h₄
  have he : (d.set .scratch 0).addMarks [.index] (3 * i) =
      withOutput s (encodeFormula (pin i v)) := by
    apply Store.ext
    · rfl
    · simp only [d, b, a, s, withOutput, state, Store.addMarks, Store.rev_set, if_true,
        Bool.false_eq_true, if_false, List.nil_append, encode_pin, List.reverse_append,
        List.reverse_replicate, List.append_assoc]
      rw [← List.append_assoc (ones (offset v)) (ones (3 * i)),
        List.replicate_append_replicate, Nat.add_comm (offset v)]
    · funext r
      cases r <;> simp [d, b, a, s, withOutput, state, Store.addMarks]
  rw [he] at h₄
  exact Code.Runs.weaken (Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))) (by omega)

/-- Process a single pinned cell and advance its index. -/
private def writeAndAdvance (v : Option Bool) (isFramed : Bool) : BlockCode :=
  (writeUnit v).seq (mark ([.index, .index, .index] ++ if isFramed then [.framed] else []))

private theorem writeAndAdvance_run (raw out : Bits) (i f l : ℕ) (v : Option Bool)
    (isFramed : Bool) :
    Run (writeAndAdvance v isFramed) (state raw out i f l)
      (state raw ((encodeFormula (pin i v)).reverse ++ out) (i + 1)
        (f + if isFramed then 1 else 0) l) (12 * i + 5) := by
  have hw := writeUnit_run raw out i f l v
  have hm := mark_run (withOutput (state raw out i f l) (encodeFormula (pin i v)))
    ([.index, .index, .index] ++ if isFramed then [.framed] else [])
  have hs : (withOutput (state raw out i f l) (encodeFormula (pin i v))).addMarks
      ([.index, .index, .index] ++ if isFramed then [.framed] else []) 1 =
      state raw ((encodeFormula (pin i v)).reverse ++ out) (i + 1)
        (f + if isFramed then 1 else 0) l := by
    apply Store.ext
    · rfl
    · rfl
    · funext r
      cases isFramed <;> cases r <;> simp [withOutput, state, Store.addMarks] <;> omega
  rw [hs] at hm
  exact Code.Runs.weaken (Code.Runs.seq hw hm) (by omega)

private def framedCell (bit : Bool) : BlockCode := writeAndAdvance (some bit) true

private def framedPair : BlockCode :=
  (framedCell true).seq (.read .raw skip (framedCell false) (framedCell true))

private def framedLoop : BlockCode := .loop .raw true skip framedPair

/-- The marker and data bits of the instance, before its final false. -/
private def payload : Bits → Bits
  | [] => []
  | b :: x => true :: b :: payload x

private theorem frame_eq (x : Bits) : encodeBitsWithEnd x = payload x ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [encodeBitsWithEnd, payload, ih]

private theorem payload_length (x : Bits) : (payload x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [payload, ih]; omega

private abbrev framedSlots (bits : Bits) := bits.map (fun bit => some (some bit))
private abbrev framedBits (i : ℕ) (bits : Bits) :=
  encodeFormula (pinSlots i (framedSlots bits))

/-- Write adjacent parts of a framed word at their consecutive cell positions. -/
private theorem framedBits_append (i : ℕ) (a b : Bits) :
    framedBits i (a ++ b) = framedBits i a ++ framedBits (i + a.length) b := by
  simp only [framedBits, framedSlots, List.map_append, pinSlots_append, List.length_map,
    encode_append]

/-- A one-bit frame fragment writes one unit. -/
private theorem framedBits_single (i : ℕ) (b : Bool) :
    framedBits i [b] = encodeFormula (pin i (some b)) := by
  simp [framedBits, framedSlots, pinSlots]

private theorem framedPair_run (b : Bool) (raw out : Bits) (i f l : ℕ) :
    Run framedPair (state (b :: raw) out i f l)
      (state raw ((framedBits i [true, b]).reverse ++ out) (i + 2) (f + 2) l)
      (24 * i + 23) := by
  have h₁ := writeAndAdvance_run (b :: raw) out i f l (some true) true
  have hread (bit : Bool) :
      Run (.read .raw skip (framedCell false) (framedCell true))
        (state (bit :: raw) ((encodeFormula (pin i (some true))).reverse ++ out) (i + 1) (f + 1) l)
        (state raw ((framedBits i [true, bit]).reverse ++ out) (i + 2) (f + 2) l)
        (12 * (i + 1) + 5 + 1) := by
    have hr := writeAndAdvance_run raw ((encodeFormula (pin i (some true))).reverse ++ out)
      (i + 1) (f + 1) l (some bit) true
    have hbits : (framedBits i [true, bit]).reverse ++ out =
        (encodeFormula (pin (i + 1) (some bit))).reverse ++
          ((encodeFormula (pin i (some true))).reverse ++ out) := by
      have h := framedBits_append i [true] [bit]
      simp only [List.singleton_append, List.length_singleton, framedBits_single] at h
      rw [h, List.reverse_append, List.append_assoc]
    rw [hbits]
    cases bit
    · exact Code.Runs.readFalse rfl (by rw [state_raw]; exact hr)
    · exact Code.Runs.readTrue rfl (by rw [state_raw]; exact hr)
  refine Code.Runs.weaken (Code.Runs.seq h₁ (hread b)) ?_
  omega

/-- Parse the marker/data pairs, consuming exactly the first false marker at the end. -/
private theorem framedLoop_run (x raw out : Bits) (i f l cap : ℕ)
    (hi : i + 2 * x.length ≤ cap) :
    Run framedLoop (state (payload x ++ false :: raw) out i f l)
      (state raw ((framedBits i (payload x)).reverse ++ out)
        (i + 2 * x.length) (f + 2 * x.length) l)
      ((24 * cap + 24) * x.length + 1) := by
  induction x generalizing i f out with
  | nil =>
    have h := Code.Runs.loopStop (k := .raw) (f := (skip : BlockCode)) (a := framedPair)
      (s := (state (false :: raw) out i f l).stacks) (xs := raw) rfl
    rw [state_raw] at h
    exact h
  | cons b x ih =>
    let o := (framedBits i [true, b]).reverse ++ out
    have hpair := framedPair_run b (payload x ++ false :: raw) out i f l
    have hrec := ih o (i + 2) (f + 2) (by simp at hi; omega)
    have hstep : Run framedLoop (state (payload (b :: x) ++ false :: raw) out i f l)
        (state raw ((framedBits (i + 2) (payload x)).reverse ++ o)
          (i + 2 + 2 * x.length) (f + 2 + 2 * x.length) l)
        (24 * i + 23 + ((24 * cap + 24) * x.length + 1) + 1) := by
      exact Code.Runs.loopTrue rfl (by rw [state_raw]; exact hpair) hrec
    have hbits : (framedBits i (payload (b :: x))).reverse ++ out =
        (framedBits (i + 2) (payload x)).reverse ++ o := by
      change (framedBits i ([true, b] ++ payload x)).reverse ++ out = _
      rw [framedBits_append, List.reverse_append, List.append_assoc]
      rfl
    rw [hbits]
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    rw [show i + (2 * x.length + 2) = i + 2 + 2 * x.length by omega,
      show f + (2 * x.length + 2) = f + 2 + 2 * x.length by omega]
    exact Code.Runs.weaken hstep (by omega)

/-- Emit the framed instance itself, including its false terminator. -/
private theorem framed_run (x raw : Bits) (cap : ℕ) (hcap : 2 * x.length ≤ cap) :
    Run (framedLoop.seq (framedCell false))
      (state (encodeBitsWithEnd x ++ raw) [] 0 0 0)
      (state raw (framedBits 0 (encodeBitsWithEnd x)).reverse
        (encodeBitsWithEnd x).length (encodeBitsWithEnd x).length 0)
      ((24 * cap + 24) * x.length + (12 * (2 * x.length) + 6)) := by
  rw [frame_eq, List.append_assoc, List.singleton_append]
  have hloop := framedLoop_run x raw [] 0 0 0 cap (by simpa using hcap)
  have hstop := writeAndAdvance_run raw (framedBits 0 (payload x)).reverse
    (2 * x.length) (2 * x.length) 0 (some false) true
  simp only [Nat.zero_add, List.append_nil] at hloop
  have hr := Code.Runs.seq hloop hstop
  simp only [List.length_append, payload_length, List.length_singleton, framedBits_append,
    framedBits_single, Nat.zero_add, List.reverse_append]
  exact Code.Runs.weaken hr (by omega)


/-- Consume the unary row field and its separator. Row-zero pins are width-local. -/
private def skipRows : BlockCode := .loop .raw true skip skip

private theorem skipRows_run (r : ℕ) (raw out : Bits) (i f l : ℕ) :
    Run skipRows (state (ones r ++ false :: raw) out i f l)
      (state raw out i f l) (2 * r + 1) := by
  induction r with
  | zero =>
    have h := Code.Runs.loopStop (k := .raw) (a := skip) (f := skip) (xs := raw)
      (s := (state (false :: raw) out i f l).stacks) rfl
    rw [state_raw] at h
    exact h
  | succ r ih =>
    have hr : Run skip (state (ones r ++ false :: raw) out i f l)
        (state (ones r ++ false :: raw) out i f l) 1 := skip_run _
    have h := Code.Runs.loopTrue (k := .raw) (p := true) (f := skip)
      (s := (state (true :: (ones r ++ false :: raw)) out i f l).stacks) rfl
      (by rw [state_raw]; exact hr) ih
    exact Code.Runs.weaken h (by omega)

/-- Read the unary width field into the remaining-cell counter. -/
private theorem parseWidth_run (w : ℕ) (raw out : Bits) (i f : ℕ) :
    Run (parse .left) (state (ones w ++ false :: raw) out i f 0)
      (state raw out i f w) (2 * w + 1) := by
  have h := parse_run (state (ones w ++ false :: raw) out i f 0) .left w raw rfl
  convert h using 1
  apply Store.ext
  · rfl
  · rfl
  · funext r
    cases r <;> simp [state]

private def decrement : BlockCode := .read (.count .left) skip skip skip

private theorem decrement_run (raw out : Bits) (i f l : ℕ) :
    Run decrement (state raw out i f (l + 1)) (state raw out i f l) 2 := by
  have hs : (state raw out i f (l + 1)).set .left l = state raw out i f l := by
    apply Store.ext
    · rfl
    · rfl
    · funext r
      cases r <;> rfl
  exact read_succ rfl (by rw [hs]; exact skip_run _)

private def debitFramed : BlockCode := .loop (.count .framed) true skip decrement

/-- Debit one width mark for every framed instance cell. -/
private theorem debitFramed_run (raw out : Bits) (i f l : ℕ) :
    Run debitFramed (state raw out i f (l + f)) (state raw out i 0 l) (3 * f + 1) := by
  induction f with
  | zero =>
    exact Code.Runs.loopEnd (k := .count .framed) (p := true) (a := decrement) (f := skip)
      (s := (state raw out i 0 l).stacks) rfl
  | succ f ih =>
    let s := state raw out i (f + 1) (l + f + 1)
    have hs : s.set .framed f = state raw out i f (l + f + 1) := by
      apply Store.ext
      · rfl
      · rfl
      · funext r
        cases r <;> rfl
    have hdec := decrement_run raw out i f (l + f)
    have h := Code.Runs.loopTrue (p := true) (f := skip) (k := .count .framed)
      (s := s.stacks) (xs := ones f) rfl (by rw [set_stack_count, hs]; exact hdec) ih
    exact Code.Runs.weaken h (by omega)

private def skipCell : BlockCode := decrement.seq (mark [.index, .index, .index])

private theorem skipCell_run (raw out : Bits) (i l : ℕ) :
    Run skipCell (state raw out i 0 (l + 1)) (state raw out (i + 1) 0 l) 3 := by
  have hm := mark_run (state raw out i 0 l) [.index, .index, .index]
  have he : (state raw out i 0 l).addMarks [.index, .index, .index] 1 =
      state raw out (i + 1) 0 l := by
    apply Store.ext
    · rfl
    · rfl
    · funext r
      cases r <;> simp [state, Store.addMarks]
      omega
  rw [he] at hm
  exact Code.Runs.seq (decrement_run raw out i 0 l) hm

private def debitWitness : BlockCode := .loop .raw true skip skipCell

/-- Debit one more width mark per allowed witness bit, without emitting a unit. -/
private theorem debitWitness_run (out : Bits) (i b l : ℕ) :
    Run debitWitness (state (ones b) out i 0 (l + b))
      (state [] out (i + b) 0 l) (4 * b + 1) := by
  induction b generalizing i with
  | zero =>
    exact Code.Runs.loopEnd (k := .raw) (p := true) (a := skipCell) (f := skip)
      (s := (state [] out i 0 l).stacks) rfl
  | succ b ih =>
    have hd := skipCell_run (ones b) out i (l + b)
    have h := Code.Runs.loopTrue (p := true) (f := skip) (k := .raw)
      (s := (state (ones (b + 1)) out i 0 (l + b + 1)).stacks) (xs := ones b) rfl
      (by rw [state_raw]; exact hd) (ih (i + 1))
    rw [show i + (b + 1) = i + 1 + b by omega]
    exact Code.Runs.weaken h (by omega)

private def padCells : BlockCode := .loop (.count .left) true skip (writeAndAdvance none false)

private abbrev padBits (i l : ℕ) :=
  encodeFormula (pinSlots i (List.replicate l (some none)))

/-- Emit one empty-cell unit at each remaining location. -/
private theorem padCells_run (raw out : Bits) (i l cap : ℕ) (hcap : i + l ≤ cap) :
    Run padCells (state raw out i 0 l)
      (state raw ((padBits i l).reverse ++ out) (i + l) 0 0) ((12 * cap + 6) * l + 1) := by
  induction l generalizing i out with
  | zero =>
    exact Code.Runs.loopEnd (k := .count .left) (p := true) (a := writeAndAdvance none false)
      (f := skip) (s := (state raw out i 0 0).stacks) rfl
  | succ l ih =>
    let s := state raw out i 0 (l + 1)
    have hs : s.set .left l = state raw out i 0 l := by
      apply Store.ext
      · rfl
      · rfl
      · funext r
        cases r <;> rfl
    let o := (encodeFormula (pin i none)).reverse ++ out
    have hrec := ih o (i + 1) (by omega)
    have hd := writeAndAdvance_run raw out i 0 l none false
    have h := Code.Runs.loopTrue (p := true) (f := skip) (k := .count .left)
      (s := s.stacks) (xs := ones l) rfl (by rw [set_stack_count, hs]; exact hd) hrec
    have ho : (padBits i (l + 1)).reverse ++ out = (padBits (i + 1) l).reverse ++ o := by
      simp [padBits, List.replicate_succ, pinSlots, encode_append, List.reverse_append, o,
        List.append_assoc]
    rw [ho, show i + (l + 1) = i + 1 + l by omega]
    exact Code.Runs.weaken h (by rw [Nat.mul_succ]; omega)
/-- Clear the index and reverse the completed clause stream onto the output stack. -/
private def finish : BlockCode := (sweep .index []).seq drain

private theorem finish_run (out : Bits) (i : ℕ) :
    Run finish (state [] out i 0 0) (state out.reverse [] 0 0 0)
      (6 * i + 2 * out.length + 2) := by
  have hc := clear_run (state [] out i 0 0) .index
  have hs : (state [] out i 0 0).set .index 0 = state [] out 0 0 0 := by
    apply Store.ext
    · rfl
    · rfl
    · funext r
      cases r <;> rfl
  rw [hs] at hc
  have hd := drain_run (state [] out 0 0 0)
  have he : ({state [] out 0 0 0 with raw := out.reverse ++ [], rev := []} : S) =
      state out.reverse [] 0 0 0 := by simp [state]
  change Run drain (state [] out 0 0 0)
    ({state [] out 0 0 0 with raw := out.reverse ++ [], rev := []}) (2 * out.length + 1) at hd
  rw [he] at hd
  exact Code.Runs.weaken (Code.Runs.seq hc hd) (by simp [state]; omega)

/-- Every cell contributes at most one unit with an index bounded by three times the width. -/
private theorem slots_size (i cap : ℕ) (cells : List (Option (Option Bool)))
    (hcap : i + cells.length ≤ cap) :
    (encodeFormula (pinSlots i cells)).length ≤ cells.length * (3 * cap + 6) := by
  induction cells generalizing i with
  | nil => simp [pinSlots, encodeFormula]
  | cons v cells ih =>
    have ht := ih (i + 1) (by simp at hcap; omega)
    cases v with
    | none =>
      change _ ≤ (cells.length + 1) * (3 * cap + 6)
      rw [Nat.add_mul, Nat.one_mul]
      exact ht.trans (Nat.le_add_right ..)
    | some v =>
      have hv := pin_length i v
      simp only [pinSlots, encode_append, List.length_append, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      change i + (cells.length + 1) ≤ cap at hcap
      omega

/-- Input domain for the initial writer. The parameter stage always provides enough width. -/
structure Input where
  instanceBits : Bits
  steps : ℕ
  width : ℕ
  witness : ℕ
  room : (encodeBitsWithEnd instanceBits).length + witness ≤ width

/-- Use the exact byte-for-byte framing of the parameter machine. -/
def encodeInput (x : Input) : Bits :=
  encodeDimensions x.instanceBits (x.steps + 1) x.width x.witness

/-- The initial pin stream for a valid encoded input. -/
def output (x : Input) : Bits := pinsBits x.instanceBits x.width x.witness

private def code : BlockCode :=
  (framedLoop.seq (framedCell false)).seq <|
    skipRows.seq <| (parse .left).seq <|
      debitFramed.seq <| debitWitness.seq <| padCells.seq finish

open Polynomial in
/-- The bound counts compiled TM2 transitions, including the halt. -/
noncomputable def pinTime : Polynomial ℕ := 100 * (X + 1) ^ 2

/-- The simultaneous stack invariants give a quadratic runtime and a clean halt state. -/
private theorem code_run (d : Input) :
    Run code (state (encodeInput d) [] 0 0 0) (state (output d) [] 0 0 0)
      (pinTime.eval (encodeInput d).length - 1) := by
  obtain ⟨x, n, w, b, room⟩ := d
  let f := (encodeBitsWithEnd x).length
  let k := w - f - b
  let fields := ones (n + 1) ++ false :: (ones w ++ false :: ones b)
  let out := (framedBits 0 (encodeBitsWithEnd x)).reverse
  let total := (pinsBits x w b).reverse
  let L := (encodeInput ⟨x, n, w, b, room⟩).length
  have hf : f = 2 * x.length + 1 := CookLevinParameters.prefix_length x
  have hw : w = k + b + f := by dsimp [k]; change f + b ≤ w at room; omega
  have hsize : (slots x w b).length = w := by
    simp only [slots, List.length_append, List.length_map, List.length_replicate]
    change f + b + k = w
    omega
  have htotal : (padBits (f + b) k).reverse ++ out = total := by
    simp only [total, pinsBits, slots, pinSlots_append, pinSlots_free,
      List.append_nil, List.length_append, List.length_map, List.length_replicate,
      Nat.zero_add, encode_append, List.reverse_append, out]
    rfl
  have hcap : 2 * x.length ≤ w := by omega
  have hstart : encodeInput ⟨x, n, w, b, room⟩ = encodeBitsWithEnd x ++ fields := by
    simp [encodeInput, encodeDimensions, fields, List.append_assoc]
  have ha := framed_run x fields w hcap
  have hr := skipRows_run (n + 1) (ones w ++ false :: ones b) out f f 0
  have hwidth := parseWidth_run w (ones b) out f f
  have hfr := debitFramed_run (ones b) out f f (k + b)
  have hwi := debitWitness_run out f b k
  have hp := padCells_run [] out (f + b) k w (by omega)
  have hfinish := finish_run total w
  rw [← hw] at hfr
  rw [htotal, show f + b + k = w by omega] at hp
  have hy : total.reverse = output ⟨x, n, w, b, room⟩ := List.reverse_reverse _
  rw [hy] at hfinish
  rw [hstart]
  refine Code.Runs.weaken
    (Code.Runs.seq ha (Code.Runs.seq hr (Code.Runs.seq hwidth
      (Code.Runs.seq hfr (Code.Runs.seq hwi (Code.Runs.seq hp hfinish)))))) ?_
  have hL : L = 2 * x.length + 3 + (n + 1) + w + b :=
    CookLevinParameters.encodeDimensions_length x (n + 1) w b
  have hb : (24 * w + 24) * x.length ≤ (24 * L + 24) * L :=
    Nat.mul_le_mul (by omega) (by omega)
  have hk : (12 * w + 6) * k ≤ (12 * L + 6) * L :=
    Nat.mul_le_mul (by omega) (by omega)
  have ho : total.length ≤ L * (3 * L + 6) := by
    have h := slots_size 0 w (slots x w b) (by simp [hsize])
    rw [hsize] at h
    simpa only [total, List.length_reverse, pinsBits] using
      h.trans (Nat.mul_le_mul (by omega) (by omega))
  rw [← hstart]
  simp only [pinTime, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  have hwL : w ≤ L := by omega
  have hxL : x.length ≤ L := by omega
  have hnL : n + 1 ≤ L := by omega
  have hfL : f ≤ L := by omega
  have hcapL : b ≤ L := by omega
  apply Nat.le_sub_one_of_lt
  change _ < 100 * (L + 1) ^ 2
  nlinarith only [hb, hk, ho, hwL, hxL, hnL, hfL, hcapL]

/-- The abstract block compiles to a finite TM2 with Boolean input and output. -/
noncomputable abbrev machine : FinTM2 := Code.machine code (.raw : Key Register)

private theorem state_io (x : Bits) : (state x [] 0 0 0).stacks = Code.io .raw x := by
  funext k
  cases k with
  | raw => rfl
  | rev => rfl
  | count r => cases r <;> rfl

/-- A run on a valid parameter word halts with the exact concrete pin bit stream. -/
noncomputable def run_input (d : Input) :
    TM2OutputsInTime machine (encodeInput d) (some (output d))
      (pinTime.eval (encodeInput d).length) := by
  have hr := code_run d
  change Code.Runs code _ _ _ at hr
  rw [state_io, state_io] at hr
  have run := Code.Runs.outputs hr
  have positive : 0 < pinTime.eval (encodeInput d).length := by
    simp only [pinTime, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    positivity
  rw [Nat.sub_add_cancel positive] at run
  exact run.some

/-- The machine packaged in Mathlib's polynomial-time format. -/
noncomputable def pinsMachine : TM2ComputableInPolyTime encodeInput id output where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := pinTime
  outputsFun d := by
    change TM2OutputsInTime machine (List.map id (encodeInput d))
      (some (List.map id (output d))) (pinTime.eval (encodeInput d).length)
    erw [List.map_id, List.map_id]
    exact run_input d

/-- Cook–Levin parameters satisfy the writer's room condition. -/
noncomputable def parameters (p b : Polynomial ℕ) (B : ℕ) (x : Bits) : Input where
  instanceBits := x
  steps := (stepLimit p b).eval x.length
  width := (stackWidth p b B).eval x.length
  witness := b.eval x.length
  room := by
    simp [CookLevinParameters.stackWidth, CookLevinParameters.inputCap,
      CookLevinParameters.prefix_length, Polynomial.eval_add]

/-- Connect the writer to the literal word produced by the parameter stage. -/
theorem encodeInput_parameters (p b : Polynomial ℕ) (B : ℕ) (x : Bits) :
    encodeInput (parameters p b B x) = parameterWord p b B x := by
  simp [encodeInput, parameters, parameterWord, rowCount]

/-- The exact parameter word is sufficient to run the writer at its quadratic bound. -/
noncomputable def run_parameterWord (p b : Polynomial ℕ) (B : ℕ) (x : Bits) :
    TM2OutputsInTime machine (parameterWord p b B x) (some (output (parameters p b B x)))
      (pinTime.eval (parameterWord p b B x).length) := by
  simpa only [encodeInput_parameters] using run_input (parameters p b B x)

/-- The emitted bits and the ordered decoding equality hold at the verifier's exact parameters. -/
theorem run_exact_initial_pins {R : Bits × Bits → Bool}
    (M : TM2ComputableInPolyTime encodeBitPair encodeBool R) (b : Polynomial ℕ) (x : Bits) :
    let B := TM2Multistack.machineBudget M.tm
    let d := parameters M.time b B x
    let word := parameterWord M.time b B x
    Nonempty (TM2OutputsInTime machine word (some (output d)) (pinTime.eval word.length)) ∧
      (pinSlots 0 (slots x d.width d.witness)).map
        (List.map fun l => (decodeAtom M d.steps d.width l.index, l.polarity)) =
        originalPins M d.steps d.width x d.witness := by
  exact ⟨⟨run_parameterWord _ _ _ _⟩, pinSlots_eq_original M _ _ _ _ (parameters _ _ _ x).room⟩

#print axioms pinsMachine
#print axioms run_parameterWord
#print axioms run_exact_initial_pins

end OMA.S_opg_p_vs_np.InitialEmitter

