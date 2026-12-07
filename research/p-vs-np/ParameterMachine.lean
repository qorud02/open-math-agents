import Dimensions
import Unary

/-!
# Polynomial-time TM2 for the Cook–Levin parameters

AI agents by Baris Ari

A scan counts the raw instance and writes its canonical framing in reverse. Three
invocations of the existing Horner program share the saved length. Each accumulator
is consumed while emitting a unary field. The last pass reverses the completed word
onto the output stack, leaving all other stacks empty.
-/

namespace OMA.S_opg_p_vs_np.CookLevinParameters

open Computability Turing StateTransition Function LengthGate LengthGate.Code LengthGate.Unary
open Polynomial (X)

noncomputable section

private abbrev K := Key Bool
private abbrev raw : K := .inr false
private abbrev rev : K := .inr true
private abbrev ones (n : ℕ) := List.replicate n true

/-- The two stacks reserved for the input and the reversed output. -/
@[simp] private def buffers (input saved : List Bool) : Bool → List Bool
  | false => input
  | true => saved

@[simp] private theorem updateInput (x y z : List Bool) :
    update (buffers x y) false z = buffers z y := by
  funext k
  cases k <;> rfl

@[simp] private theorem updateSaved (x y z : List Bool) :
    update (buffers x y) true z = buffers x z := by
  funext k
  cases k <;> rfl

/-- Two bit streams and the first two Horner counters. The scratch counters are empty. -/
private abbrev contents (input saved : List Bool) (n v : ℕ) : Stacks K :=
  store (buffers input saved) n v 0 0

@[simp] private theorem readRaw (x y : List Bool) (n v : ℕ) :
    contents x y n v raw = x := rfl

@[simp] private theorem readRev (x y : List Bool) (n v : ℕ) :
    contents x y n v rev = y := rfl

@[simp] private theorem writeRaw (x y z : List Bool) (n v : ℕ) :
    update (contents x y n v) raw z = contents z y n v := by
  rw [writeFrame, updateInput]

@[simp] private theorem writeRev (x y z : List Bool) (n v : ℕ) :
    update (contents x y n v) rev z = contents x z n v := by
  rw [writeFrame, updateSaved]

/-- Read each raw bit, increment the length and save the framed bit pair in reverse. -/
private def scan : Code K :=
  .loop raw (.atom fun exit => .pop raw (fun _ b => b)
    (.push rev (fun _ => true) (.push rev (fun b => b.getD false)
      (.push (counter 0) (fun _ => false) (.load (fun _ => none) (.goto (fun _ => exit)))))))

/-- Write one separator on the reversed output stream. -/
private def separator : Code K :=
  .atom fun exit => .push rev (fun _ => false) (.goto (fun _ => exit))

/-- Convert the accumulator's false ticks into a unary output field of true bits. -/
private def emit : Code K :=
  .loop (counter 1) (.atom fun exit => .pop (counter 1) (fun _ _ => none)
    (.push rev (fun _ => true) (.goto (fun _ => exit))))

private abbrev field (cs : List ℕ) : Code K := (horner cs).seq emit

variable {Λ : Type} {m : Λ → Stmt K Λ}

/-- The raw scan leaves the instance framing in reverse, with the terminator still to write. -/
private def runScan {f : scan.Label → Λ} {exit : Λ} (h : scan.Embedded m f exit)
    (x saved : List Bool) (n : ℕ) :
    Run m (f scan.entry) exit (contents x saved n 0)
      (contents [] ((x.flatMap fun b => [true, b]).reverse ++ saved) (n + x.length) 0)
      (2 * x.length + 1) := by
  induction x generalizing saved n with
  | nil => exact stop h rfl
  | cons b x ih =>
    have label := body h ()
    change m (f (some ())) = _ at label
    simp only [compile] at label
    have step : Run m (f (some ())) (f none) (contents (b :: x) saved n 0)
        (contents x (b :: true :: saved) (n + 1) 0) 1 := by
      apply single
      simp [cfg, label]
    simp only [List.length_cons]
    rw [show n + (x.length + 1) = (n + 1) + x.length by omega]
    change Run m (f none) exit _ _ _
    simpa [List.flatMap_cons, List.reverse_append, List.append_assoc] using
      widen (more h (by simp) step (ih (b :: true :: saved) (n + 1)))
        (show 1 + (2 * x.length + 1) + 1 ≤ 2 * (b :: x).length + 1 by simp; omega)

/-- A canonical frame ends with one false after the bit pairs. -/
private theorem frame_eq (x : List Bool) :
    encodeBitsWithEnd x = (x.flatMap fun b => [true, b]) ++ [false] := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [encodeBitsWithEnd, ih]

/-- A separator prepends false to the reversed output in one step. -/
private def runSeparator {f : separator.Label → Λ} {exit : Λ}
    (h : separator.Embedded m f exit) (saved : List Bool) (n : ℕ) :
    Run m (f separator.entry) exit (contents [] saved n 0)
      (contents [] (false :: saved) n 0) 1 := by
  have label := h ()
  simp only [separator, compile] at label
  apply single
  simp [cfg, separator, label]

/-- Emitting an accumulator restores it to zero and preserves the input length. -/
private def runEmit {f : emit.Label → Λ} {exit : Λ} (h : emit.Embedded m f exit)
    (saved : List Bool) (n v : ℕ) :
    Run m (f emit.entry) exit (contents [] saved n v) (contents [] (ones v ++ saved) n 0)
      (2 * v + 1) := by
  induction v generalizing saved with
  | zero => exact stop h rfl
  | succ v ih =>
    have label := body h ()
    change m (f (some ())) = _ at label
    simp only [compile] at label
    have step : Run m (f (some ())) (f none) (contents [] saved n (v + 1))
        (contents [] (true :: saved) n v) 1 := by
      apply single
      simp [cfg, label]
    rw [show ones (v + 1) ++ saved = ones v ++ true :: saved by
      change List.replicate (v + 1) true ++ saved = List.replicate v true ++ true :: saved
      rw [List.replicate_add v 1 true, List.append_assoc]
      rfl]
    exact widen (more h (by simp) step (ih (true :: saved))) (by omega)

/-- Evaluate a fixed polynomial at the saved length and append its unary field. -/
private def runField (cs : List ℕ) {f : (field cs).Label → Λ} {exit : Λ}
    (h : (field cs).Embedded m f exit) (saved : List Bool) (n : ℕ) :
    Run m (f (field cs).entry) exit (contents [] saved n 0)
      (contents [] (ones ((ofCoeffs cs).eval n) ++ saved) n 0)
      ((hornerTime cs).eval n + (2 * (ofCoeffs cs).eval n + 1)) :=
  join (runHorner cs (first h) (buffers [] saved) n)
    (runEmit (next h) saved n ((ofCoeffs cs).eval n))

/-- Clear the preserved length and put the finished word in forward order on the raw stack. -/
private abbrev finish : Code K := (drain (counter 0)).seq (transfer rev raw)

/-- The last pass clears all scratch stacks and returns the assembled bitstring. -/
private def runFinish {f : finish.Label → Λ} {exit : Λ} (h : finish.Embedded m f exit)
    (out : List Bool) (n : ℕ) :
    Run m (f finish.entry) exit (contents [] out.reverse n 0) (contents out [] 0 0)
      ((2 * n + 1) + (2 * out.length + 1)) := by
  have clear := runDrain (counter 0) (first h) (contents [] out.reverse n 0) (ticks n) rfl
  change Run m _ _ _ (update (contents [] out.reverse n 0) (counter 0) (ticks 0)) _ at clear
  have restore := runTransfer rev raw (by decide) (next h)
    (contents [] out.reverse 0 0) out.reverse rfl
  simp only [contents, write0, List.length_replicate] at clear
  simp only [writeRev, writeRaw, readRaw, List.reverse_reverse, List.append_nil,
    List.length_reverse] at restore
  exact join clear restore

/-- Scan and emit the three fields, then put the complete word on the output stack. -/
private def program (rs ws bs : List ℕ) : Code K :=
  scan.seq (separator.seq ((field rs).seq (separator.seq ((field ws).seq
    (separator.seq ((field bs).seq finish))))))

/-- Runtime of the reusable three-field program, including its final halt. -/
private def programTime (rs ws bs : List ℕ) : Polynomial ℕ :=
  hornerTime rs + hornerTime ws + hornerTime bs +
    4 * (ofCoeffs rs + ofCoeffs ws + ofCoeffs bs) + 8 * X + 16

/-- A polynomial time certificate for the structured program boundary before the final halt. -/
private def runProgram (rs ws bs : List ℕ) {f : (program rs ws bs).Label → Λ} {exit : Λ}
    (h : (program rs ws bs).Embedded m f exit) (x : List Bool) :
    let r := (ofCoeffs rs).eval x.length
    let w := (ofCoeffs ws).eval x.length
    let b := (ofCoeffs bs).eval x.length
    let out := encodeDimensions x r w b
    Run m (f (program rs ws bs).entry) exit (contents x [] 0 0) (contents out [] 0 0)
      ((programTime rs ws bs).eval x.length - 1) := by
  dsimp only
  let n := x.length
  let r := (ofCoeffs rs).eval n
  let w := (ofCoeffs ws).eval n
  let b := (ofCoeffs bs).eval n
  let frame := (encodeBitsWithEnd x).reverse
  let out := encodeDimensions x r w b
  have scanned := runScan (first h) x [] 0
  simp only [List.append_nil, Nat.zero_add] at scanned
  have framed := runSeparator (first (next h)) (x.flatMap fun a => [true, a]).reverse n
  rw [show false :: (x.flatMap fun a => [true, a]).reverse = frame by
    simp [frame, frame_eq, List.reverse_append]] at framed
  have rowRun := runField rs (first (next (next h))) frame n
  have rowSep := runSeparator (first (next (next (next h)))) (ones r ++ frame) n
  have widthRun := runField ws (first (next (next (next (next h)))))
    (false :: (ones r ++ frame)) n
  have widthSep := runSeparator (first (next (next (next (next (next h))))))
    (ones w ++ false :: (ones r ++ frame)) n
  have witnessRun := runField bs (first (next (next (next (next (next (next h)))))))
    (false :: (ones w ++ false :: (ones r ++ frame))) n
  have outputRun := runFinish (next (next (next (next (next (next (next h))))))) out n
  have reversed : out.reverse = ones b ++ false :: (ones w ++ false :: (ones r ++ frame)) := by
    simp [out, frame, encodeDimensions, List.reverse_append, List.append_assoc]
  rw [reversed] at outputRun
  refine widen (join scanned (join framed (join rowRun (join rowSep
    (join widthRun (join widthSep (join witnessRun outputRun))))))) ?_
  rw [show out.length = 2 * n + 3 + r + w + b from encodeDimensions_length x r w b]
  simp [programTime, n, r, w, b]
  omega

private abbrev Label (rs ws bs : List ℕ) := Option (program rs ws bs).Label

/-- A finite Boolean-stack machine obtained by compiling the Horner and output stages. -/
private abbrev machine (rs ws bs : List ℕ) : FinTM2 where
  K := K
  k₀ := raw
  k₁ := raw
  Γ _ := Bool
  Λ := Label rs ws bs
  main := some (program rs ws bs).entry
  ΛFin :=
    letI := (program rs ws bs).labelFintype
    inferInstanceAs (Fintype (Label rs ws bs))
  σ := Local
  initialState := none
  m
    | some l => (program rs ws bs).compile some none l
    | none => .halt

/-- The evaluator starts with only the input stack populated. -/
private theorem boot (rs ws bs : List ℕ) (x : List Bool) :
    initList (machine rs ws bs) x = cfg (machine rs ws bs).main (contents x [] 0 0) := by
  have hStacks : (initList (machine rs ws bs) x).stk = contents x [] 0 0 := by
    funext k
    cases k with
    | inl k => fin_cases k <;> rfl
    | inr k => cases k <;> rfl
  exact congrArg (cfg (machine rs ws bs).main) hStacks

/-- The last instruction halts with just the exact output stack populated. -/
private theorem halt (rs ws bs : List ℕ) (out : List Bool) :
    (machine rs ws bs).step (cfg none (contents out [] 0 0)) =
      some (haltList (machine rs ws bs) out) := by
  change some (⟨none, none, contents out [] 0 0⟩ : (machine rs ws bs).Cfg) = _
  congr 2
  funext k
  cases k with
  | inl k => fin_cases k <;> rfl
  | inr k => cases k <;> rfl

/-- Exact encoded output on raw input with three fixed coefficient lists. -/
private def runCoeffs (rs ws bs : List ℕ) (x : List Bool) :
    TM2OutputsInTime (machine rs ws bs) x
      (some (encodeDimensions x ((ofCoeffs rs).eval x.length) ((ofCoeffs ws).eval x.length)
        ((ofCoeffs bs).eval x.length))) ((programTime rs ws bs).eval x.length) := by
  change EvalsToInTime _ _ (some _) _
  rw [boot]
  let n := x.length
  let out := encodeDimensions x ((ofCoeffs rs).eval n) ((ofCoeffs ws).eval n) ((ofCoeffs bs).eval n)
  have front := runProgram (m := (machine rs ws bs).m) rs ws bs (f := some) (exit := none)
    (fun _ => rfl) x
  have last := prepend (halt rs ws bs out) (EvalsToInTime.refl _ _)
  exact widen (EvalsToInTime.trans _ _ _ _ _ _ front last) (by simp [programTime]; omega)

private abbrev polynomialCoeffs (p : Polynomial ℕ) := coeffs (p.natDegree + 1) p

/-- The finite machine specialised to three arbitrary natural-coefficient polynomials. -/
abbrev polynomialMachine (r w b : Polynomial ℕ) : FinTM2 :=
  machine (polynomialCoeffs r) (polynomialCoeffs w) (polynomialCoeffs b)

/-- The explicit TM2 runtime polynomial, evaluated at the raw input length. -/
def runtime (r w b : Polynomial ℕ) : Polynomial ℕ :=
  programTime (polynomialCoeffs r) (polynomialCoeffs w) (polynomialCoeffs b)

/-- The finite TM2 emits the canonical prefix and three exact unary polynomial values. -/
def run_polynomials (r w b : Polynomial ℕ) (x : List Bool) :
    TM2OutputsInTime (polynomialMachine r w b) x
      (some (encodeDimensions x (r.eval x.length) (w.eval x.length) (b.eval x.length)))
      ((runtime r w b).eval x.length) := by
  simpa only [runtime, ofCoeffs_all] using
    runCoeffs (polynomialCoeffs r) (polynomialCoeffs w) (polynomialCoeffs b) x

/-- The TM2 producing the exact three Cook–Levin parameters. -/
abbrev parameterMachine (p b : Polynomial ℕ) (B : ℕ) : FinTM2 :=
  polynomialMachine (rowCount p b) (stackWidth p b B) b

/-- The selected parameter machine has the exact bitstring output within polynomial time. -/
def run_parameters (p b : Polynomial ℕ) (B : ℕ) (x : List Bool) :
    TM2OutputsInTime (parameterMachine p b B) x (some (parameterWord p b B x))
      ((runtime (rowCount p b) (stackWidth p b B) b).eval x.length) :=
  run_polynomials (rowCount p b) (stackWidth p b B) b x

/-- The first reduction stage for the canonical verifier as a Mathlib polynomial-time map. -/
def computes {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime encodeBitPair encodeBool R) (b : Polynomial ℕ) :
    TM2ComputableInPolyTime id id (parameterWord M.time b (TM2Multistack.machineBudget M.tm)) where
  tm := parameterMachine M.time b (TM2Multistack.machineBudget M.tm)
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := runtime (rowCount M.time b) (stackWidth M.time b (TM2Multistack.machineBudget M.tm)) b
  outputsFun x := by simpa using run_parameters M.time b (TM2Multistack.machineBudget M.tm) x

/-- With empty input and zero polynomials, both row count and width are one. -/
def run_empty_zero (B : ℕ) :
    TM2OutputsInTime (parameterMachine 0 0 B) [] (some [false, true, false, true, false])
      ((runtime (rowCount 0 0) (stackWidth 0 0 B) 0).eval 0) := by
  have output := run_parameters 0 0 B []
  rw [parameterWord_zero, encodeBitsWithEnd] at output
  exact output

#print axioms run_polynomials
#print axioms run_parameters
#print axioms computes
#print axioms run_empty_zero

end
end OMA.S_opg_p_vs_np.CookLevinParameters
