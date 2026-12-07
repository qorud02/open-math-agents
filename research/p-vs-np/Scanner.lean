import Unary
import WitnessNormalForm

/-!
# Streaming the canonical pair into unary length counters

AI agents by Baris Ari

The scanner copies the pair in reverse, counts the instance and both witness lengths,
and records a defect for an absent terminator or each true bit after the terminator.
-/

namespace OMA.S_opg_p_vs_np.LengthGate.Scanner

open Function Turing StateTransition Code Unary WitnessNormalForm

abbrev Frame := Fin 7
abbrev raw : Frame := 0
abbrev saved : Frame := 1
abbrev outer : Frame := 2
abbrev decoded : Frame := 3
abbrev defects : Frame := 4
abbrev upperExcess : Frame := 5
abbrev exactExcess : Frame := 6

/-- The frame holds the input, its reversed copy, and five unary counters. -/
def frame (input rev : List Bool) (w c bad upper exactSlack : ℕ) : Stacks Frame
  | k => match k.val with
    | 0 => input
    | 1 => rev
    | 2 => ticks w
    | 3 => ticks c
    | 4 => ticks bad
    | 5 => ticks upper
    | _ => ticks exactSlack

@[simp] theorem read_raw (x r : List Bool) (w c b u e : ℕ) : frame x r w c b u e raw = x :=
  rfl
@[simp] theorem read_saved (x r : List Bool) (w c b u e : ℕ) : frame x r w c b u e saved = r :=
  rfl
@[simp] theorem read_outer (x r : List Bool) (w c b u e : ℕ) :
    frame x r w c b u e outer = ticks w := rfl
@[simp] theorem read_decoded (x r : List Bool) (w c b u e : ℕ) :
    frame x r w c b u e decoded = ticks c := rfl
@[simp] theorem read_defects (x r : List Bool) (w c b u e : ℕ) :
    frame x r w c b u e defects = ticks b := rfl
@[simp] theorem read_upperExcess (x r : List Bool) (w c b u e : ℕ) :
    frame x r w c b u e upperExcess = ticks u := rfl
@[simp] theorem read_exactExcess (x r : List Bool) (w c b u e : ℕ) :
    frame x r w c b u e exactExcess = ticks e := rfl

@[simp] theorem write_raw (x r y : List Bool) (w c b u e : ℕ) :
    update (frame x r w c b u e) raw y = frame y r w c b u e := by
  funext k; fin_cases k <;> rfl
@[simp] theorem write_saved (x r y : List Bool) (w c b u e : ℕ) :
    update (frame x r w c b u e) saved y = frame x y w c b u e := by
  funext k; fin_cases k <;> rfl
@[simp] theorem write_outer (x r : List Bool) (w c b u e t : ℕ) :
    update (frame x r w c b u e) outer (ticks t) = frame x r t c b u e := by
  funext k; fin_cases k <;> rfl
@[simp] theorem write_decoded (x r : List Bool) (w c b u e t : ℕ) :
    update (frame x r w c b u e) decoded (ticks t) = frame x r w t b u e := by
  funext k; fin_cases k <;> rfl
@[simp] theorem write_defects (x r : List Bool) (w c b u e t : ℕ) :
    update (frame x r w c b u e) defects (ticks t) = frame x r w c t u e := by
  funext k; fin_cases k <;> rfl
@[simp] theorem write_first_defect (x r : List Bool) (w c u e : ℕ) :
    update (frame x r w c 0 u e) defects [false] = frame x r w c 1 u e :=
  write_defects x r w c 0 u e 1
@[simp] theorem write_upperExcess (x r : List Bool) (w c b u e t : ℕ) :
    update (frame x r w c b u e) upperExcess (ticks t) = frame x r w c b t e := by
  funext k; fin_cases k <;> rfl
@[simp] theorem write_exactExcess (x r : List Bool) (w c b u e t : ℕ) :
    update (frame x r w c b u e) exactExcess (ticks t) = frame x r w c b u t := by
  funext k; fin_cases k <;> rfl

/-- Count true bits in the padding suffix. -/
def paddingDefects : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + paddingDefects bs

/-- Count nonzero padding bits, or one defect if the terminator is missing. -/
def witnessDefects : List Bool → ℕ
  | true :: _ :: tail => witnessDefects tail
  | false :: tail => paddingDefects tail
  | _ => 1

/-- False padding after the explicit marker never incurs a defect. -/
theorem witnessDefects_padWitness (size : ℕ) (w : List Bool) :
    witnessDefects (padWitness size w) = 0 := by
  have zeros : ∀ n, paddingDefects (ticks n) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← consTicks]
      simpa [paddingDefects] using ih
  have aux : ∀ (w : List Bool) (n : ℕ),
      witnessDefects (encodeBitsWithEnd w ++ ticks n) = 0 := by
    intro w
    induction w with
    | nil => exact zeros
    | cons b bs ih => simpa [encodeBitsWithEnd, witnessDefects] using ih
  exact aux _ _

/-- The scanner's three instruction locations. -/
inductive Phase
  | instanceBits | witnessBits | paddingBits
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.instanceBits, .witnessBits, .paddingBits}
  complete p := by cases p <;> simp

variable {Λ : Type}

private abbrev Action (Λ : Type) := Stmt (Key Frame) Λ
private abbrev goto (l : Λ) : Action Λ := .goto (fun _ => l)
private abbrev reset (q : Action Λ) : Action Λ := .load (fun _ => none) q
private abbrev popRaw (q : Action Λ) : Action Λ := .pop (.inr raw) (fun _ b => b) q
private abbrev stashBit (b : Local → Bool) (q : Action Λ) : Action Λ := .push (.inr saved) b q
private abbrev tick (k : Frame) (q : Action Λ) : Action Λ := .push (.inr k) (fun _ => false) q

/-- An instance bit, a witness marker-bit pair, or a padding bit per transition. -/
def scan (atLabel : Phase → Λ) (exit : Λ) : Phase → Action Λ
  | .instanceBits => popRaw (.branch (fun b => b.getD false)
      (stashBit (fun _ => true) (popRaw (stashBit (fun b => b.getD false)
        (.push (counter 0) (fun _ => false) (reset (goto (atLabel .instanceBits)))))))
      (stashBit (fun _ => false) (reset (goto (atLabel .witnessBits)))))
  | .witnessBits => popRaw (.branch Option.isSome
      (tick outer (.branch (fun b => b.getD false)
        (stashBit (fun _ => true) (popRaw (.branch Option.isSome
          (stashBit (fun b => b.getD false) (tick outer (tick decoded
            (reset (goto (atLabel .witnessBits))))))
          (tick defects (goto exit)))))
        (stashBit (fun _ => false) (reset (goto (atLabel .paddingBits))))))
      (tick defects (goto exit)))
  | .paddingBits => popRaw (.branch Option.isSome
      (stashBit (fun b => b.getD false) (tick outer (.branch (fun b => b.getD false)
        (tick defects (reset (goto (atLabel .paddingBits))))
        (reset (goto (atLabel .paddingBits))))))
      (goto exit))

variable {m : Λ → Action Λ} {f : Phase → Λ} {exit : Λ}

private abbrev Scans (m : Λ → Action Λ) (f : Phase → Λ) (exit : Λ) : Prop :=
  ∀ l, m (f l) = scan f exit l

private abbrev contents (input rev : List Bool) (n w c b : ℕ) :=
  store (frame input rev w c b 0 0) n 0 0 0

/-- Scan the canonical instance ending at the first witness symbol. -/
private def runInstance (h : Scans m f exit) (x z rev : List Bool) (n : ℕ) :
    Run m (f .instanceBits) (f .witnessBits)
      (contents (encodeBitsWithEnd x ++ z) rev n 0 0 0)
      (contents z ((encodeBitsWithEnd x).reverse ++ rev) (n + x.length) 0 0 0)
      (x.length + 1) := by
  induction x generalizing n rev with
  | nil =>
    apply single
    simp [cfg, h .instanceBits, scan, encodeBitsWithEnd]
  | cons b x ih =>
    have step : TM2.step m (cfg (f .instanceBits)
        (contents (encodeBitsWithEnd (b :: x) ++ z) rev n 0 0 0)) =
        some (cfg (f .instanceBits)
          (contents (encodeBitsWithEnd x ++ z) (b :: true :: rev) (n + 1) 0 0 0)) := by
      simp [cfg, h .instanceBits, scan, encodeBitsWithEnd]
    simpa [encodeBitsWithEnd, List.reverse_cons, List.append_assoc,
      Nat.add_comm 1 x.length, Nat.add_assoc] using prepend step (ih _ _)

/-- Read every trailing bit, recording any nonzero padding. -/
private def runPadding (h : Scans m f exit) (z rev : List Bool) (n w c bad : ℕ) :
    Run m (f .paddingBits) exit (contents z rev n w c bad)
      (contents [] (z.reverse ++ rev) n (w + z.length) c (bad + paddingDefects z))
      (z.length + 1) := by
  induction z generalizing rev w bad with
  | nil =>
    apply single
    simp [cfg, h .paddingBits, scan, paddingDefects]
  | cons b z ih =>
    have step : TM2.step m (cfg (f .paddingBits) (contents (b :: z) rev n w c bad)) =
        some (cfg (f .paddingBits) (contents z (b :: rev) n (w + 1) c (bad + b.toNat))) := by
      cases b <;> simp [cfg, h .paddingBits, scan]
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1 z.length,
      Nat.add_assoc, paddingDefects] using prepend step (ih _ _ _)

/-- Read witness marker-bit pairs, then read the padding separately. -/
private def runWitness (h : Scans m f exit) (z rev : List Bool) (n w c : ℕ) :
    Run m (f .witnessBits) exit (contents z rev n w c 0)
      (contents [] (z.reverse ++ rev) n (w + z.length) (c + (decodeWitness z).length)
        (witnessDefects z)) (z.length + 1) := by
  match z with
  | [] =>
    apply single
    simp [cfg, h .witnessBits, scan, decodeWitness, witnessDefects]
  | [true] =>
    apply widen (n := 1) (h := by decide)
    apply single
    simp [cfg, h .witnessBits, scan, decodeWitness, witnessDefects]
  | false :: tail =>
    have step : TM2.step m (cfg (f .witnessBits) (contents (false :: tail) rev n w c 0)) =
        some (cfg (f .paddingBits) (contents tail (false :: rev) n (w + 1) c 0)) := by
      simp [cfg, h .witnessBits, scan]
    simpa [List.reverse_cons, List.append_assoc, Nat.add_comm 1 tail.length,
      Nat.add_assoc, decodeWitness, witnessDefects] using
      prepend step (runPadding h tail (false :: rev) n (w + 1) c 0)
  | true :: b :: tail =>
    have step : TM2.step m (cfg (f .witnessBits) (contents (true :: b :: tail) rev n w c 0)) =
        some (cfg (f .witnessBits) (contents tail (b :: true :: rev) n (w + 2) (c + 1) 0)) := by
      simp [cfg, h .witnessBits, scan]
    have run := prepend step (runWitness h tail (b :: true :: rev) n (w + 2) (c + 1))
    have hw : w + (tail.length + 1 + 1) = w + 2 + tail.length := by omega
    have hc : c + ((decodeWitness tail).length + 1) =
        c + 1 + (decodeWitness tail).length := by omega
    simpa only [decodeWitness, witnessDefects, List.length_cons, List.reverse_cons,
      List.append_assoc, List.cons_append, List.nil_append, hw, hc] using widen run (by simp)
termination_by z.length

/-- Compute both canonical witness lengths and the padding status in linear time. -/
def runScan (h : Scans m f exit) (x z : List Bool) :
    Run m (f .instanceBits) exit (contents (encodeBitPair (x, z)) [] 0 0 0 0)
      (contents [] ((encodeBitPair (x, z)).reverse) x.length z.length (decodeWitness z).length
        (witnessDefects z)) (x.length + z.length + 2) := by
  have inst := runInstance h x z [] 0
  simp only [List.append_nil, Nat.zero_add] at inst
  have wit := runWitness h z (encodeBitsWithEnd x).reverse x.length 0 0
  simp only [Nat.zero_add] at wit
  simpa [encodeBitPair, List.reverse_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    using join inst wit

end OMA.S_opg_p_vs_np.LengthGate.Scanner

#print axioms OMA.S_opg_p_vs_np.LengthGate.Scanner.runScan
#print axioms OMA.S_opg_p_vs_np.LengthGate.Scanner.witnessDefects_padWitness
