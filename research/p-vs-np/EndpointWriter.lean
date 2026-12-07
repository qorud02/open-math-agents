import UnaryBlocks

/-!
# Polynomial TM2 emitter for both endpoint rows

AI agents by Baris Ari

The input contains four unary fields: the transition count, width, and two word lengths.
The output pins each cell of row zero and row n. The writer clips long words, emits two
rows even if their addresses coincide, and emits no clauses at zero width.
-/

namespace OMA.S_opg_p_vs_np.TM2Tableau.RowWriter

open CnfSat Function Turing Unary

/-- Registers used by the endpoint writer. -/
inductive Register
  | width | rows | first | last | addr | left | temp
  deriving DecidableEq

instance : Fintype Register where
  elems := {.width, .rows, .first, .last, .addr, .left, .temp}
  complete r := by cases r <;> simp

private abbrev S := Store Register
private abbrev B := Block Register

private def initial (raw : Bits) : S := ⟨raw, [], fun _ => 0⟩

private theorem initial_stacks (x : Bits) : (initial x).stacks = Code.io .raw x := by
  funext k
  cases k <;> simp [initial, Store.stacks, Code.io]

/-- Prepend the reversal of an emitted bit stream to the output stack. -/
def Unary.Store.wrote (s : Store C) (bs : Bits) : Store C :=
  { s with rev := bs.reverse ++ s.rev }

@[simp] theorem Unary.Store.wrote_nil (s : Store C) : s.wrote [] = s := by
  cases s; rfl

@[simp] theorem Unary.Store.wrote_append (s : Store C) (a b : Bits) :
    (s.wrote a).wrote b = s.wrote (a ++ b) := by
  simp [Store.wrote, List.reverse_append, List.append_assoc]

@[simp] theorem Unary.Store.raw_wrote (s : Store C) (bs : Bits) :
    (s.wrote bs).raw = s.raw := rfl

@[simp] theorem Unary.Store.count_wrote (s : Store C) (bs : Bits) :
    (s.wrote bs).count = s.count := rfl

@[simp] theorem Unary.Store.set_wrote [DecidableEq C] (s : Store C) (c : C) (n : ℕ) (bs : Bits) :
    (s.wrote bs).set c n = (s.set c n).wrote bs := rfl

private theorem set_of {s : S} {r : Register} {n : ℕ} (h : s.count r = n) :
    s.set r n = s := h ▸ s.set_id r

private theorem set_swap (s : S) {i j : Register} (h : i ≠ j) (a b : ℕ) :
    (s.set i a).set j b = (s.set j b).set i a := by
  simp [Store.set, Function.update_comm h]

private def incrementAddr : B := mark [.addr, .addr]

private theorem incrementAddr_run (s : S) :
    Run incrementAddr s (s.set .addr (s.count .addr + 2)) 1 := by
  have h : s.addMarks [.addr, .addr] 1 = s.set .addr (s.count .addr + 2) := by
    apply Store.ext
    · rfl
    · rfl
    · funext k; cases k <;> simp [Store.addMarks, List.count_cons]
  rw [← h]
  exact mark_run s _

private def pin (high : Bool) : B := literal .temp .addr high true true

private theorem pin_run (s : S) (high : Bool) (ht : s.count .temp = 0) :
    Run (pin high) s (s.wrote (pinBits (s.count .addr) high)) (4 * s.count .addr + 4) :=
  literal_run s .temp .addr high true true (by decide) ht

private def pinOne (occ : Register) : B :=
  (Code.read (.count occ) (pin false) skip (pin true)).seq incrementAddr

private theorem pinOne_run (s : S) (occ : Register) (ho : occ ≠ .addr) (ht : occ ≠ .temp)
    (hz : s.count .temp = 0) :
    Run (pinOne occ) s
      (((s.set occ (s.count occ - 1)).set .addr (s.count .addr + 2)).wrote
        (pinBits (s.count .addr) (decide (0 < s.count occ)))) (4 * s.count .addr + 6) := by
  cases h : s.count occ with
  | zero =>
    have hr : Run (.read (.count occ) (pin false) skip (pin true)) s
        (s.wrote (pinBits (s.count .addr) false)) (4 * s.count .addr + 4 + 1) :=
      read_zero h (pin_run s false hz)
    have hi := incrementAddr_run (s.wrote (pinBits (s.count .addr) false))
    simpa [pinOne, h, set_of h, Nat.add_assoc] using Code.Runs.seq hr hi
  | succ n =>
    let t := s.set occ n
    have ha : t.count .addr = s.count .addr := s.count_set_other n (Ne.symm ho)
    have hp := pin_run t true (by simpa [t, Ne.symm ht] using hz)
    rw [ha] at hp
    have hr : Run (.read (.count occ) (pin false) skip (pin true)) s
        (t.wrote (pinBits (s.count .addr) true)) (4 * s.count .addr + 4 + 1) :=
      read_succ h hp
    have hi := incrementAddr_run (t.wrote (pinBits (s.count .addr) true))
    simpa [pinOne, h, t, ha, Ne.symm ho, Nat.add_assoc] using Code.Runs.seq hr hi

/-- Emit a row while consuming one width mark and at most one word mark per cell. -/
def pinRow (occ : Register) : B := .loop (.count .left) true skip (pinOne occ)

private theorem pinRow_run (s : S) (occ : Register) (ho : occ ≠ .addr) (ht : occ ≠ .temp)
    (hl : occ ≠ .left) (hz : s.count .temp = 0) (k bound : ℕ)
    (hk : s.count .left = k) (hb : s.count .addr + 2 * k ≤ bound) :
    Run (pinRow occ) s
      ((((s.set .left 0).set occ (s.count occ - k)).set .addr (s.count .addr + 2 * k)).wrote
        (pins (s.count .addr) (s.count occ) k)) (k * (4 * bound + 7) + 1) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.add_zero, pins, Store.wrote_nil]
    rw [set_of hk, s.set_id, s.set_id, Nat.zero_mul, Nat.zero_add]
    exact Code.Runs.loopEnd (s := s.stacks) (k := Key.count Register.left)
      (p := true) (f := skip) (a := pinOne occ) (by simp [Store.stacks, hk])
  | succ k ih =>
    let a := s.set .left k
    let b := ((a.set occ (a.count occ - 1)).set .addr (a.count .addr + 2)).wrote
      (pinBits (a.count .addr) (decide (0 < a.count occ)))
    have hleft : b.count .left = k := by simp [b, a, Ne.symm hl]
    have htemp : b.count .temp = 0 := by simp [b, a, Ne.symm ht, hz]
    have had : b.count .addr = s.count .addr + 2 := by simp [b, a]
    have hoc : b.count occ = s.count occ - 1 := by simp [b, a, ho, hl]
    have hnext := ih b htemp hleft (by rw [had]; omega)
    have hs := pinOne_run a occ ho ht (by simpa [a] using hz)
    have hread : s.stacks (.count .left) = true :: ones k := by
      simp [Store.stacks, hk, List.replicate_succ]
    have hbody : Code.Runs (pinOne occ) (update s.stacks (.count .left) (ones k)) b.stacks
        (4 * s.count .addr + 6) := by
      rw [set_stack_count]
      exact hs
    have hrun := Code.Runs.loopTrue (f := skip) (p := true) hread hbody hnext
    have hfinal : ((((b.set .left 0).set occ (b.count occ - k)).set .addr
        (b.count .addr + 2 * k)).wrote (pins (b.count .addr) (b.count occ) k)) =
        ((((s.set .left 0).set occ (s.count occ - (k + 1))).set .addr
        (s.count .addr + 2 * (k + 1))).wrote (pins (s.count .addr) (s.count occ) (k + 1))) := by
      have hword : a.count occ = s.count occ := by simp [a, hl]
      rw [hoc, had]
      simp only [b, Store.set_wrote, Store.wrote_append, pins, hword,
        show a.count .addr = s.count .addr from rfl]
      rw [show s.count occ - 1 - k = s.count occ - (k + 1) by omega,
        show s.count .addr + 2 + 2 * k = s.count .addr + 2 * (k + 1) by omega]
      congr 1
      rw [set_swap _ (i := .addr) (j := .left) (by decide), set_swap _ hl]
      simp only [a, Store.set_set]
      rw [set_swap _ (Ne.symm ho), Store.set_set, Store.set_set]
    rw [hfinal] at hrun
    refine Code.Runs.weaken hrun ?_
    rw [Nat.add_mul, Nat.one_mul]
    omega

private def copyWidth : B := add .temp .width [.left]
private def addWidthTwice : B := add .temp .width [.addr, .addr]

private theorem copyWidth_run (s : S) (ht : s.count .temp = 0) :
    Run copyWidth s (s.set .left (s.count .left + s.count .width)) (4 * s.count .width + 2) := by
  have he : s.addMarks [.left] (s.count .width) =
      s.set .left (s.count .left + s.count .width) := by
    apply Store.ext
    · rfl
    · rfl
    · funext k; cases k <;> simp [Store.addMarks, List.count_cons]
  rw [← he]
  exact add_run s .temp .width [.left] (by decide) (by decide) (by decide) ht

private theorem addWidthTwice_run (s : S) (ht : s.count .temp = 0) :
    Run addWidthTwice s (s.set .addr (s.count .addr + 2 * s.count .width))
      (4 * s.count .width + 2) := by
  have he : s.addMarks [.addr, .addr] (s.count .width) =
      s.set .addr (s.count .addr + 2 * s.count .width) := by
    apply Store.ext
    · rfl
    · rfl
    · funext k; cases k <;> simp [Store.addMarks, List.count_cons, Nat.mul_comm]
  rw [← he]
  exact add_run s .temp .width [.addr, .addr] (by decide) (by decide) (by decide) ht

private def advanceRows : B := .loop (.count .rows) true skip addWidthTwice

private theorem advanceRows_run (s : S) (ht : s.count .temp = 0) (r : ℕ)
    (hr : s.count .rows = r) :
    Run advanceRows s ((s.set .rows 0).set .addr (s.count .addr + 2 * (r * s.count .width)))
      (r * (4 * s.count .width + 3) + 1) := by
  induction r generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
    rw [set_of hr, s.set_id]
    exact Code.Runs.loopEnd (by simp [Store.stacks, hr])
  | succ r ih =>
    let a := s.set .rows r
    let b := a.set .addr (s.count .addr + 2 * s.count .width)
    have hstep : Run addWidthTwice a b (4 * s.count .width + 2) := by
      simpa [a, b] using addWidthTwice_run a (by simpa [a] using ht)
    have hre : s.stacks (.count .rows) = true :: ones r := by
      simp [Store.stacks, hr, List.replicate_succ]
    have hbody : Code.Runs addWidthTwice (update s.stacks (.count .rows) (ones r))
        b.stacks (4 * s.count .width + 2) := by simpa [a] using hstep
    have hrest := ih b (by simp [b, a, ht]) rfl
    have hrun := Code.Runs.loopTrue (f := skip) (p := true) hre hbody hrest
    have he : ((b.set .rows 0).set .addr (b.count .addr + 2 * (r * b.count .width))) =
        (s.set .rows 0).set .addr (s.count .addr + 2 * ((r + 1) * s.count .width)) := by
      simp only [b, a, Store.count_set_self]
      rw [set_swap _ (i := .addr) (j := .rows) (by decide), Store.set_set, Store.set_set]
      congr 1
      change s.count .addr + 2 * s.count .width + 2 * (r * s.count .width) = _
      ring
    rw [he] at hrun
    refine Code.Runs.weaken hrun ?_
    have hw : b.count .width = s.count .width := by simp [b, a]
    change _ ≤ (r + 1) * (4 * s.count .width + 3) + 1
    rw [hw, Nat.add_mul, Nat.one_mul]
    omega

/-- Static data for the two pinned rows. The input code records each word's length. -/
structure EndpointInput where
  steps : ℕ
  width : ℕ
  first : List Unit
  last : List Unit

/-- Four unary fields, each terminated by a single zero. -/
def encodeEndpoints (x : EndpointInput) : Bits :=
  ones x.steps ++ false :: (ones x.width ++ false ::
    (ones x.first.length ++ false :: (ones x.last.length ++ [false])))

private def readFields : B :=
  (parse .rows).seq <| (parse .width).seq <| (parse .first).seq (parse .last)

private def counters (n w f l a c : ℕ) : Register → ℕ
  | .rows => n
  | .width => w
  | .first => f
  | .last => l
  | .addr => a
  | .left => c
  | .temp => 0

private def state (n w f l a c : ℕ) (out : Bits) : S :=
  ⟨[], out, counters n w f l a c⟩

@[simp] private theorem state_count (n w f l a c : ℕ) (o : Bits) :
    (state n w f l a c o).count = counters n w f l a c := rfl

@[simp] private theorem state_set_rows (n w f l a c m : ℕ) (o : Bits) :
    (state n w f l a c o).set .rows m = state m w f l a c o := by
  refine Store.ext rfl rfl ?_
  funext k
  cases k <;> rfl

@[simp] private theorem state_set_width (n w f l a c m : ℕ) (o : Bits) :
    (state n w f l a c o).set .width m = state n m f l a c o := by
  refine Store.ext rfl rfl ?_
  funext k
  cases k <;> rfl

@[simp] private theorem state_set_first (n w f l a c m : ℕ) (o : Bits) :
    (state n w f l a c o).set .first m = state n w m l a c o := by
  refine Store.ext rfl rfl ?_
  funext k
  cases k <;> rfl

@[simp] private theorem state_set_last (n w f l a c m : ℕ) (o : Bits) :
    (state n w f l a c o).set .last m = state n w f m a c o := by
  refine Store.ext rfl rfl ?_
  funext k
  cases k <;> rfl

@[simp] private theorem state_set_addr (n w f l a c m : ℕ) (o : Bits) :
    (state n w f l a c o).set .addr m = state n w f l m c o := by
  refine Store.ext rfl rfl ?_
  funext k
  cases k <;> rfl

@[simp] private theorem state_set_left (n w f l a c m : ℕ) (o : Bits) :
    (state n w f l a c o).set .left m = state n w f l a m o := by
  refine Store.ext rfl rfl ?_
  funext k
  cases k <;> rfl

@[simp] private theorem state_wrote (n w f l a c : ℕ) (o bs : Bits) :
    (state n w f l a c o).wrote bs = state n w f l a c (bs.reverse ++ o) := rfl

private theorem readFields_run (x : EndpointInput) :
    Run readFields (initial (encodeEndpoints x))
      (state x.steps x.width x.first.length x.last.length 0 0 [])
      (2 * x.steps + 1 + (2 * x.width + 1 +
        (2 * x.first.length + 1 + (2 * x.last.length + 1)))) := by
  let rem₃ := ones x.last.length ++ [false]
  let rem₂ := ones x.first.length ++ false :: rem₃
  let rem₁ := ones x.width ++ false :: rem₂
  let s₀ := initial (encodeEndpoints x)
  let s₁ := ({ s₀ with raw := rem₁ }).set .rows x.steps
  let s₂ := ({ s₁ with raw := rem₂ }).set .width x.width
  let s₃ := ({ s₂ with raw := rem₃ }).set .first x.first.length
  let s₄ := ({ s₃ with raw := [] }).set .last x.last.length
  have h₁ : Run (parse .rows) s₀ s₁ (2 * x.steps + 1) := by
    simpa only [show s₀.count .rows = 0 from rfl, Nat.zero_add] using
      parse_run s₀ .rows x.steps rem₁ rfl
  have h₂ : Run (parse .width) s₁ s₂ (2 * x.width + 1) := by
    simpa only [show s₁.count .width = 0 from rfl, Nat.zero_add] using
      parse_run s₁ .width x.width rem₂ rfl
  have h₃ : Run (parse .first) s₂ s₃ (2 * x.first.length + 1) := by
    simpa only [show s₂.count .first = 0 from rfl, Nat.zero_add] using
      parse_run s₂ .first x.first.length rem₃ rfl
  have h₄ : Run (parse .last) s₃ s₄ (2 * x.last.length + 1) := by
    simpa only [show s₃.count .last = 0 from rfl, Nat.zero_add] using
      parse_run s₃ .last x.last.length [] rfl
  have he : s₄ = state x.steps x.width x.first.length x.last.length 0 0 [] := by
    refine Store.ext rfl rfl ?_
    funext k
    cases k <;> rfl
  rw [← he]
  exact Code.Runs.seq h₁ (Code.Runs.seq h₂ (Code.Runs.seq h₃ h₄))

private def finish : B :=
  (sweep .addr []).seq <| (sweep .width []).seq <| (sweep .first []).seq (sweep .last [])

private theorem finish_run (w f l a : ℕ) (o : Bits) :
    Run finish (state 0 w f l a 0 o) (state 0 0 0 0 0 0 o)
      (2 * a + 1 + (2 * w + 1 + (2 * f + 1 + (2 * l + 1)))) := by
  have ha := clear_run (state 0 w f l a 0 o) .addr
  have hw := clear_run (state 0 w f l 0 0 o) .width
  have hf := clear_run (state 0 0 f l 0 0 o) .first
  have hl := clear_run (state 0 0 0 l 0 0 o) .last
  simp only [state_set_addr] at ha
  simp only [state_set_width] at hw
  simp only [state_set_first] at hf
  simp only [state_set_last] at hl
  exact Code.Runs.seq ha (Code.Runs.seq hw (Code.Runs.seq hf hl))

private def endpointCode : B :=
  readFields.seq <| copyWidth.seq <| (pinRow .first).seq <| (sweep .addr []).seq <|
    advanceRows.seq <| copyWidth.seq <| (pinRow .last).seq <| finish.seq drain

/-- Explicit cubic bound on the endpoint writer, in the actual encoded input length. -/
noncomputable def endpointTime : Polynomial ℕ := 100 * (Polynomial.X + 1) ^ 3

private theorem endpoint_run (x : EndpointInput) :
    Code.Runs endpointCode (Code.io .raw (encodeEndpoints x))
      (Code.io .raw (endpointBits x.steps x.width x.first x.last))
      (endpointTime.eval (encodeEndpoints x).length - 1) := by
  let n := x.steps
  let w := x.width
  let f := x.first.length
  let l := x.last.length
  let a := 2 * (n * w)
  let cap := a + 2 * w
  let p := pins 0 f w
  let q := pins a l w
  let out := (p ++ q).reverse
  have hload := readFields_run x
  have hc₁ : Run copyWidth (state n w f l 0 0 []) (state n w f l 0 w []) (4 * w + 2) := by
    simpa [counters] using copyWidth_run (state n w f l 0 0 []) rfl
  have hp : Run (pinRow .first) (state n w f l 0 w []) (state n w (f - w) l (2 * w) 0 p.reverse)
      (w * (4 * cap + 7) + 1) := by
    have hp := pinRow_run (state n w f l 0 w []) .first (by decide) (by decide) (by decide)
      rfl w cap rfl (by change 0 + 2 * w ≤ a + 2 * w; omega)
    simpa [counters, p] using hp
  have hz : Run (sweep .addr []) (state n w (f - w) l (2 * w) 0 p.reverse)
      (state n w (f - w) l 0 0 p.reverse) (2 * (2 * w) + 1) := by
    simpa [counters] using clear_run (state n w (f - w) l (2 * w) 0 p.reverse) .addr
  have ha : Run advanceRows (state n w (f - w) l 0 0 p.reverse)
      (state 0 w (f - w) l a 0 p.reverse) (n * (4 * w + 3) + 1) := by
    simpa [counters, a] using advanceRows_run (state n w (f - w) l 0 0 p.reverse) rfl n rfl
  have hc₂ : Run copyWidth (state 0 w (f - w) l a 0 p.reverse)
      (state 0 w (f - w) l a w p.reverse) (4 * w + 2) := by
    simpa [counters] using copyWidth_run (state 0 w (f - w) l a 0 p.reverse) rfl
  have hq : Run (pinRow .last) (state 0 w (f - w) l a w p.reverse)
      (state 0 w (f - w) (l - w) cap 0 out) (w * (4 * cap + 7) + 1) := by
    have hr := pinRow_run (state 0 w (f - w) l a w p.reverse) .last (by decide) (by decide)
      (by decide) rfl w cap rfl (Nat.le_refl _)
    simpa [counters, out, q, cap, List.reverse_append] using hr
  have hf := finish_run w (f - w) (l - w) cap out
  have he : ({ state 0 0 0 0 0 0 out with raw := out.reverse ++ [], rev := [] } : S).stacks =
      Code.io .raw (endpointBits x.steps x.width x.first x.last) := by
    funext k
    cases k with
    | raw => simp [Store.stacks, Code.io, out, endpointBits, p, q, a, n, w, f, l]
    | rev => simp [Store.stacks, Code.io]
    | count k => cases k <;> simp [Store.stacks, state, counters, Code.io]
  have hd : Code.Runs drain (state 0 0 0 0 0 0 out).stacks
      (Code.io .raw (endpointBits x.steps x.width x.first x.last)) (2 * out.length + 1) := by
    rw [← he]
    exact drain_run (state 0 0 0 0 0 0 out)
  rw [← initial_stacks]
  refine Code.Runs.weaken (Code.Runs.seq hload (Code.Runs.seq hc₁ (Code.Runs.seq hp
    (Code.Runs.seq hz (Code.Runs.seq ha (Code.Runs.seq hc₂ (Code.Runs.seq hq
      (Code.Runs.seq hf hd)))))))) ?_
  let L := (encodeEndpoints x).length
  have hL : L = n + w + f + l + 4 := by
    simp [L, encodeEndpoints, n, w, f, l]
    omega
  have hn : n + 1 ≤ L := by omega
  have hw : w ≤ L := by omega
  have hcap : cap ≤ 2 * L ^ 2 := by
    have h : (n + 1) * w ≤ L ^ 2 := by simpa [pow_two] using Nat.mul_le_mul hn hw
    rw [show cap = 2 * ((n + 1) * w) by dsimp [cap, a]; ring]
    omega
  have hwp : w * cap ≤ 2 * L ^ 3 := by
    calc
      w * cap ≤ L * (2 * L ^ 2) := Nat.mul_le_mul hw hcap
      _ = 2 * L ^ 3 := by ring
  have hnw : n * w ≤ L ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul (show n ≤ L by omega) hw
  have hpl : p.length ≤ w * (cap + 5) := pins_length_le 0 f w cap (by dsimp [cap]; omega)
  have hql : q.length ≤ w * (cap + 5) := pins_length_le a l w cap (Nat.le_refl _)
  have hout : out.length ≤ 2 * (w * (cap + 5)) := by
    dsimp [out]
    simp only [List.length_reverse, List.length_append]
    omega
  simp only [endpointTime, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  change _ ≤ 100 * (L + 1) ^ 3 - 1
  apply Nat.le_sub_of_add_le
  nlinarith only [hL, hcap, hwp, hnw, hout, hw, Nat.sub_le f w, Nat.sub_le l w]

/-- Mapping a Boolean stream through the identity alphabet does not change a run. -/
private theorem mapped_run_eq (input output : Bits) (time : ℕ) :
    TM2OutputsInTime (Code.machine endpointCode .raw)
        (List.map id input) (some (List.map id output)) time =
      TM2OutputsInTime (Code.machine endpointCode .raw) input (some output) time :=
  congrArg₂ (fun (i o : Bits) => TM2OutputsInTime (Code.machine endpointCode .raw) i (some o) time)
    (List.map_id input) (List.map_id output)

/-- One finite TM2 computes the complete endpoint stream for all canonical inputs. -/
noncomputable def endpointsMachine :
    Turing.TM2ComputableInPolyTime encodeEndpoints id
      (fun x => endpointBits x.steps x.width x.first x.last) where
  tm := Code.machine endpointCode .raw
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := endpointTime
  outputsFun := by
    intro x
    change TM2OutputsInTime (Code.machine endpointCode .raw) (List.map id (encodeEndpoints x))
      (some (List.map id (endpointBits x.steps x.width x.first x.last)))
      (endpointTime.eval (encodeEndpoints x).length)
    refine Eq.mpr (mapped_run_eq _ _ _) ?_
    have h := (endpoint_run x).outputs
    have hp : 0 < endpointTime.eval (encodeEndpoints x).length := by
      simp only [endpointTime, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      positivity
    rw [Nat.sub_add_cancel hp] at h
    exact Classical.choice h

/-- The actual TM2 output is exactly the two encoded endpoint rows. -/
theorem machine_outputs_encodeTrace_endpoints (x : EndpointInput) :
    let input := encodeEndpoints x
    Nonempty (TM2OutputsInTime endpointsMachine.tm input
      (some (encodeFormula (number ((↑) ∘ traceNumbering symbols)
        (pinWindow (fun (j : Fin x.width) v => ((0 : Fin (x.steps + 1)), j, v))
          (window x.width x.first) ++
          pinWindow (fun j v => (Fin.last x.steps, j, v)) (window x.width x.last)))))
      (endpointTime.eval input.length)) := by
  let run (bits : Bits) := TM2OutputsInTime (Code.machine endpointCode .raw) (encodeEndpoints x)
    (some bits) (endpointTime.eval (encodeEndpoints x).length)
  have h := endpointsMachine.outputsFun x
  change TM2OutputsInTime (Code.machine endpointCode .raw) (List.map id (encodeEndpoints x))
    (some (List.map id (endpointBits x.steps x.width x.first x.last)))
    (endpointTime.eval (encodeEndpoints x).length) at h
  have hr : run (endpointBits x.steps x.width x.first x.last) := Eq.mp (mapped_run_eq _ _ _) h
  exact ⟨Eq.mp (congrArg run (endpoints_eq_encoder x.steps x.width x.first x.last)) hr⟩

#print axioms endpointsMachine
#print axioms machine_outputs_encodeTrace_endpoints

end OMA.S_opg_p_vs_np.TM2Tableau.RowWriter
