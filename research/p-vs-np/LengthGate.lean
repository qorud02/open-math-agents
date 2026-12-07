import Scanner

/-!
# Certified monomial witness length gate

AI agents by Baris Ari

The scanner records both lengths and padding defects. Two unary evaluations and
subtractions test the original witness bound and the exact outer length. The
front end clears its counters and restores the original pair before dispatching.
-/

namespace OMA.S_opg_p_vs_np.LengthGate

open Computability Function Turing StateTransition Code Unary Scanner WitnessNormalForm

noncomputable section

abbrev GateKey := Key Frame

/-- The exact acceptance predicate tested by the gate. -/
def accepts (p q : Polynomial ℕ) (a : List Bool × List Bool) : Bool :=
  decide (witnessDefects a.2 = 0 ∧ (decodeWitness a.2).length ≤ p.eval a.1.length ∧
    a.2.length = q.eval a.1.length)

/-- An otherwise empty frame with the supplied raw canonical input. -/
abbrev ready (xs : List Bool) : Stacks GateKey := store (frame xs [] 0 0 0 0 0) 0 0 0 0

private def checks (ps qs : List ℕ) : Code GateKey :=
  (horner ps).seq ((difference decoded upperExcess).seq
    ((horner qs).seq (difference outer exactExcess)))

private def registers : List GateKey :=
  [counter 0, .inr outer, .inr decoded, .inr defects, .inr upperExcess, .inr exactExcess]

private def clean : Code GateKey :=
  (drainAll registers).seq (transfer (.inr saved) (.inr raw))

/-- Labels for scanning, arithmetic, the decision point, and both cleanup exits. -/
abbrev FrontLabel (ps qs : List ℕ) :=
  Sum Phase (Sum (checks ps qs).Label (Sum Unit (Bool × clean.Label)))

@[instance_reducible] def frontLabelFintype (ps qs : List ℕ) :
    Fintype (FrontLabel ps qs) :=
  letI := (checks ps qs).labelFintype
  letI := clean.labelFintype
  inferInstanceAs (Fintype (FrontLabel ps qs))

abbrev frontEntry (ps qs : List ℕ) : FrontLabel ps qs := .inl .instanceBits

private abbrev decision {ps qs : List ℕ} : FrontLabel ps qs := .inr (.inr (.inl ()))

private abbrev cleaning {ps qs : List ℕ} (b : Bool) (l : clean.Label) : FrontLabel ps qs :=
  .inr (.inr (.inr (b, l)))

private def whenEmpty {Λ : Type} (k : Frame) (yes no : Stmt GateKey Λ) : Stmt GateKey Λ :=
  .peek (.inr k) (fun _ b => b) (.branch Option.isSome no yes)

private def choose {Λ : Type} (next : Bool → Λ) : Stmt GateKey Λ :=
  let finish := fun b => TM2.Stmt.load (fun _ => none) (.goto (fun _ => next b))
  let no := finish false
  whenEmpty defects (whenEmpty decoded (whenEmpty outer (whenEmpty exactExcess
    (finish true) no) no) no) no

/-- Front-end transition table. The two exits receive the fully restored input. -/
def front {Λ : Type} (ps qs : List ℕ) (f : FrontLabel ps qs → Λ) (exit : Bool → Λ) :
    FrontLabel ps qs → Stmt GateKey Λ
  | .inl l => scan (f ∘ Sum.inl) (f (.inr (.inl (checks ps qs).entry))) l
  | .inr (.inl l) => (checks ps qs).compile (fun l => f (.inr (.inl l))) (f decision) l
  | .inr (.inr (.inl ())) => choose (fun b => f (cleaning b clean.entry))
  | .inr (.inr (.inr (b, l))) => clean.compile (f ∘ cleaning b) (exit b) l

private theorem isSome_ticks (n : ℕ) : (ticks n).head?.isSome = decide (n ≠ 0) := by
  cases n <;> rfl

/-- After scanning, compute both length residuals without changing the saved input. -/
private def runChecks {Λ : Type} {m : Λ → Stmt GateKey Λ} (ps qs : List ℕ)
    {f : (checks ps qs).Label → Λ} {exit : Λ} (h : (checks ps qs).Embedded m f exit)
    (rev : List Bool) (n w c bad : ℕ) :
    let p := (ofCoeffs ps).eval n
    let q := (ofCoeffs qs).eval n
    Run m (f (checks ps qs).entry) exit (store (frame [] rev w c bad 0 0) n 0 0 0)
      (store (frame [] rev (w - q) (c - p) bad (p - c) (q - w)) n 0 0 0)
      ((hornerTime ps).eval n + (hornerTime qs).eval n + 2 * p + 2 * q + 2) := by
  dsimp
  let p := (ofCoeffs ps).eval n
  let q := (ofCoeffs qs).eval n
  have evalP := runHorner ps (first h) (frame [] rev w c bad 0 0) n
  have cmpP := runDifference decoded upperExcess (by decide) (first (next h))
    (frame [] rev w c bad 0 0) n p c 0 rfl rfl
  simp only [write_decoded, write_upperExcess, Nat.zero_add] at cmpP
  have evalQ := runHorner qs (first (next (next h))) (frame [] rev w (c - p) bad (p - c) 0) n
  have cmpQ := runDifference outer exactExcess (by decide) (next (next (next h)))
    (frame [] rev w (c - p) bad (p - c) 0) n q w 0 rfl rfl
  simp only [write_outer, write_exactExcess, Nat.zero_add] at cmpQ
  exact widen (join evalP (join cmpP (join evalQ cmpQ))) (by dsimp [p, q]; omega)

/-- Dispatch according to the residual counts and clear the temporary register. -/
private def runChoose {Λ : Type} {m : Λ → Stmt GateKey Λ} {label : Λ} {exit : Bool → Λ}
    (h : m label = choose exit) (rev : List Bool) (n w c b u e : ℕ) :
    let s := store (frame [] rev w c b u e) n 0 0 0
    Run m label (exit (decide (b = 0 ∧ c = 0 ∧ w = 0 ∧ e = 0))) s s 1 := by
  dsimp
  apply single
  by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hw : w = 0 <;>
    by_cases he : e = 0 <;> simp [cfg, h, choose, whenEmpty, isSome_ticks, hb, hc, hw, he]

/-- The clean-up phase empties every auxiliary stack and recovers the saved input. -/
private def runClean {Λ : Type} {m : Λ → Stmt GateKey Λ} {f : clean.Label → Λ} {exit : Λ}
    (h : clean.Embedded m f exit) (rev : List Bool) (n w c b u e : ℕ) :
    Run m (f clean.entry) exit (store (frame [] rev w c b u e) n 0 0 0)
      (ready rev.reverse) (2 * (n + w + c + b + u + e + rev.length) + 8) := by
  have clearRun := runDrainAll registers (first h) (store (frame [] rev w c b u e) n 0 0 0)
  have passRun := runTransfer (K := GateKey) (.inr saved) (.inr raw) (by decide) (next h)
    (store (frame [] rev 0 0 0 0 0) 0 0 0 0) rev rfl
  simp only [writeFrame, write_saved, write_raw, readFrame, read_raw, List.append_nil] at passRun
  have hClear : drained registers (store (frame [] rev w c b u e) n 0 0 0) =
      (store (frame [] rev 0 0 0 0 0) 0 0 0 0, 2 * (n + w + c + b + u + e) + 7) := by
    simp only [registers, drained, ← show ticks 0 = [] from rfl, write0, writeFrame, write_outer,
      write_decoded, write_defects, write_upperExcess, write_exactExcess, read0, readFrame,
      read_outer, read_decoded, read_defects, read_upperExcess, read_exactExcess,
      List.length_replicate, Prod.mk.injEq, true_and]
    omega
  rw [hClear] at clearRun
  exact widen (join clearRun passRun) (by omega)

private theorem paddingDefects_le (z : List Bool) : paddingDefects z ≤ z.length := by
  induction z with
  | nil => exact Nat.le_refl 0
  | cons b z ih => cases b <;> simp [paddingDefects] <;> omega

private theorem witnessDefects_le (z : List Bool) : witnessDefects z ≤ z.length + 1 := by
  match z with
  | [] => decide
  | [true] => decide
  | false :: tail =>
    have h := paddingDefects_le tail
    simp only [witnessDefects, List.length_cons]
    omega
  | true :: b :: tail =>
    have h := witnessDefects_le tail
    simp only [witnessDefects, List.length_cons]
    omega
termination_by z.length

/-- Uniform polynomial budget for the front end on the size of the encoded pair. -/
def frontTime (ps qs : List ℕ) : Polynomial ℕ :=
  hornerTime ps + hornerTime qs + 4 * ofCoeffs ps + 4 * ofCoeffs qs + 20 * Polynomial.X + 30

/-- Evaluating a natural-coefficient polynomial is monotone in the input length. -/
theorem evalMono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

/-- The gate restores the canonical pair and reaches its Boolean exit in polynomial time. -/
def runFront {Λ : Type} {m : Λ → Stmt GateKey Λ} (ps qs : List ℕ)
    (f : FrontLabel ps qs → Λ) (exit : Bool → Λ)
    (h : ∀ l, m (f l) = front ps qs f exit l) (x z : List Bool) :
    let input := encodeBitPair (x, z)
    Run m (f (frontEntry ps qs)) (exit (accepts (ofCoeffs ps) (ofCoeffs qs) (x, z)))
      (ready input) (ready input) ((frontTime ps qs).eval input.length) := by
  dsimp
  let input := encodeBitPair (x, z)
  let n := x.length
  let w := z.length
  let c := (decodeWitness z).length
  let b := witnessDefects z
  let p := (ofCoeffs ps).eval n
  let q := (ofCoeffs qs).eval n
  let ok := accepts (ofCoeffs ps) (ofCoeffs qs) (x, z)
  have scanRun := runScan (m := m) (f := f ∘ Sum.inl) (fun l => h (.inl l)) x z
  have checkRun := runChecks ps qs (fun l => h (.inr (.inl l))) input.reverse n w c b
  have chooseHere : m (f decision) = choose (fun b => f (cleaning b clean.entry)) := h decision
  have testRun := runChoose chooseHere input.reverse n (w - q) (c - p) b (p - c) (q - w)
  have hok : (decide (b = 0 ∧ c - p = 0 ∧ w - q = 0 ∧ q - w = 0) : Bool) = ok := by
    simp only [ok, accepts, n, w, c, b, p, q, decide_eq_decide]
    omega
  rw [hok] at testRun
  have clearRun := runClean (f := f ∘ cleaning ok) (exit := exit ok)
    (fun l => h (cleaning ok l)) input.reverse n (w - q) (c - p) b (p - c) (q - w)
  simp only [List.reverse_reverse, List.length_reverse] at clearRun
  refine widen (join scanRun (join checkRun (join testRun clearRun))) ?_
  have hlen : input.length = 2 * n + 1 + w := encodeBitPair_length x z
  have hn : n ≤ input.length := by omega
  have hp := evalMono (ofCoeffs ps) hn
  have hq := evalMono (ofCoeffs qs) hn
  have hps := evalMono (hornerTime ps) hn
  have hqs := evalMono (hornerTime qs) hn
  have hc : 2 * c ≤ w := decodeWitness_length z
  have hb : b ≤ w + 1 := witnessDefects_le z
  have hwp : w - q ≤ w := Nat.sub_le _ _
  have hcp : c - p ≤ c := Nat.sub_le _ _
  have hpc : p - c ≤ p := Nat.sub_le _ _
  have hqw : q - w ≤ q := Nat.sub_le _ _
  change n + w + 2 + _ ≤ (frontTime ps qs).eval input.length
  simp [frontTime]
  omega

private abbrev RawKey : GateKey := .inr raw
private abbrev StandaloneLabel (ps qs : List ℕ) :=
  Sum (FrontLabel ps qs) (Bool × Option (drain RawKey).Label)

private def done {ps qs : List ℕ} (keep : Bool) (b : Bool) : StandaloneLabel ps qs :=
  .inr (b, if keep && b then none else some (drain RawKey).entry)

private def standaloneStmt (keep : Bool) (ps qs : List ℕ) :
    StandaloneLabel ps qs → Stmt GateKey (StandaloneLabel ps qs)
  | .inl l => front ps qs Sum.inl (done keep) l
  | .inr (b, some l) =>
    (drain RawKey).compile (fun k => .inr (b, some k)) (.inr (b, none)) l
  | .inr (b, none) => .push RawKey (fun _ => b) .halt

private abbrev standalone (keep : Bool) (ps qs : List ℕ) : FinTM2 where
  K := GateKey
  k₀ := RawKey
  k₁ := RawKey
  Γ _ := Bool
  Λ := StandaloneLabel ps qs
  main := .inl (frontEntry ps qs)
  ΛFin :=
    letI := frontLabelFintype ps qs
    letI := (drain RawKey).labelFintype
    inferInstanceAs (Fintype (StandaloneLabel ps qs))
  σ := Local
  initialState := none
  m := standaloneStmt keep ps qs

private theorem initial_stacks (keep : Bool) (ps qs : List ℕ) (xs : List Bool) :
    (initList (standalone keep ps qs) xs).stk = ready xs := by
  funext k
  cases k with
  | inl k => fin_cases k <;> rfl
  | inr k => fin_cases k <;> rfl

private theorem final_stacks (keep : Bool) (ps qs : List ℕ) (xs : List Bool) :
    (haltList (standalone keep ps qs) xs).stk = ready xs := by
  funext k
  cases k with
  | inl k => fin_cases k <;> rfl
  | inr k => fin_cases k <;> rfl

private def finishRun (keep : Bool) (ps qs : List ℕ) (xs : List Bool) (b : Bool) :
    EvalsToInTime (standalone keep ps qs).step (cfg (done keep b) (ready xs))
      (some (haltList (standalone keep ps qs) (b :: if keep && b then xs else [])))
      (2 * xs.length + 2) := by
  have last (tail : List Bool) :
      (standalone keep ps qs).step (cfg (.inr (b, none)) (ready tail)) =
        some (haltList (standalone keep ps qs) (b :: tail)) := by
    calc
      _ = some (⟨none, none, ready (b :: tail)⟩ : (standalone keep ps qs).Cfg) := by
        simp [cfg, standalone, standaloneStmt]
      _ = _ := congrArg some (congrArg (fun s => (⟨none, none, s⟩ : (standalone keep ps qs).Cfg))
        (final_stacks keep ps qs (b :: tail)).symm)
  by_cases hb : (keep && b) = true
  · simp only [done, hb, if_true]
    exact widen (prepend (last xs) (EvalsToInTime.refl _ _)) (by omega)
  · have hb' : (keep && b) = false := Bool.eq_false_of_not_eq_true hb
    simp only [done, hb', Bool.false_eq_true, if_false]
    have clearRun := runDrain (m := standaloneStmt keep ps qs) RawKey
      (f := fun l => .inr (b, some l)) (exit := .inr (b, none))
      (fun _ => rfl) (ready xs) xs rfl
    simp only [writeFrame, write_raw] at clearRun
    have out := prepend (last []) (EvalsToInTime.refl _ _)
    exact widen (EvalsToInTime.trans _ _ _ _ _ _ clearRun out) (by omega)

private abbrev totalTime (ps qs : List ℕ) := frontTime ps qs + 2 * Polynomial.X + 2

private def runStandalone (keep : Bool) (ps qs : List ℕ) (x z : List Bool) :
    let s := encodeBitPair (x, z)
    let b := accepts (ofCoeffs ps) (ofCoeffs qs) (x, z)
    TM2OutputsInTime (standalone keep ps qs) s (some (b :: if keep && b then s else []))
      ((totalTime ps qs).eval s.length) := by
  dsimp only [TM2OutputsInTime, Option.map_some]
  let s := encodeBitPair (x, z)
  let b := accepts (ofCoeffs ps) (ofCoeffs qs) (x, z)
  have firstRun := runFront (m := standaloneStmt keep ps qs) ps qs Sum.inl (done keep)
    (fun _ => rfl) x z
  have boot : initList (standalone keep ps qs) s =
      cfg (.inl (frontEntry ps qs)) (ready s) := by
    exact congrArg (fun st => (⟨_, _, st⟩ : (standalone keep ps qs).Cfg))
      (initial_stacks keep ps qs s)
  rw [boot]
  exact widen (EvalsToInTime.trans _ _ _ _ _ _ firstRun (finishRun keep ps qs s b))
    (by simp [s]; omega)

private def gateForCoeffs (ps qs : List ℕ) :
    TM2ComputableInPolyTime encodeBitPair encodeBool (accepts (ofCoeffs ps) (ofCoeffs qs)) where
  tm := standalone false ps qs
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := totalTime ps qs
  outputsFun a := by
    rcases a with ⟨x, z⟩
    simpa [Equiv.refl, encodeBool] using runStandalone false ps qs x z

/-- A finite polynomial-time TM2 checking both witness lengths and zero padding. -/
def computes (p q : Polynomial ℕ) :
    TM2ComputableInPolyTime encodeBitPair encodeBool (accepts p q) := by
  simpa only [ofCoeffs_all] using
    gateForCoeffs (coeffs (p.natDegree + 1) p) (coeffs (q.natDegree + 1) q)

/-- An optional canonical pair encoded by a leading present/absent bit. -/
def encodeGated : Option (List Bool × List Bool) → List Bool
  | none => [false]
  | some a => true :: encodeBitPair a

private def tagForCoeffs (ps qs : List ℕ) :
    TM2ComputableInPolyTime encodeBitPair encodeGated
      (fun a => if accepts (ofCoeffs ps) (ofCoeffs qs) a then some a else none) where
  tm := standalone true ps qs
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := totalTime ps qs
  outputsFun a := by
    rcases a with ⟨x, z⟩
    cases h : accepts (ofCoeffs ps) (ofCoeffs qs) (x, z) <;>
      simpa [Equiv.refl, encodeGated, h] using runStandalone true ps qs x z

/-- Reject invalid input and preserve the entire canonical pair when the gate succeeds. -/
def tagValid (p q : Polynomial ℕ) :
    TM2ComputableInPolyTime encodeBitPair encodeGated
      (fun a => if accepts p q a then some a else none) := by
  simpa only [ofCoeffs_all] using
    tagForCoeffs (coeffs (p.natDegree + 1) p) (coeffs (q.natDegree + 1) q)

end
end OMA.S_opg_p_vs_np.LengthGate

#print axioms OMA.S_opg_p_vs_np.LengthGate.runFront
#print axioms OMA.S_opg_p_vs_np.LengthGate.computes
#print axioms OMA.S_opg_p_vs_np.LengthGate.tagValid
