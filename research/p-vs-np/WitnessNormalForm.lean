import OMAStatements.S_opg_p_vs_np

/-!
# Exact polynomial witness length for the canonical TM2 verifier

AI agents by Baris Ari

The witness is encoded as marker-bit pairs, followed by a false marker and padding.
The wrapper copies the encoded instance, decodes the witness, clears the padding,
and restores the resulting canonical pair before simulating the original verifier.
The finite-machine embedding is adapted from scratch-p-vs-np/PairVerifier.lean.
-/

namespace OMA.S_opg_p_vs_np.WitnessNormalForm

open Computability Function StateTransition Turing Turing.TM2.Stmt

/-- Read complete marker-bit pairs up to the first false or incomplete marker. -/
def decodeWitness : List Bool → List Bool
  | true :: b :: tail => b :: decodeWitness tail
  | _ => []

/-- Encode a witness and pad it with false bits up to the requested size. -/
def padWitness (size : ℕ) (w : List Bool) : List Bool :=
  encodeBitsWithEnd w ++ List.replicate (size - (2 * w.length + 1)) false

/-- The terminator leaves the trailing bits outside the decoded witness. -/
theorem decodeWitness_encode (w suffix : List Bool) :
    decodeWitness (encodeBitsWithEnd w ++ suffix) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [encodeBitsWithEnd, decodeWitness, ih]

/-- Each decoded bit requires two bits of input. -/
theorem decodeWitness_length : (z : List Bool) → 2 * (decodeWitness z).length ≤ z.length
  | true :: b :: tail => by
    simpa only [decodeWitness, List.length_cons, Nat.mul_succ] using
      Nat.add_le_add_right (decodeWitness_length tail) 2
  | false :: _ => by simp [decodeWitness]
  | [true] => by simp [decodeWitness]
  | [] => by simp [decodeWitness]

private inductive Phase
  | instanceBits | witnessBits | discard | restore
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.instanceBits, .witnessBits, .discard, .restore}
  complete x := by cases x <;> simp

private abbrev Key (M : FinTM2) := Sum Bool M.K
private abbrev Label (M : FinTM2) := Sum Phase M.Λ
private abbrev State (M : FinTM2) := Option Bool × M.σ

private abbrev raw {M : FinTM2} : Key M := .inl false
private abbrev rev {M : FinTM2} : Key M := .inl true

private abbrev alphabet (M : FinTM2) : Key M → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private abbrev WrappedStmt (M : FinTM2) := TM2.Stmt (alphabet M) (Label M) (State M)

/-- Run an original statement on the original stacks and state component. -/
private def liftStmt {M : FinTM2} : M.Stmt → WrappedStmt M
  | .push k f q => .push (.inr k) (fun s => f s.2) (liftStmt q)
  | .peek k f q => .peek (.inr k) (fun s b => (s.1, f s.2 b)) (liftStmt q)
  | .pop k f q => .pop (.inr k) (fun s b => (s.1, f s.2 b)) (liftStmt q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftStmt q)
  | .branch f p q => .branch (fun s => f s.2) (liftStmt p) (liftStmt q)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .halt

/-- Copy the encoded instance, decode the witness, then clear and reverse the work stacks. -/
private def preprocess {M : FinTM2} (bit : Bool → M.Γ M.k₀) : Phase → WrappedStmt M
  | .instanceBits =>
    .pop raw (fun s b => (b, s.2))
      (.branch (fun s => s.1.getD false)
        (.push rev (fun _ => true)
          (.pop raw (fun s b => (b, s.2))
            (.push rev (fun s => s.1.getD false)
              (.load (fun s => (none, s.2)) (.goto (fun _ => .inl .instanceBits))))))
        (.push rev (fun _ => false)
          (.load (fun s => (none, s.2)) (.goto (fun _ => .inl .witnessBits)))))
  | .witnessBits =>
    .pop raw (fun s b => (b, s.2))
      (.branch (fun s => s.1.getD false)
        (.pop raw (fun s b => (b, s.2))
          (.branch (fun s => s.1.isSome)
            (.push rev (fun s => s.1.getD false)
              (.load (fun s => (none, s.2)) (.goto (fun _ => .inl .witnessBits))))
            (.goto (fun _ => .inl .discard))))
        (.load (fun s => (none, s.2)) (.goto (fun _ => .inl .discard))))
  | .discard =>
    .pop raw (fun s b => (b, s.2))
      (.branch (fun s => s.1.isSome)
        (.load (fun s => (none, s.2)) (.goto (fun _ => .inl .discard)))
        (.goto (fun _ => .inl .restore)))
  | .restore =>
    .pop rev (fun s b => (b, s.2))
      (.branch (fun s => s.1.isSome)
        (.push (.inr M.k₀) (fun s => bit (s.1.getD false))
          (.load (fun s => (none, s.2)) (.goto (fun _ => .inl .restore))))
        (.goto (fun _ => .inr M.main)))

/-- Wrap a finite machine with a decoder for the canonical verifier input. -/
private abbrev wrap (M : FinTM2) (bit : Bool → M.Γ M.k₀) : FinTM2 where
  K := Key M
  kFin := letI : Fintype M.K := M.kFin; inferInstanceAs (Fintype (Key M))
  k₀ := raw
  k₁ := .inr M.k₁
  Γ := alphabet M
  Λ := Label M
  main := .inl .instanceBits
  ΛFin := letI : Fintype M.Λ := M.ΛFin; inferInstanceAs (Fintype (Label M))
  σ := State M
  initialState := (none, M.initialState)
  σFin := letI : Fintype M.σ := M.σFin; inferInstanceAs (Fintype (State M))
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m := Sum.elim (preprocess bit) (fun l => liftStmt (M.m l))

/-- Add values for the two extra stacks to an original stack configuration. -/
private def extendStacks {M : FinTM2} (input scratch : List Bool)
    (old : ∀ k, List (M.Γ k)) : ∀ k : Key M, List (alphabet M k)
  | .inl false => input
  | .inl true => scratch
  | .inr k => old k

@[simp] private theorem stacks_raw {M : FinTM2} (a b : List Bool) (s) :
    extendStacks (M := M) a b s raw = a := rfl

@[simp] private theorem stacks_rev {M : FinTM2} (a b : List Bool) (s) :
    extendStacks (M := M) a b s rev = b := rfl

@[simp] private theorem stacks_old {M : FinTM2} (a b : List Bool) (s) (k : M.K) :
    extendStacks a b s (.inr k) = s k := rfl

@[simp] private theorem update_raw {M : FinTM2} (a b c : List Bool) (s) :
    update (extendStacks (M := M) a b s) raw c = extendStacks c b s := by
  funext k
  rcases k with (_ | _) | k <;>
    simp [raw, extendStacks, update]

@[simp] private theorem update_rev {M : FinTM2} (a b c : List Bool) (s) :
    update (extendStacks (M := M) a b s) rev c = extendStacks a c s := by
  funext k
  rcases k with (_ | _) | k <;>
    simp [rev, extendStacks, update]

@[simp] private theorem update_old {M : FinTM2} (a b : List Bool) (s) (k : M.K)
    (value : List (M.Γ k)) :
    update (extendStacks a b s) (.inr k) value = extendStacks a b (update s k value) := by
  funext j
  rcases j with (_ | _) | j
  · simp [extendStacks, update]
  · simp [extendStacks, update]
  · by_cases h : j = k
    · subst j
      simp
    · rw [update_of_ne (by simpa using h)]
      simp [update_of_ne h]

/-- Embed a simulation configuration with empty auxiliary stacks. -/
private def liftCfg {M : FinTM2} (bit : Bool → M.Γ M.k₀) (c : M.Cfg) :
    (wrap M bit).Cfg :=
  ⟨c.l.map Sum.inr, (none, c.var), extendStacks [] [] c.stk⟩

/-- Every lifted statement has the same effect on the original configuration. -/
private theorem liftStmt_correct {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (q : M.Stmt) (v : M.σ) (s : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmt q) (none, v) (extendStacks [] [] s) =
      liftCfg bit (TM2.stepAux q v s) := by
  change TM2.Stmt M.Γ M.Λ M.σ at q
  induction q generalizing v s with
  | push k f q ih => simp [liftStmt, ih]; rfl
  | peek k f q ih => simp [liftStmt, ih]; rfl
  | pop k f q ih => simp [liftStmt, ih]; rfl
  | load f q ih => simp [liftStmt, ih]; rfl
  | branch f p q ihp ihq =>
    cases h : f v <;> (simp [liftStmt, h, ihp, ihq]; rfl)
  | goto f => rfl
  | halt => rfl

/-- A simulated transition takes exactly one transition of the wrapped machine. -/
private theorem liftCfg_step {M : FinTM2} (bit : Bool → M.Γ M.k₀) (c : M.Cfg) :
    (wrap M bit).step (liftCfg bit c) = (M.step c).map (liftCfg bit) := by
  rcases c with ⟨_ | l, v, s⟩
  · rfl
  · exact congrArg some (liftStmt_correct bit (M.m l) v s)

/-- Configuration of the preprocess before running an original machine instruction. -/
private def preCfg {M : FinTM2} (bit : Bool → M.Γ M.k₀) (phase : Phase)
    (input scratch : List Bool) (acc : List (M.Γ M.k₀)) : (wrap M bit).Cfg :=
  ⟨some (.inl phase), (none, M.initialState), extendStacks input scratch (initList M acc).stk⟩

/-- A wrapped initial configuration starts in the reading phase. -/
private theorem init_wrap {M : FinTM2} (bit : Bool → M.Γ M.k₀) (input : List Bool) :
    initList (wrap M bit) input = preCfg bit .instanceBits input [] [] := by
  unfold preCfg initList
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · by_cases h : k = M.k₀
    · subst k
      simp [extendStacks]
    · simp [extendStacks, h]

/-- The wrapped halt configuration is the embedded original halt configuration. -/
private theorem halt_wrap {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (out : List (M.Γ M.k₁)) :
    haltList (wrap M bit) out = liftCfg bit (haltList M out) := by
  unfold liftCfg haltList
  congr 1
  funext k
  rcases k with (_ | _) | k
  · rfl
  · rfl
  · by_cases h : k = M.k₁
    · subst k
      simp [extendStacks]
    · have hn : (Sum.inr k : Key M) ≠ .inr M.k₁ := by simpa using h
      simp only [extendStacks, dif_neg hn, dif_neg h]

/-- An original input stack can be built one push at a time. -/
@[simp] private theorem update_init {M : FinTM2} (b : M.Γ M.k₀) (acc : List (M.Γ M.k₀)) :
    update (initList M acc).stk M.k₀ (b :: (initList M acc).stk M.k₀) =
      (initList M (b :: acc)).stk := by
  funext k
  by_cases h : k = M.k₀
  · subst k
    simp [initList]
  · rw [update_of_ne h]
    simp [initList, h]

/-- One instance step preserves both the marker and its bit. -/
private theorem instance_bit {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (b : Bool) (input scratch : List Bool) :
    (wrap M bit).step (preCfg bit .instanceBits (true :: b :: input) scratch []) =
      some (preCfg bit .instanceBits input (b :: true :: scratch) []) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

/-- Preserve the instance terminator and advance to the witness. -/
private theorem instance_end {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (input scratch : List Bool) :
    (wrap M bit).step (preCfg bit .instanceBits (false :: input) scratch []) =
      some (preCfg bit .witnessBits input (false :: scratch) []) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

/-- One witness step records the bit and drops its marker. -/
private theorem witness_bit {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (b : Bool) (input scratch : List Bool) :
    (wrap M bit).step (preCfg bit .witnessBits (true :: b :: input) scratch []) =
      some (preCfg bit .witnessBits input (b :: scratch) []) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

/-- A witness terminator discards the rest of the witness. -/
private theorem witness_end {M : FinTM2} (bit : Bool → M.Γ M.k₀) (input scratch : List Bool) :
    (wrap M bit).step (preCfg bit .witnessBits (false :: input) scratch []) =
      some (preCfg bit .discard input scratch []) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

/-- Missing or incomplete markers end the decoded witness. -/
private theorem witness_empty {M : FinTM2} (bit : Bool → M.Γ M.k₀) (input scratch : List Bool)
    (h : input = [] ∨ input = [true]) :
    (wrap M bit).step (preCfg bit .witnessBits input scratch []) =
      some (preCfg bit .discard [] scratch []) := by
  rcases h with rfl | rfl <;> simp [FinTM2.step, preCfg, wrap, preprocess] <;> rfl

/-- Discarding a witness bit preserves the scratch stack. -/
private theorem discard_bit {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (b : Bool) (input scratch : List Bool) :
    (wrap M bit).step (preCfg bit .discard (b :: input) scratch []) =
      some (preCfg bit .discard input scratch []) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

/-- When the witness is empty the wrapper starts transferring the decoded bits. -/
private theorem discard_end {M : FinTM2} (bit : Bool → M.Γ M.k₀) (scratch : List Bool) :
    (wrap M bit).step (preCfg bit .discard [] scratch []) =
      some (preCfg bit .restore [] scratch []) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

/-- Moving one scratch bit to the original input stack reverses its position. -/
private theorem restore_bit {M : FinTM2} (bit : Bool → M.Γ M.k₀) (b : Bool)
    (scratch : List Bool) (acc : List (M.Γ M.k₀)) :
    (wrap M bit).step (preCfg bit .restore [] (b :: scratch) acc) =
      some (preCfg bit .restore [] scratch (bit b :: acc)) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

/-- Once both new stacks are empty, control passes to the original main label. -/
private theorem restore_end {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (acc : List (M.Γ M.k₀)) :
    (wrap M bit).step (preCfg bit .restore [] [] acc) =
      some (liftCfg bit (initList M acc)) := by
  simp [FinTM2.step, preCfg, wrap, preprocess, liftCfg, initList]
  rfl

/-- Add one initial transition to a bounded run. -/
private def prepend {α : Type} {step : α → Option α} {a b : α} {c : Option α}
    {n : ℕ} (h : step a = some b) (rest : EvalsToInTime step b c n) :
    EvalsToInTime step a c (n + 1) where
  steps := rest.steps + 1
  evals_in_steps := by
    rw [iterate_succ_apply]
    exact (congrArg _ h).trans rest.evals_in_steps
  steps_le_m := Nat.succ_le_succ rest.steps_le_m

/-- Clear the full witness before starting the original machine. -/
private def discard_all {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (w scratch : List Bool) :
    EvalsToInTime (wrap M bit).step (preCfg bit .discard w scratch [])
      (some (preCfg bit .restore [] scratch [])) (w.length + 1) := by
  induction w with
  | nil => exact prepend (discard_end bit scratch) (EvalsToInTime.refl _ _)
  | cons b w ih => exact prepend (discard_bit bit b w scratch) ih

/-- Transfer the reversed first component to the original input in forward order. -/
private def restore_all {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (scratch : List Bool) (acc : List (M.Γ M.k₀)) :
    EvalsToInTime (wrap M bit).step (preCfg bit .restore [] scratch acc)
      (some (liftCfg bit (initList M (scratch.reverse.map bit ++ acc))))
      (scratch.length + 1) := by
  induction scratch generalizing acc with
  | nil => exact prepend (restore_end bit acc) (EvalsToInTime.refl _ _)
  | cons b scratch ih =>
    simpa [List.reverse_cons, List.append_assoc] using
      prepend (restore_bit bit b scratch acc) (ih (bit b :: acc))

/-- The canonical encoding uses two bits per instance bit and one terminator. -/
theorem encodeBitPair_length (x w : List Bool) :
    (encodeBitPair (x, w)).length = 2 * x.length + 1 + w.length := by
  simp only [encodeBitPair, List.length_append]
  congr 1
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [encodeBitsWithEnd, List.length_cons]
    omega

/-- Embedding configurations commutes with any number of simulation steps. -/
private theorem iterate_lift {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (n : ℕ) (c : Option M.Cfg) :
    (flip bind (wrap M bit).step)^[n] (c.map (liftCfg bit)) =
      ((flip bind M.step)^[n] c).map (liftCfg bit) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply', ih]
    cases (flip bind M.step)^[n] c with
    | none => rfl
    | some c => exact liftCfg_step bit c

/-- Evaluation of a natural-coefficient polynomial is monotone in its argument. -/
private theorem eval_le (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) :
    p.eval m ≤ p.eval n := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)


/-- Padding reaches the requested size whenever the encoded witness fits. -/
theorem padWitness_length (size : ℕ) (w : List Bool) (hw : 2 * w.length + 1 ≤ size) :
    (padWitness size w).length = size := by
  have h := encodeBitPair_length w (List.replicate (size - (2 * w.length + 1)) false)
  simp only [encodeBitPair, List.length_replicate] at h
  unfold padWitness
  omega

/-- Fixed-length encodings quantify over exactly the witnesses within the old bound. -/
theorem exists_padded_witness (R : List Bool → Bool) (n : ℕ) :
    (∃ w, w.length ≤ n ∧ R w = true) ↔
      ∃ z, z.length = 2 * n + 1 ∧ R (decodeWitness z) = true := by
  constructor
  · rintro ⟨w, hw, hR⟩
    exact ⟨padWitness (2 * n + 1) w, padWitness_length _ w (by omega), by
      simpa only [padWitness, decodeWitness_encode] using hR⟩
  · rintro ⟨z, hz, hR⟩
    refine ⟨decodeWitness z, ?_, hR⟩
    have h := decodeWitness_length z
    omega

/-- Copy the canonical instance prefix onto the scratch stack in reverse order. -/
private def copyInstance {M : FinTM2} (bit : Bool → M.Γ M.k₀) (x w scratch : List Bool) :
    EvalsToInTime (wrap M bit).step
      (preCfg bit .instanceBits (encodeBitsWithEnd x ++ w) scratch [])
      (some (preCfg bit .witnessBits w ((encodeBitsWithEnd x).reverse ++ scratch) []))
      (x.length + 1) := by
  induction x generalizing scratch with
  | nil => exact prepend (instance_end bit w scratch) (EvalsToInTime.refl _ _)
  | cons b x ih =>
    simpa [encodeBitsWithEnd, List.reverse_cons, List.append_assoc] using
      prepend (instance_bit bit b (encodeBitsWithEnd x ++ w) scratch)
        (ih (b :: true :: scratch))

/-- Decode the witness and clear the unread tail in at most its length plus two steps. -/
private def readWitness {M : FinTM2} (bit : Bool → M.Γ M.k₀) (w scratch : List Bool) :
    EvalsToInTime (wrap M bit).step (preCfg bit .witnessBits w scratch [])
      (some (preCfg bit .restore [] ((decodeWitness w).reverse ++ scratch) []))
      (w.length + 2) := by
  match w with
  | [] => exact prepend (witness_empty bit [] scratch (Or.inl rfl)) (discard_all bit [] scratch)
  | [true] =>
    let run := prepend (witness_empty bit [true] scratch (Or.inr rfl)) (discard_all bit [] scratch)
    exact ⟨run.toEvalsTo, run.steps_le_m.trans (by decide)⟩
  | false :: tail =>
    let run := prepend (witness_end bit tail scratch) (discard_all bit tail scratch)
    simpa only [decodeWitness, List.reverse_nil, List.nil_append] using
      (show EvalsToInTime _ _ _ ((false :: tail).length + 2) from
        ⟨run.toEvalsTo, run.steps_le_m.trans (Nat.le_succ _)⟩)
  | true :: b :: tail =>
    simp only [decodeWitness, List.reverse_cons, List.append_assoc, List.singleton_append]
    let run := prepend (witness_bit bit b tail scratch) (readWitness bit tail (b :: scratch))
    exact ⟨run.toEvalsTo, run.steps_le_m.trans (Nat.le_succ _)⟩
termination_by w.length

/-- Preprocessing reconstructs the original verifier input with a linear overhead. -/
private def preprocessAll {M : FinTM2} (bit : Bool → M.Γ M.k₀) (x z : List Bool) :
    EvalsToInTime (wrap M bit).step (initList (wrap M bit) (encodeBitPair (x, z)))
      (some (liftCfg bit (initList M ((encodeBitPair (x, decodeWitness z)).map bit))))
      (2 * (encodeBitPair (x, z)).length + 4) := by
  rw [init_wrap]
  have copy := copyInstance bit x z []
  rw [List.append_nil] at copy
  have read := readWitness bit z (encodeBitsWithEnd x).reverse
  have restore := restore_all bit
    ((decodeWitness z).reverse ++ (encodeBitsWithEnd x).reverse) []
  rw [← List.reverse_append, List.reverse_reverse, List.append_nil] at restore
  change EvalsToInTime _ (preCfg bit .restore [] _ [])
    (some (liftCfg bit (initList M ((encodeBitPair (x, decodeWitness z)).map bit)))) _ at restore
  rw [List.reverse_append] at restore
  let combined := EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ copy read) restore
  refine ⟨combined.toEvalsTo, combined.steps_le_m.trans ?_⟩
  simp only [List.length_append, List.length_reverse, encodeBitPair_length]
  have hx := encodeBitPair_length x []
  simp only [encodeBitPair, List.append_nil, List.length_nil, Nat.add_zero] at hx
  have h := decodeWitness_length z
  omega

/-- Decoding and simulating uses the old verifier bound plus a linear overhead. -/
private def verifierRun {R : List Bool × List Bool → Bool}
    (machine : TM2ComputableInPolyTime encodeBitPair encodeBool R) (x z : List Bool) :
    TM2OutputsInTime (wrap machine.tm machine.inputAlphabet.symm) (encodeBitPair (x, z))
      (some ((encodeBool (R (x, decodeWitness z))).map machine.outputAlphabet.symm))
      (machine.time.eval (encodeBitPair (x, decodeWitness z)).length +
        (2 * (encodeBitPair (x, z)).length + 4)) := by
  let bit := machine.inputAlphabet.symm
  let input := (encodeBitPair (x, decodeWitness z)).map bit
  let out := (encodeBool (R (x, decodeWitness z))).map machine.outputAlphabet.symm
  have oldRun := machine.outputsFun (x, decodeWitness z)
  have simulated : EvalsToInTime (wrap machine.tm bit).step
      (liftCfg bit (initList machine.tm input))
      (some (haltList (wrap machine.tm bit) out))
      (machine.time.eval (encodeBitPair (x, decodeWitness z)).length) := by
    refine ⟨⟨oldRun.steps, ?_⟩, oldRun.steps_le_m⟩
    rw [halt_wrap]
    exact (iterate_lift bit oldRun.steps (some (initList machine.tm input))).trans
      (congrArg (Option.map (liftCfg bit)) oldRun.evals_in_steps)
  exact EvalsToInTime.trans _ _ _ _ _ _ (preprocessAll bit x z) simulated

/-- The padded verifier is polynomial-time on all canonically encoded input pairs. -/
noncomputable def paddedVerifier {R : List Bool × List Bool → Bool}
    (machine : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    TM2ComputableInPolyTime encodeBitPair encodeBool (fun a => R (a.1, decodeWitness a.2)) where
  tm := wrap machine.tm machine.inputAlphabet.symm
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := machine.outputAlphabet
  time := machine.time + 2 * Polynomial.X + 4
  outputsFun := by
    rintro ⟨x, z⟩
    let size := (encodeBitPair (x, z)).length
    change TM2OutputsInTime (wrap machine.tm machine.inputAlphabet.symm)
      (List.map id (encodeBitPair (x, z))) _
      ((machine.time + 2 * Polynomial.X + 4).eval size)
    rw [List.map_id]
    let run := verifierRun machine x z
    refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
    have hsize : (encodeBitPair (x, decodeWitness z)).length ≤ size := by
      dsimp [size]
      rw [encodeBitPair_length, encodeBitPair_length]
      have h := decodeWitness_length z
      omega
    simpa [size, add_assoc] using Nat.add_le_add_right (eval_le machine.time hsize) (2 * size + 4)

/-- The old run takes its original bound on the decoded input plus linear preprocessing. -/
theorem paddedVerifier_runtime {R : List Bool × List Bool → Bool}
    (machine : TM2ComputableInPolyTime encodeBitPair encodeBool R) (x z : List Bool) :
    Nonempty (TM2OutputsInTime (paddedVerifier machine).tm (encodeBitPair (x, z))
      (some ((encodeBool (R (x, decodeWitness z))).map machine.outputAlphabet.symm))
      (machine.time.eval (encodeBitPair (x, decodeWitness z)).length +
        (2 * (encodeBitPair (x, z)).length + 4))) :=
  ⟨verifierRun machine x z⟩

/-- Every NP verifier has an exact-polynomial witness form for the same language. -/
theorem npClass_exactPolynomial {L : List Bool → Bool} (h : L ∈ NPClass) :
    ∃ q : Polynomial ℕ, ∃ S : List Bool × List Bool → Bool,
      IsPolyTimeVerifier S ∧
        ∀ x, L x = true ↔ ∃ z, z.length = q.eval x.length ∧ S (x, z) = true := by
  obtain ⟨p, R, ⟨machine⟩, hL⟩ := h
  refine ⟨2 * p + 1, fun a => R (a.1, decodeWitness a.2), ⟨paddedVerifier machine⟩, fun x => ?_⟩
  exact (hL x).trans (by simpa using
    (exists_padded_witness (fun w => R (x, w)) (p.eval x.length)))

/-- The coefficient sum bounds evaluation after factoring out the highest power. -/
private theorem eval_le_degree (p : Polynomial ℕ) {n : ℕ} (hn : 0 < n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  simp only [Polynomial.eval_eq_sum, Polynomial.sum, one_pow, mul_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)))

/-- The upstream shape dominates any polynomial bound, including at n = 0 and n = 1. -/
theorem exists_monomial_bound (p : Polynomial ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, p.eval n ≤ n ^ d + d := by
  refine ⟨p.natDegree + p.eval 1, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have h := eval_le p hn
    omega
  · have hbase : 1 < n := by omega
    have hcoeff : p.eval 1 ≤ n ^ p.eval 1 := (Nat.lt_pow_self hbase).le
    calc
      p.eval n ≤ p.eval 1 * n ^ p.natDegree := eval_le_degree p (by omega)
      _ ≤ n ^ p.eval 1 * n ^ p.natDegree := Nat.mul_le_mul_right _ hcoeff
      _ = n ^ (p.natDegree + p.eval 1) := by rw [← pow_add, Nat.add_comm]
      _ ≤ _ := Nat.le_add_right _ _

/-- At monomial length, padding preserves the old predicate with its bound explicitly checked. -/
theorem exists_monomialWitness (p : Polynomial ℕ) :
    ∃ d : ℕ, ∀ (n : ℕ) (R : List Bool → Bool),
      (∃ w, w.length ≤ p.eval n ∧ R w = true) ↔
        ∃ z, z.length = n ^ d + d ∧ (decodeWitness z).length ≤ p.eval n ∧
          R (decodeWitness z) = true := by
  obtain ⟨d, hd⟩ := exists_monomial_bound (2 * p + 1)
  refine ⟨d, fun n R => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hR⟩
    have hsize : 2 * w.length + 1 ≤ n ^ d + d := by
      have h : 2 * p.eval n + 1 ≤ n ^ d + d := by simpa using hd n
      omega
    exact ⟨padWitness (n ^ d + d) w, padWitness_length _ w hsize, by
      simpa only [padWitness, decodeWitness_encode] using And.intro hw hR⟩
  · rintro ⟨z, _, hz, hR⟩
    exact ⟨decodeWitness z, hz, hR⟩

end OMA.S_opg_p_vs_np.WitnessNormalForm

#print axioms OMA.S_opg_p_vs_np.WitnessNormalForm.paddedVerifier
#print axioms OMA.S_opg_p_vs_np.WitnessNormalForm.paddedVerifier_runtime
#print axioms OMA.S_opg_p_vs_np.WitnessNormalForm.npClass_exactPolynomial
#print axioms OMA.S_opg_p_vs_np.WitnessNormalForm.exists_monomial_bound
#print axioms OMA.S_opg_p_vs_np.WitnessNormalForm.exists_monomialWitness
