import OMAStatements.S_opg_p_vs_np

/-!
# Verifiers for deterministic polynomial-time bitstring decisions

AI agents by Baris Ari

Read the first component into a scratch stack, discard the witness, and reverse the
scratch stack onto the old input stack. Then simulate the original decision machine
one step at a time with both extra stacks empty. Each restored bit takes one transition,
so the entire preprocessing pass takes at most the encoded length plus two transitions.
-/

namespace OMA.S_opg_p_vs_np

open Computability Function StateTransition Turing Turing.TM2.Stmt

private inductive Phase
  | read | discard | restore
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.read, .discard, .restore}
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

/-- The preprocess decodes, clears and reverses the input in three passes. -/
private def preprocess {M : FinTM2} (bit : Bool → M.Γ M.k₀) : Phase → WrappedStmt M
  | .read =>
    .pop raw (fun s b => (b, s.2))
      (.branch (fun s => s.1.getD false)
        (.pop raw (fun s b => (b, s.2))
          (.push rev (fun s => s.1.getD false)
            (.load (fun s => (none, s.2)) (.goto (fun _ => .inl .read)))))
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
  main := .inl .read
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
    initList (wrap M bit) input = preCfg bit .read input [] [] := by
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

/-- One reading step consumes a marker and a bit. -/
private theorem read_bit {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (b : Bool) (input scratch : List Bool) :
    (wrap M bit).step (preCfg bit .read (true :: b :: input) scratch []) =
      some (preCfg bit .read input (b :: scratch) []) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

/-- The terminating marker starts the witness-discarding phase. -/
private theorem read_end {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (input scratch : List Bool) :
    (wrap M bit).step (preCfg bit .read (false :: input) scratch []) =
      some (preCfg bit .discard input scratch []) := by
  simp [FinTM2.step, preCfg, wrap, preprocess]
  rfl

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

/-- Decode the first bitstring onto the scratch stack in reverse order. -/
private def read_all {M : FinTM2} (bit : Bool → M.Γ M.k₀)
    (x w scratch : List Bool) :
    EvalsToInTime (wrap M bit).step
      (preCfg bit .read (encodeBitsWithEnd x ++ w) scratch [])
      (some (preCfg bit .discard w (x.reverse ++ scratch) [])) (x.length + 1) := by
  induction x generalizing scratch with
  | nil =>
    exact prepend (read_end bit w scratch) (EvalsToInTime.refl _ _)
  | cons b x ih =>
    simpa [encodeBitsWithEnd, List.reverse_cons, List.append_assoc] using
      prepend (read_bit bit b (encodeBitsWithEnd x ++ w) scratch) (ih (b :: scratch))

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

/-- On a valid pair, preprocessing needs at most its encoded length plus two steps. -/
private def preprocess_all {M : FinTM2} (bit : Bool → M.Γ M.k₀) (x w : List Bool) :
    EvalsToInTime (wrap M bit).step (initList (wrap M bit) (encodeBitPair (x, w)))
      (some (liftCfg bit (initList M (x.map bit)))) ((encodeBitPair (x, w)).length + 2) := by
  rw [init_wrap]
  have read := read_all bit x w []
  rw [List.append_nil] at read
  have restore := restore_all bit x.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at restore
  have combined := EvalsToInTime.trans _ _ _ _ _ _
    (EvalsToInTime.trans _ _ _ _ _ _ read (discard_all bit w x.reverse)) restore
  refine ⟨combined.toEvalsTo, combined.steps_le_m.trans ?_⟩
  rw [encodeBitPair_length]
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

/-- The simulation uses the decider's bound on the decoded input plus the preprocessing time. -/
private def verifierRun {L : List Bool → Bool}
    (machine : TM2ComputableInPolyTime id encodeBool L) (x w : List Bool) :
    TM2OutputsInTime (wrap machine.tm machine.inputAlphabet.symm) (encodeBitPair (x, w))
      (some ((encodeBool (L x)).map machine.outputAlphabet.symm))
      (machine.time.eval x.length + ((encodeBitPair (x, w)).length + 2)) := by
  let bit := machine.inputAlphabet.symm
  let out := (encodeBool (L x)).map machine.outputAlphabet.symm
  have oldRun := machine.outputsFun x
  have simulated : EvalsToInTime (wrap machine.tm bit).step
      (liftCfg bit (initList machine.tm (x.map bit)))
      (some (haltList (wrap machine.tm bit) out)) (machine.time.eval x.length) := by
    refine ⟨⟨oldRun.steps, ?_⟩, oldRun.steps_le_m⟩
    rw [halt_wrap]
    exact (iterate_lift bit oldRun.steps (some (initList machine.tm (x.map bit)))).trans
      (congrArg (Option.map (liftCfg bit)) oldRun.evals_in_steps)
  exact EvalsToInTime.trans _ _ _ _ _ _ (preprocess_all bit x w) simulated

/-- A deterministic polynomial-time decider gives a verifier which ignores its witness. -/
noncomputable def firstComponentVerifier {L : List Bool → Bool}
    (machine : TM2ComputableInPolyTime id encodeBool L) :
    TM2ComputableInPolyTime encodeBitPair encodeBool (fun a => L a.1) where
  tm := wrap machine.tm machine.inputAlphabet.symm
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := machine.outputAlphabet
  time := machine.time + Polynomial.X + 2
  outputsFun := by
    rintro ⟨x, w⟩
    let bit := machine.inputAlphabet.symm
    let out := (encodeBool (L x)).map machine.outputAlphabet.symm
    let size := (encodeBitPair (x, w)).length
    change TM2OutputsInTime (wrap machine.tm bit) (List.map id (encodeBitPair (x, w)))
      (some out) ((machine.time + Polynomial.X + 2).eval size)
    rw [List.map_id]
    let run := verifierRun machine x w
    refine ⟨run.toEvalsTo, run.steps_le_m.trans ?_⟩
    have hx : x.length ≤ size := by
      dsimp [size]
      rw [encodeBitPair_length]
      omega
    simpa [size, add_assoc] using Nat.add_le_add_right (eval_le machine.time hx) (size + 2)

/-- On the pair `(x, w)`, only the preprocessing overhead depends on the witness length. -/
theorem firstComponentVerifier_runtime {L : List Bool → Bool}
    (machine : TM2ComputableInPolyTime id encodeBool L) (x w : List Bool) :
    Nonempty (TM2OutputsInTime (firstComponentVerifier machine).tm (encodeBitPair (x, w))
      (some ((encodeBool (L x)).map machine.outputAlphabet.symm))
      (machine.time.eval x.length + ((encodeBitPair (x, w)).length + 2))) :=
  ⟨verifierRun machine x w⟩

/-- In the canonical Left to Solve model, every language in P belongs to NP. -/
theorem pClass_subset_npClass : PClass ⊆ NPClass := by
  intro L hL
  obtain ⟨machine⟩ := hL
  refine ⟨0, fun a => L a.1, ⟨firstComponentVerifier machine⟩, fun x => ?_⟩
  simp

/-- The separation target now amounts to finding a language in NP outside P. -/
theorem pClass_ne_npClass_iff :
    PClass ≠ NPClass ↔ ∃ L, L ∈ NPClass ∧ L ∉ PClass := by
  classical
  constructor
  · intro ne
    by_contra! h
    exact ne (Set.Subset.antisymm pClass_subset_npClass (fun L hL => h L hL))
  · rintro ⟨L, hNP, hP⟩ eq
    exact hP (eq.symm ▸ hNP)

end OMA.S_opg_p_vs_np

#print axioms OMA.S_opg_p_vs_np.encodeBitPair_length
#print axioms OMA.S_opg_p_vs_np.firstComponentVerifier
#print axioms OMA.S_opg_p_vs_np.firstComponentVerifier_runtime
#print axioms OMA.S_opg_p_vs_np.pClass_subset_npClass
#print axioms OMA.S_opg_p_vs_np.pClass_ne_npClass_iff
