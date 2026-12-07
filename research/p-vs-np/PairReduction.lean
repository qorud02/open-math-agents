import ManyOneReductions
import PairVerifier
import Control

/-!
# Lift a polynomial-time bitstring map to the first component of a pair

AI agents by Baris Ari

Decode the instance onto a scratch stack and reverse it onto the reduction's
input stack. The canonical witness suffix stays on the wrapper's raw stack.
After the reduction halts, reverse its output onto the scratch stack and push
the self-delimiting instance encoding in front of the untouched witness.
-/

namespace OMA.S_opg_p_vs_np

open Computability Function StateTransition Turing
open LengthGate.Code (prepend widen)

namespace PairReduction

noncomputable section

private inductive Phase
  | read | restore | collect | emit
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.read, .restore, .collect, .emit}
  complete x := by cases x <;> simp

private abbrev Key (M : FinTM2) := Bool ⊕ M.K
private abbrev Label (M : FinTM2) := Phase ⊕ M.Λ
private abbrev Local (M : FinTM2) := Option Bool × M.σ
private abbrev raw {M : FinTM2} : Key M := .inl false
private abbrev rev {M : FinTM2} : Key M := .inl true

private abbrev Alphabet (M : FinTM2) : Key M → Type
  | .inl _ => Bool
  | .inr k => M.Γ k

private abbrev Stmt (M : FinTM2) := TM2.Stmt (Alphabet M) (Label M) (Local M)

/-- Translate the reduction's program and redirect its halt to the output pass. -/
private def liftStmt {M : FinTM2} : M.Stmt → Stmt M
  | .push k f q => .push (.inr k) (fun s => f s.2) (liftStmt q)
  | .peek k f q => .peek (.inr k) (fun s b => (s.1, f s.2 b)) (liftStmt q)
  | .pop k f q => .pop (.inr k) (fun s b => (s.1, f s.2 b)) (liftStmt q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftStmt q)
  | .branch f p q => .branch (fun s => f s.2) (liftStmt p) (liftStmt q)
  | .goto f => .goto (fun s => .inr (f s.2))
  | .halt => .goto (fun _ => .inl .collect)

private abbrev popBit {M : FinTM2} (k : Key M) (decode : Alphabet M k → Bool)
    (q : Stmt M) : Stmt M := .pop k (fun s b => (b.map decode, s.2)) q

private abbrev bit {M : FinTM2} (s : Local M) : Bool := s.1.getD false

private abbrev reset {M : FinTM2} (q : Stmt M) : Stmt M :=
  .load (fun s => (none, s.2)) q

private abbrev jump {M : FinTM2} (l : Label M) : Stmt M := .goto (fun _ => l)

/-- Each wrapper transition processes one instance bit or ends a pass. -/
private def wrapperStmt {M : FinTM2} (encode : Bool → M.Γ M.k₀) (decode : M.Γ M.k₁ → Bool) :
    Phase → Stmt M
  | .read => popBit raw id (.branch bit
      (popBit raw id (.push rev bit (reset (jump (.inl .read)))))
      (reset (jump (.inl .restore))))
  | .restore => popBit rev id (.branch (fun s => s.1.isSome)
      (.push (.inr M.k₀) (fun s => encode (bit s)) (reset (jump (.inl .restore))))
      (jump (.inr M.main)))
  | .collect => popBit (.inr M.k₁) decode (.branch (fun s => s.1.isSome)
      (.push rev bit (reset (jump (.inl .collect))))
      (.push raw (fun _ => false) (jump (.inl .emit))))
  | .emit => popBit rev id (.branch (fun s => s.1.isSome)
      (.push raw bit (.push raw (fun _ => true) (reset (jump (.inl .emit))))) .halt)

/-- The wrapper uses two additional Boolean stacks. -/
private abbrev wrap (M : FinTM2) (encode : Bool → M.Γ M.k₀) (decode : M.Γ M.k₁ → Bool) :
    FinTM2 where
  K := Key M
  kFin := letI := M.kFin; inferInstanceAs (Fintype (Key M))
  k₀ := raw
  k₁ := raw
  Γ := Alphabet M
  Λ := Label M
  main := .inl .read
  ΛFin := letI := M.ΛFin; inferInstanceAs (Fintype (Label M))
  σ := Local M
  initialState := (none, M.initialState)
  σFin := letI := M.σFin; inferInstanceAs (Fintype (Local M))
  m := Sum.elim (wrapperStmt encode decode) (fun l => liftStmt (M.m l))

private abbrev Store (M : FinTM2) := ∀ k, List (M.Γ k)

private def extendStore {M : FinTM2} (input scratch : List Bool) (s : Store M) :
    ∀ k : Key M, List (Alphabet M k)
  | .inl false => input
  | .inl true => scratch
  | .inr k => s k

/-- Read the raw input and witness stack. -/
@[simp] private theorem read_raw {M : FinTM2} (a b : List Bool) (s : Store M) :
    extendStore a b s raw = a := rfl

/-- Read the temporary reversal stack. -/
@[simp] private theorem read_rev {M : FinTM2} (a b : List Bool) (s : Store M) :
    extendStore a b s rev = b := rfl

/-- Read a reduction stack through its embedded key. -/
@[simp] private theorem read_old {M : FinTM2} (a b : List Bool) (s : Store M) (k : M.K) :
    extendStore a b s (.inr k) = s k := rfl

/-- Updating the raw stack leaves the other stacks intact. -/
@[simp] private theorem write_raw {M : FinTM2} (a b c : List Bool) (s : Store M) :
    update (extendStore a b s) raw c = extendStore c b s := by
  funext k
  rcases k with (_ | _) | k <;> simp [extendStore, raw, update]

/-- Updating the reversal stack leaves the other stacks intact. -/
@[simp] private theorem write_rev {M : FinTM2} (a b c : List Bool) (s : Store M) :
    update (extendStore a b s) rev c = extendStore a c s := by
  funext k
  rcases k with (_ | _) | k <;> simp [extendStore, rev, update]

/-- Updating a reduction stack preserves the wrapper's two Boolean stacks. -/
@[simp] private theorem write_old {M : FinTM2} (a b : List Bool) (s : Store M)
    (k : M.K) (v : List (M.Γ k)) :
    update (extendStore a b s) (.inr k) v = extendStore a b (update s k v) := by
  funext j
  rcases j with (_ | _) | j
  · simp [extendStore, update]
  · simp [extendStore, update]
  · by_cases h : j = k
    · subst j; simp
    · rw [update_of_ne (by simpa using h)]
      simp [update_of_ne h]

private abbrev only {M : FinTM2} (k : M.K) (xs : List (M.Γ k)) : Store M :=
  update (fun _ => []) k xs

/-- Storing an empty word in the empty store preserves it. -/
private theorem only_empty {M : FinTM2} (k : M.K) : only k [] = (fun _ => []) := by
  exact update_eq_self k (fun _ => [])

/-- At entry, the input is the reduction's sole populated stack. -/
private theorem start_store (M : FinTM2) (xs : List (M.Γ M.k₀)) :
    (initList M xs).stk = only M.k₀ xs := by
  funext k
  by_cases h : k = M.k₀
  · subst k; simp [initList]
  · simp [initList, h]

/-- At a clean halt, the output is the reduction's sole populated stack. -/
private theorem halt_store (M : FinTM2) (xs : List (M.Γ M.k₁)) :
    (haltList M xs).stk = only M.k₁ xs := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList, h]

variable {M : FinTM2} (enc : Bool → M.Γ M.k₀) (dec : M.Γ M.k₁ → Bool)

private abbrev boundary (l : Option (Label M)) (a b : List Bool) (s : Store M) :
    (wrap M enc dec).Cfg := ⟨l, (none, M.initialState), extendStore a b s⟩

private abbrev pass (p : Phase) (a b : List Bool) (s : Store M) : (wrap M enc dec).Cfg :=
  boundary enc dec (some (.inl p)) a b s

private abbrev run (a b : (wrap M enc dec).Cfg) (n : ℕ) :=
  EvalsToInTime (wrap M enc dec).step a (some b) n

/-- The saved witness is a frame around every configuration of the reduction. -/
private def liftCfg (w : List Bool) (c : M.Cfg) : (wrap M enc dec).Cfg :=
  ⟨some (c.l.elim (.inl .collect) Sum.inr), (none, c.var), extendStore w [] c.stk⟩

/-- The translated statement acts only on the original reduction stacks. -/
private theorem lift_correct (w : List Bool) (q : M.Stmt) (v : M.σ) (s : Store M) :
    TM2.stepAux (liftStmt q) (none, v) (extendStore w [] s) =
      liftCfg enc dec w (TM2.stepAux q v s) := by
  change TM2.Stmt M.Γ M.Λ M.σ at q
  induction q generalizing v s with
  | push k f q ih => simpa only [liftStmt, TM2.stepAux, read_old, write_old] using ih _ _
  | peek k f q ih => simpa only [liftStmt, TM2.stepAux, read_old] using ih _ _
  | pop k f q ih => simpa only [liftStmt, TM2.stepAux, read_old, write_old] using ih _ _
  | load f q ih => exact ih _ _
  | branch f p q ihp ihq =>
    cases h : f v <;> (simp [liftStmt, h, ihp, ihq]; rfl)
  | goto _ | halt => rfl

/-- Successful transitions are simulated one for one, including the transition to halt. -/
private theorem lift_step (w : List Bool) {a b : M.Cfg} (h : M.step a = some b) :
    (wrap M enc dec).step (liftCfg enc dec w a) = some (liftCfg enc dec w b) := by
  rcases a with ⟨_ | l, v, s⟩
  · cases h
  · obtain rfl : TM2.stepAux (M.m l) v s = b := Option.some.inj h
    exact congrArg some (lift_correct enc dec w (M.m l) v s)

/-- Lift all successful transitions of a finite run. -/
private theorem lift_iterate (w : List Bool) {a b : M.Cfg} (t : ℕ)
    (h : (flip bind M.step)^[t] (some a) = some b) :
    (flip bind (wrap M enc dec).step)^[t] (some (liftCfg enc dec w a)) =
      some (liftCfg enc dec w b) := by
  induction t generalizing b with
  | zero => simpa using congrArg (Option.map (liftCfg enc dec w)) h
  | succ t ih =>
    rw [iterate_succ_apply'] at h ⊢
    cases hc : (flip bind M.step)^[t] (some a) with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [ih hc]
      exact lift_step enc dec w (by rw [hc] at h; exact h)

/-- Lift a bounded run, stopping at the start of the output pass. -/
private def liftRun (w : List Bool) {a b : M.Cfg} {n : ℕ}
    (r : EvalsToInTime M.step a (some b) n) :
    run enc dec (liftCfg enc dec w a) (liftCfg enc dec w b) n :=
  ⟨⟨r.steps, lift_iterate enc dec w _ r.evals_in_steps⟩, r.steps_le_m⟩

/-- The initial machine configuration enters the reading pass with empty scratch stacks. -/
private theorem boot (a : List Bool) :
    initList (wrap M enc dec) a = pass enc dec .read a [] (fun _ => []) := by
  unfold initList
  congr 1
  funext k
  rcases k with (_ | _) | k <;> rfl

/-- The final machine configuration holds its result on the raw stack. -/
private theorem finish (a : List Bool) :
    haltList (wrap M enc dec) a = boundary enc dec none a [] (fun _ => []) := by
  unfold haltList
  congr 1
  funext k
  rcases k with (_ | _) | k <;> rfl

/-- Read the self-delimiting prefix, leaving the raw witness suffix in place. -/
private def readAll (x w scratch : List Bool) :
    run enc dec (pass enc dec .read (encodeBitsWithEnd x ++ w) scratch (fun _ => []))
      (pass enc dec .restore w (x.reverse ++ scratch) (fun _ => [])) (x.length + 1) := by
  induction x generalizing scratch with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapperStmt, encodeBitsWithEnd]
    rfl
  | cons b x ih =>
    have step : (wrap M enc dec).step
        (pass enc dec .read (encodeBitsWithEnd (b :: x) ++ w) scratch (fun _ => [])) =
        some (pass enc dec .read (encodeBitsWithEnd x ++ w) (b :: scratch) (fun _ => [])) := by
      simp [wrapperStmt, encodeBitsWithEnd]
      rfl
    simpa [run, List.reverse_cons, List.append_assoc] using prepend step (ih (b :: scratch))

/-- Move the decoded instance to the reduction's input in its original order. -/
private def restoreAll (w scratch : List Bool) (acc : List (M.Γ M.k₀)) :
    run enc dec (pass enc dec .restore w scratch (only M.k₀ acc))
      (liftCfg enc dec w (initList M (scratch.reverse.map enc ++ acc))) (scratch.length + 1) := by
  induction scratch generalizing acc with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapperStmt, liftCfg, start_store]
    rfl
  | cons b scratch ih =>
    have step : (wrap M enc dec).step (pass enc dec .restore w (b :: scratch) (only M.k₀ acc)) =
        some (pass enc dec .restore w scratch (only M.k₀ (enc b :: acc))) := by
      simp [wrapperStmt]
      rfl
    simpa [run, List.reverse_cons, List.append_assoc] using prepend step (ih (enc b :: acc))

/-- Empty the reduction's output stack and write the new terminating marker. -/
private def collectAll (w scratch : List Bool) (xs : List (M.Γ M.k₁)) :
    run enc dec (pass enc dec .collect w scratch (only M.k₁ xs))
      (pass enc dec .emit (false :: w) ((xs.map dec).reverse ++ scratch) (fun _ => []))
      (xs.length + 1) := by
  induction xs generalizing scratch with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapperStmt]
    rfl
  | cons a xs ih =>
    have step : (wrap M enc dec).step (pass enc dec .collect w scratch (only M.k₁ (a :: xs))) =
        some (pass enc dec .collect w (dec a :: scratch) (only M.k₁ xs)) := by
      simp [wrapperStmt]
      rfl
    simpa [run, List.reverse_cons, List.append_assoc] using prepend step (ih (dec a :: scratch))

private def markBits : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: markBits xs

/-- Adding a marker before each bit distributes over concatenation. -/
private theorem mark_append (xs ys : List Bool) :
    markBits (xs ++ ys) = markBits xs ++ markBits ys := by
  induction xs <;> simp [markBits, *]

/-- The markers and terminator produce exactly the canonical encoding. -/
private theorem mark_end (xs w : List Bool) :
    markBits xs ++ false :: w = encodeBitsWithEnd xs ++ w := by
  induction xs <;> simp [markBits, encodeBitsWithEnd, *]

/-- Rebuild the encoded instance in front of the witness and halt with clean stacks. -/
private def emitAll (acc scratch : List Bool) :
    run enc dec (pass enc dec .emit acc scratch (fun _ => []))
      (haltList (wrap M enc dec) (markBits scratch.reverse ++ acc)) (scratch.length + 1) := by
  induction scratch generalizing acc with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapperStmt, markBits, finish]
    rfl
  | cons b scratch ih =>
    have step : (wrap M enc dec).step (pass enc dec .emit acc (b :: scratch) (fun _ => [])) =
        some (pass enc dec .emit (true :: b :: acc) scratch (fun _ => [])) := by
      simp [wrapperStmt]
      rfl
    simpa [run, List.reverse_cons, mark_append, markBits, List.append_assoc] using
      prepend step (ih (true :: b :: acc))

variable {f : List Bool → List Bool}

/-- Evaluation on natural numbers is monotone in the input length. -/
theorem eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  simp only [Polynomial.eval_eq_sum, Polynomial.sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

/-- An explicit budget in the length of the canonical input pair. -/
def timeBound (F : TM2ComputableInPolyTime id id f) : Polynomial ℕ :=
  Polynomial.X + F.time + 2 * outputBound F.tm F.time + 3

/-- The transducer maps `(x, w)` to `(f x, w)` under the canonical pair encoding. -/
def computes (F : TM2ComputableInPolyTime id id f) :
    TM2ComputableInPolyTime encodeBitPair encodeBitPair (fun a => (f a.1, a.2)) where
  tm := wrap F.tm F.inputAlphabet.symm F.outputAlphabet
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timeBound F
  outputsFun := by
    rintro ⟨x, w⟩
    simp only [Equiv.refl, List.map_id]
    let enc := F.inputAlphabet.symm
    let dec := F.outputAlphabet
    let out := (f x).map dec.symm
    change run enc dec (initList (wrap F.tm enc dec) (encodeBitPair (x, w)))
      (haltList (wrap F.tm enc dec) (encodeBitPair (f x, w)))
      ((timeBound F).eval (encodeBitPair (x, w)).length)
    have read := readAll enc dec x w []
    rw [List.append_nil] at read
    have restore := restoreAll enc dec w x.reverse []
    rw [List.reverse_reverse, List.append_nil, List.length_reverse, only_empty] at restore
    have simulate := liftRun enc dec w (F.outputsFun x)
    have ending : liftCfg enc dec w (haltList F.tm out) =
        pass enc dec .collect w [] (only F.tm.k₁ out) := by
      unfold liftCfg
      rw [halt_store]
      rfl
    change run enc dec (liftCfg enc dec w (initList F.tm (x.map enc)))
      (liftCfg enc dec w (haltList F.tm out)) (F.time.eval x.length) at simulate
    rw [ending] at simulate
    have collect := collectAll enc dec w [] out
    have hout : out.map dec = f x := by simp [out, dec, List.map_map, Function.comp_def]
    rw [List.append_nil, hout, show out.length = (f x).length by simp [out]] at collect
    have emit := emitAll enc dec (false :: w) (f x).reverse
    rw [List.reverse_reverse, List.length_reverse, mark_end] at emit
    rw [boot]
    refine widen (EvalsToInTime.trans _ _ _ _ _ _ read (EvalsToInTime.trans _ _ _ _ _ _
      restore (EvalsToInTime.trans _ _ _ _ _ _ simulate
        (EvalsToInTime.trans _ _ _ _ _ _ collect emit)))) ?_
    let n := (encodeBitPair (x, w)).length
    have hlen : n = 2 * x.length + 1 + w.length := encodeBitPair_length x w
    have hx : x.length ≤ n := by omega
    have ht : F.time.eval x.length ≤ F.time.eval n := eval_mono F.time hx
    have hy : (f x).length ≤ (outputBound F.tm F.time).eval n := by
      apply Nat.le_trans _ (eval_mono _ hx)
      simpa [outputBound] using encoded_output_length_le F x
    change _ ≤ (timeBound F).eval n
    simp [timeBound]
    omega

/-- The certified transducer uses the stated polynomial budget. -/
theorem computes_time (F : TM2ComputableInPolyTime id id f) :
    (computes F).time = timeBound F := rfl

end
end PairReduction
end OMA.S_opg_p_vs_np

#print axioms OMA.S_opg_p_vs_np.PairReduction.computes
#print axioms OMA.S_opg_p_vs_np.PairReduction.computes_time
