import OMAStatements.S_opg_p_vs_np

/-!
# Structured control for finite Boolean-stack TM2 programs

AI agents by Baris Ari

Each program point has a finite label. Sequencing joins the exits and entrances of
subprograms, and a loop tests for an empty stack before its next iteration.
-/

namespace OMA.S_opg_p_vs_np.LengthGate

open Function StateTransition Turing

abbrev Stacks (K : Type) := K → List Bool
abbrev Local := Option Bool
abbrev Stmt (K Λ : Type) := TM2.Stmt (fun _ : K => Bool) Λ Local
abbrev Cfg (K Λ : Type) := TM2.Cfg (fun _ : K => Bool) Λ Local

/-- Instructions ending at a supplied next label, sequencing, and stack-tested loops. -/
inductive Code (K : Type) where
  | atom (stmt : {Λ : Type} → Λ → Stmt K Λ)
  | seq (first next : Code K)
  | loop (test : K) (body : Code K)

namespace Code

variable {K Λ : Type}

/-- The static instruction locations of a structured program. -/
def Label : Code K → Type
  | .atom _ => Unit
  | .seq a b => Sum a.Label b.Label
  | .loop _ a => Option a.Label

/-- Every program has finitely many instruction locations. -/
@[instance_reducible]
def labelFintype : (a : Code K) → Fintype a.Label
  | .atom _ => inferInstanceAs (Fintype Unit)
  | .seq a b =>
    letI := a.labelFintype
    letI := b.labelFintype
    inferInstanceAs (Fintype (Sum a.Label b.Label))
  | .loop _ a =>
    letI := a.labelFintype
    inferInstanceAs (Fintype (Option a.Label))

/-- The first instruction location of a program. -/
@[simp]
def entry : (a : Code K) → a.Label
  | .atom _ => ()
  | .seq a _ => .inl a.entry
  | .loop _ _ => none

/-- Compile a program in an enclosing machine with a specified exit label. -/
def compile : (a : Code K) → (a.Label → Λ) → Λ → a.Label → Stmt K Λ
  | .atom s, _, exit, _ => s exit
  | .seq a b, atLabel, _, .inl l =>
    a.compile (atLabel ∘ Sum.inl) (atLabel (.inr b.entry)) l
  | .seq _ b, atLabel, exit, .inr l => b.compile (atLabel ∘ Sum.inr) exit l
  | .loop k a, atLabel, exit, none =>
    .peek k (fun _ x => x) (.branch Option.isSome
      (.load (fun _ => none) (.goto (fun _ => atLabel (some a.entry))))
      (.goto (fun _ => exit)))
  | .loop _ a, atLabel, _, some l => a.compile (atLabel ∘ some) (atLabel none) l

/-- The enclosing machine implements the program at the given instruction locations. -/
def Embedded (a : Code K) (m : Λ → Stmt K Λ) (atLabel : a.Label → Λ) (exit : Λ) : Prop :=
  ∀ l, m (atLabel l) = a.compile atLabel exit l

/-- The boundary of an instruction or subprogram has an empty local register. -/
def cfg (label : Λ) (s : Stacks K) : Cfg K Λ := ⟨some label, none, s⟩

variable [DecidableEq K]

/-- A bounded run between two program boundaries. -/
abbrev Run (m : Λ → Stmt K Λ) (src dst : Λ) (s t : Stacks K) (n : ℕ) :=
  EvalsToInTime (TM2.step m) (cfg src s) (some (cfg dst t)) n

/-- Add a known transition to the front of a bounded run. -/
def prepend {α : Type} {step : α → Option α} {a b : α} {c : Option α} {n : ℕ}
    (h : step a = some b) (rest : EvalsToInTime step b c n) :
    EvalsToInTime step a c (n + 1) where
  steps := rest.steps + 1
  evals_in_steps := by
    rw [iterate_succ_apply]
    exact (congrArg _ h).trans rest.evals_in_steps
  steps_le_m := Nat.succ_le_succ rest.steps_le_m

/-- Increase a certified time bound. -/
def widen {α : Type} {step : α → Option α} {a : α} {b : Option α} {n m : ℕ}
    (r : EvalsToInTime step a b n) (h : n ≤ m) : EvalsToInTime step a b m :=
  ⟨r.toEvalsTo, r.steps_le_m.trans h⟩

/-- Compose two bounded runs at their common boundary. -/
def join {m : Λ → Stmt K Λ} {a b c : Λ} {s t u : Stacks K} {n p : ℕ}
    (r : Run m a b s t n) (q : Run m b c t u p) : Run m a c s u (n + p) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ r q

omit [DecidableEq K] in
/-- The left subprogram exits at the entry of the right subprogram. -/
theorem first {a b : Code K} {m : Λ → Stmt K Λ} {f : (a.seq b).Label → Λ} {exit : Λ}
    (h : (a.seq b).Embedded m f exit) :
    a.Embedded m (f ∘ Sum.inl) (f (.inr b.entry)) := fun l => h (.inl l)

omit [DecidableEq K] in
/-- The right subprogram exits at the exit of the whole sequence. -/
theorem next {a b : Code K} {m : Λ → Stmt K Λ} {f : (a.seq b).Label → Λ} {exit : Λ}
    (h : (a.seq b).Embedded m f exit) :
    b.Embedded m (f ∘ Sum.inr) exit := fun l => h (.inr l)

omit [DecidableEq K] in
/-- The loop body exits at the loop test. -/
theorem body {a : Code K} {k : K} {m : Λ → Stmt K Λ} {f : (loop k a).Label → Λ} {exit : Λ}
    (h : (loop k a).Embedded m f exit) : a.Embedded m (f ∘ some) (f none) :=
  fun l => h (some l)

/-- An instruction with the given single-step effect gives a bounded run. -/
def single {m : Λ → Stmt K Λ} {a b : Λ} {s t : Stacks K}
    (h : TM2.step m (cfg a s) = some (cfg b t)) : Run m a b s t 1 :=
  prepend h (EvalsToInTime.refl _ _)

/-- An empty test stack exits the loop. -/
def stop {a : Code K} {k : K} {m : Λ → Stmt K Λ} {f : (loop k a).Label → Λ} {exit : Λ}
    (h : (loop k a).Embedded m f exit) {s : Stacks K} (empty : s k = []) :
    Run m (f none) exit s s 1 := by
  apply single
  simp [cfg, h none, compile, empty]

/-- A nonempty test stack enters the body and rejoins the loop. -/
def more {a : Code K} {k : K} {m : Λ → Stmt K Λ} {f : (loop k a).Label → Λ} {exit : Λ}
    (h : (loop k a).Embedded m f exit) {s t u : Stacks K} {n p : ℕ} (ne : s k ≠ [])
    (step : Run m (f (some a.entry)) (f none) s t n)
    (rest : Run m (f none) exit t u p) :
    Run m (f none) exit s u (n + p + 1) := by
  apply prepend _ (join step rest)
  cases hs : s k with
  | nil => contradiction
  | cons b tail => simp [cfg, h none, compile, hs]

/-- Clear a named stack. -/
def drain (k : K) : Code K :=
  .loop k (.atom fun exit => .pop k (fun _ _ => none) (.goto (fun _ => exit)))

/-- Clearing a stack leaves every other stack unchanged. -/
def runDrain {m : Λ → Stmt K Λ} (k : K) {f : (drain k).Label → Λ} {exit : Λ}
    (h : (drain k).Embedded m f exit) (s : Stacks K) (xs : List Bool) (hs : s k = xs) :
    Run m (f none) exit s (update s k []) (2 * xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    have hup : update s k [] = s := by rw [← hs, update_eq_self]
    simpa [hup] using stop h hs
  | cons b xs ih =>
    have hl := (body h) ()
    change m (f (some ())) = _ at hl
    simp only [compile] at hl
    have step : Run m (f (some ())) (f none) s (update s k xs) 1 := by
      apply single
      simp [cfg, hl, hs]
    have run := more h (by simp [hs]) step (ih (update s k xs) (by simp))
    simp only [update_idem] at run
    exact widen run (by simp only [List.length_cons]; omega)

/-- Reverse one stack onto another. -/
def transfer (src dst : K) : Code K :=
  .loop src (.atom fun exit =>
    .pop src (fun _ b => b) (.push dst (fun b => b.getD false)
      (.load (fun _ => none) (.goto (fun _ => exit)))))

/-- Transfer reverses the source onto the destination, preserving all other stacks. -/
def runTransfer {m : Λ → Stmt K Λ} (src dst : K) (hne : src ≠ dst)
    {f : (transfer src dst).Label → Λ} {exit : Λ} (h : (transfer src dst).Embedded m f exit)
    (s : Stacks K) (xs : List Bool) (hs : s src = xs) :
    Run m (f none) exit s (update (update s src []) dst (xs.reverse ++ s dst))
      (2 * xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    have hup : update s src [] = s := by rw [← hs, update_eq_self]
    simpa [hup] using stop h hs
  | cons b xs ih =>
    let s' := update (update s src xs) dst (b :: s dst)
    have hl := (body h) ()
    change m (f (some ())) = _ at hl
    simp only [compile] at hl
    have step : Run m (f (some ())) (f none) s s' 1 := by
      apply single
      simp [cfg, hl, hs, s', update_of_ne hne.symm]
    have run := more h (by simp [hs]) step
      (ih s' (by simp [s', update_of_ne hne]))
    have hMove : update (update s' src []) dst (xs.reverse ++ s' dst) =
        update (update s src []) dst ((b :: xs).reverse ++ s dst) := by
      have hd : s' dst = b :: s dst := by simp [s']
      rw [hd]
      dsimp only [s']
      rw [update_comm hne.symm (b :: s dst) [] (update s src xs), update_idem, update_idem]
      simp [List.reverse_cons, List.append_assoc]
    simpa only [hMove] using
      widen run (show 1 + (2 * xs.length + 1) + 1 ≤ 2 * (b :: xs).length + 1 by
        simp only [List.length_cons]; omega)

/-- Clear a fixed list of stacks. -/
def drainAll : List K → Code K
  | [] => .atom fun exit => .goto (fun _ => exit)
  | k :: ks => (drain k).seq (drainAll ks)

/-- Stack contents and time bound after clearing a fixed list of stacks. -/
def drained : List K → Stacks K → Stacks K × ℕ
  | [], s => (s, 1)
  | k :: ks, s =>
    let rest := drained ks (update s k [])
    (rest.1, 2 * (s k).length + 1 + rest.2)

/-- Every stack in the fixed list is cleared by a certified run. -/
def runDrainAll {m : Λ → Stmt K Λ} (ks : List K)
    {f : (drainAll ks).Label → Λ} {exit : Λ} (h : (drainAll ks).Embedded m f exit)
    (s : Stacks K) :
    Run m (f (drainAll ks).entry) exit s (drained ks s).1 (drained ks s).2 := by
  induction ks generalizing exit s with
  | nil =>
    have hl := h ()
    simp only [drainAll, compile] at hl
    apply single
    simp [cfg, drainAll, drained, hl]
  | cons k ks ih => exact join (runDrain k (first h) s (s k) rfl) (ih (next h) _)

end Code
end OMA.S_opg_p_vs_np.LengthGate
