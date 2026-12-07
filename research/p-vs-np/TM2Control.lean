import TM2Tableau

/-!
# Configuration-dependent single-stack TM2 traces in unary CNF

AI agents by Baris Ari

Each row stores the control and a stack window. For each live control and observed
top symbol, guarded copies of the existing stack clauses impose the selected update
and next control. Halted rows stutter. The initial row fixes a prefix and allows an
arbitrary bounded suffix, with adjacent clauses prohibiting holes in its padding.
-/

namespace OMA.S_opg_p_vs_np.TM2Control

open Turing TM2Tableau

variable {α Λ σ V : Type} {n w A C : ℕ}

abbrev Control (Λ σ : Type) := Option (Λ × σ)

/-- The stack changes by at most one primitive per transition. -/
inductive Action (α : Type) where
  | keep
  | push (x : α)
  | pop

abbrev Dispatch (α Λ σ : Type) := Λ → σ → Option α → Control Λ σ × Action α

/-- The halted control is absorbing. -/
def command (δ : Dispatch α Λ σ) (c : Control Λ σ) (top : Option α) :
    Control Λ σ × Action α :=
  match c with
  | none => (none, .keep)
  | some (q, v) => δ q v top

/-- A single action in the vocabulary of the existing stack clauses. -/
def Action.stackOp (act : Action α) (top : Option α) : StackOp α :=
  match act with
  | .keep => .keep
  | .push x => .push x
  | .pop => .pop top

/-- The list resulting from the chosen operation. -/
def Action.nextStack (act : Action α) (s : List α) : List α :=
  match act with
  | .keep => s
  | .push x => x :: s
  | .pop => s.tail

/-- Read the current top, choose a command, execute it, then jump or halt. -/
def program [Inhabited α] (δ : Dispatch α Λ σ) (q : Λ) :
    TM2.Stmt (fun _ : Unit => α) Λ (Control Λ σ × Action α) :=
  let finish := TM2.Stmt.load (fun v => (v.1, Action.keep))
    (.branch (fun v => v.1.isSome) (.goto (fun v => (v.1.map Prod.fst).getD q)) .halt)
  .peek () (fun v top => match v.1 with
    | none => (none, .keep)
    | some p => δ q p.2 top)
    (.branch (fun v => match v.2 with | .push _ => true | _ => false)
      (.push () (fun v => match v.2 with
        | .push x => x
        | _ => default) finish)
      (.branch (fun v => match v.2 with | .pop => true | _ => false)
        (.pop () (fun v _ => v) finish) finish))

/-- An actual configuration between instructions, with the scratch action cleared. -/
def cfg (c : Control Λ σ) (s : List α) :
    TM2.Cfg (fun _ : Unit => α) Λ (Control Λ σ × Action α) :=
  ⟨c.map Prod.fst, (c, .keep), fun _ => s⟩

/-- Run one actual step, stuttering when Mathlib reports a halted machine. -/
def paddedStep [Inhabited α] (δ : Dispatch α Λ σ)
    (p : TM2.Cfg (fun _ : Unit => α) Λ (Control Λ σ × Action α)) :=
  (TM2.step (program δ) p).getD p

/-- The table agrees with actual Mathlib steps, including padding at a halt. -/
theorem step_program [Inhabited α] (δ : Dispatch α Λ σ) (c : Control Λ σ) (s : List α) :
    paddedStep δ (cfg c s) =
      let out := command δ c s.head?
      cfg out.1 (out.2.nextStack s) := by
  cases c with
  | none => rfl
  | some p =>
    rcases p with ⟨q, v⟩
    rcases h : δ q v s.head? with ⟨next, act⟩
    cases act <;> cases next <;>
      simp [paddedStep, cfg, command, program, h, Action.nextStack] <;>
      funext k <;> cases k <;> simp

private theorem cfg_eq_iff {c d : Control Λ σ} {s t : List α} :
    cfg c s = cfg d t ↔ c = d ∧ s = t := by
  constructor
  · intro h
    exact ⟨congrArg (fun p => p.var.1) h, congrArg (fun p => p.stk ()) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem listEffect_nextStack (act : Action α) (s t : List α) (ht : t.length ≤ w) :
    ListEffect w (act.stackOp s.head?) s t ↔ t = act.nextStack s := by
  cases act with
  | keep => rfl
  | pop => simp [ListEffect, Action.stackOp, Action.nextStack]
  | push x =>
    simp only [ListEffect, Action.stackOp, Action.nextStack]
    exact ⟨And.right, fun h => ⟨by simpa [h] using ht, h⟩⟩

private theorem paddedStep_iff [Inhabited α] (δ : Dispatch α Λ σ)
    {c d : Control Λ σ} {s t : List α} (ht : t.length ≤ w) :
    paddedStep δ (cfg c s) = cfg d t ↔
      d = (command δ c s.head?).1 ∧
        ListEffect w ((command δ c s.head?).2.stackOp s.head?) s t := by
  -- The read check records the top used for dispatch.
  rw [step_program, cfg_eq_iff]
  exact and_congr eq_comm (eq_comm.trans (listEffect_nextStack
    (command δ c s.head?).2 s t ht).symm)

/-- Empty padding propagates from each cell to its immediate successor. -/
def NoHoles : {w : ℕ} → (Fin w → Option α) → Prop
  | 0, _ => True
  | d + 1, r => ∀ i : Fin d, r i.castSucc = none → r i.succ = none

private theorem noHoles_iff_window (r : Fin w → Option α) :
    NoHoles r ↔ ∃ s : List α, s.length ≤ w ∧ window w s = r := by
  constructor
  · induction w with
    | zero =>
      exact fun _ => ⟨[], by simp, funext fun i => Fin.elim0 i⟩
    | succ d ih =>
      intro h
      change ∀ i : Fin d, r i.castSucc = none → r i.succ = none at h
      cases hr : r 0 with
      | none =>
        have all (i : Fin (d + 1)) : r i = none := by
          induction i using Fin.induction with
          | zero => exact hr
          | succ i ih => exact h i ih
        exact ⟨[], by simp, funext fun i => (all i).symm⟩
      | some x =>
        have tail : NoHoles (fun i : Fin d => r i.succ) := by
          cases d with
          | zero => trivial
          | succ e =>
            intro i hi
            exact h i.succ hi
        obtain ⟨s, hs, he⟩ := ih _ tail
        refine ⟨x :: s, by simpa using hs, funext fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · exact hr.symm
        · exact congrFun he j
  · rintro ⟨s, _, rfl⟩
    cases w with
    | zero => trivial
    | succ d =>
      intro i hi
      change s[i.val]? = none at hi
      apply List.getElem?_eq_none
      have := List.getElem?_eq_none_iff.mp hi
      simp only [Fin.val_succ]
      omega

/-- One binary clause per adjacent pair forbids holes. -/
def noHoleClauses : {w : ℕ} → (Fin w → Option α → V) → Clauses V
  | 0, _ => []
  | d + 1, slot => (List.finRange d).flatMap fun i =>
    guard [(slot i.castSucc none, true)] (unit (slot i.succ none, true))

private theorem holds_noHoleClauses {a : V → Bool} {slot : Fin w → Option α → V}
    {r : Fin w → Option α} (hr : Realises a slot r) :
    Holds a (noHoleClauses slot) ↔ NoHoles r := by
  cases w with
  | zero => simp [noHoleClauses, Holds, NoHoles]
  | succ d =>
    simp [noHoleClauses, NoHoles, holds_flatMap, holds_guard, holds_unit, hr _ _]

/-- Pin the input prefix and the cells above the witness cap; leave the suffix free. -/
def initialClauses (slot : Fin w → Option α → V) (first : List α) (b : ℕ) : Clauses V :=
  noHoleClauses slot ++ (List.finRange w).flatMap fun i =>
    if i.val < first.length then unit (slot i first[i.val]?, true)
    else if first.length + b ≤ i.val then unit (slot i none, true) else []

/-- Exactly the padded initial stacks formed by adjoining a witness of length at most b. -/
theorem holds_initialClauses {a : V → Bool} {slot : Fin w → Option α → V}
    {r : Fin w → Option α} (hr : Realises a slot r) {first : List α}
    (hf : first.length ≤ w) (b : ℕ) :
    Holds a (initialClauses slot first b) ↔
      ∃ u : List α, u.length ≤ b ∧ (first ++ u).length ≤ w ∧ window w (first ++ u) = r := by
  simp only [initialClauses, holds_append, holds_noHoleClauses hr, holds_flatMap,
    List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hn, hp⟩
    obtain ⟨s, hs, rfl⟩ := (noHoles_iff_window r).mp hn
    have hprefix : first <+: s := List.prefix_iff_getElem?.mpr fun i hi => by
      have hw : i < w := hi.trans_le hf
      have h := hp ⟨i, hw⟩
      simp only [hi, if_true, holds_unit, hr _ _, window] at h
      rw [List.getElem?_eq_getElem hi] at h
      exact h
    obtain ⟨u, rfl⟩ := hprefix
    refine ⟨u, ?_, hs, rfl⟩
    by_contra! hb
    have hw : first.length + b < w := by simp only [List.length_append] at hs; omega
    have he := hp ⟨first.length + b, hw⟩
    simp only [show ¬first.length + b < first.length by omega, if_false,
      le_refl, if_true, holds_unit, hr _ _, window] at he
    have hl := List.getElem?_eq_none_iff.mp he
    simp only [List.length_append] at hl
    omega
  · rintro ⟨u, hu, hs, rfl⟩
    refine ⟨(noHoles_iff_window _).mpr ⟨first ++ u, hs, rfl⟩, fun i => ?_⟩
    split
    · next hi => rw [holds_unit, (hr i _), window, List.getElem?_append_left hi]
    · split
      · next hi =>
        apply (holds_unit _ _).mpr ((hr i _).mpr (List.getElem?_eq_none (by
          simp only [List.length_append]
          omega)))
      · simp [Holds]

section Clauses

/-- A control slot has the same one-hot interpretation as a stack cell. -/
def HasControl (a : V → Bool) (slot : Control Λ σ → V) (c : Control Λ σ) : Prop :=
  ∀ d, a (slot d) = true ↔ c = d

/-- Select a block by the source top, using the empty marker at width zero. -/
def topCases (values : List (Option α)) (src : Fin w → Option α → V)
    (branch : Option α → Clauses V) : Clauses V :=
  if hw : 0 < w then
    values.flatMap fun x => guard [(src ⟨0, hw⟩ x, true)] (branch x)
  else branch none

private theorem holds_topCases {a : V → Bool} {src : Fin w → Option α → V}
    {s : Fin w → Option α} (hs : Realises a src s)
    (values : List (Option α)) (hv : ∀ x, x ∈ values) (branch : Option α → Clauses V) :
    Holds a (topCases values src branch) ↔ Holds a (branch (extend s 0)) := by
  by_cases hw : 0 < w
  · simp only [topCases, dif_pos hw, extend, holds_flatMap, holds_guard, List.mem_singleton,
      forall_eq, hs _ _]
    exact ⟨fun h => h _ (hv _) rfl, fun h _ _ he => he ▸ h⟩
  · simp [topCases, extend, hw]

/-- Guard each transition block by both its source control and its observed symbol. -/
def stepClauses (δ : Dispatch α Λ σ) (controls : List (Control Λ σ)) (values : List (Option α))
    (srcCtrl dstCtrl : Control Λ σ → V) (src dst : Fin w → Option α → V) : Clauses V :=
  controls.flatMap fun c => guard [(srcCtrl c, true)] <|
    topCases values src fun x =>
      let out := command δ c x
      unit (dstCtrl out.1, true) ++ stackClauses values src dst (out.2.stackOp x)

/-- The effect of one table entry on a control and its stack window. -/
def WindowStep (δ : Dispatch α Λ σ) (c d : Control Λ σ)
    (s t : Fin w → Option α) : Prop :=
  let top := extend s 0
  let out := command δ c top
  d = out.1 ∧ StackEffect (out.2.stackOp top) s t

/-- The local clauses enforce exactly the selected control and stack transition. -/
theorem holds_stepClauses (δ : Dispatch α Λ σ) {a : V → Bool}
    {srcCtrl dstCtrl : Control Λ σ → V} {src dst : Fin w → Option α → V}
    {c d : Control Λ σ} {s t : Fin w → Option α}
    (hc : HasControl a srcCtrl c) (hd : HasControl a dstCtrl d)
    (hs : Realises a src s) (ht : Realises a dst t)
    (controls : List (Control Λ σ)) (hcontrols : ∀ c, c ∈ controls)
    (values : List (Option α)) (hvalues : ∀ x, x ∈ values) :
    Holds a (stepClauses δ controls values srcCtrl dstCtrl src dst) ↔ WindowStep δ c d s t := by
  simp only [stepClauses, holds_flatMap, holds_guard, List.mem_singleton, forall_eq, hc _,
    holds_topCases hs values hvalues, holds_append, holds_unit, hd _,
    holds_stackClauses hs ht values hvalues, WindowStep]
  exact ⟨fun h => h _ (hcontrols _) rfl, fun h _ _ he => he ▸ h⟩

end Clauses

/-- Bounded runs of the actual machine, padded after reaching its halt. -/
def BoundedRun [Inhabited α] (δ : Dispatch α Λ σ) (n w : ℕ)
    (start : Control Λ σ) (first : List α) (b : ℕ) : Prop :=
  ∃ (u : List α) (c : Fin (n + 1) → Control Λ σ) (s : Fin (n + 1) → List α),
    u.length ≤ b ∧ c 0 = start ∧ s 0 = first ++ u ∧ c (Fin.last n) = none ∧
      (∀ i, (s i).length ≤ w) ∧
      ∀ i : Fin n, paddedStep δ (cfg (c i.castSucc) (s i.castSucc)) = cfg (c i.succ) (s i.succ)

/-- An actual run terminating at row j, with a space bound on its prefix through j. -/
def HaltsWithin [Inhabited α] (δ : Dispatch α Λ σ) (n w : ℕ)
    (start : Control Λ σ) (first : List α) (b : ℕ) : Prop :=
  ∃ (u : List α) (j : Fin (n + 1)) (c : Fin (n + 1) → Control Λ σ)
    (s : Fin (n + 1) → List α),
    u.length ≤ b ∧ c 0 = start ∧ s 0 = first ++ u ∧ c j = none ∧
      (∀ i ≤ j, (s i).length ≤ w) ∧ ∀ i : Fin n, i.castSucc < j →
        TM2.step (program δ) (cfg (c i.castSucc) (s i.castSucc)) =
          some (cfg (c i.succ) (s i.succ))

/-- Padding a genuine halt preserves both the time and the space bounds. -/
theorem boundedRun_iff_haltsWithin [Inhabited α] (δ : Dispatch α Λ σ)
    (start : Control Λ σ) (first : List α) (b : ℕ) :
    BoundedRun δ n w start first b ↔ HaltsWithin δ n w start first b := by
  classical
  constructor
  · rintro ⟨u, c, s, hu, hc, hs, hn, hfit, hstep⟩
    let halted := Finset.univ.filter fun i => c i = none
    have hne : halted.Nonempty := ⟨Fin.last n, by simp [halted, hn]⟩
    let j := halted.min' hne
    have hj : c j = none := (Finset.mem_filter.mp (Finset.min'_mem halted hne)).2
    refine ⟨u, j, c, s, hu, hc, hs, hj, fun i _ => hfit i, fun i hi => ?_⟩
    cases h : c i.castSucc with
    | none =>
      have hle : j ≤ i.castSucc := Finset.min'_le halted _ (by simp [halted, h])
      exact (not_lt_of_ge hle hi).elim
    | some p =>
      have he := hstep i
      rw [h] at he
      exact congrArg some he
  · rintro ⟨u, j, c, s, hu, hc, hs, hj, hfit, hstep⟩
    refine ⟨u, (fun i => c (min i j)), (fun i => s (min i j)), hu, ?_, ?_, ?_,
      fun i => hfit _ (min_le_right _ _), fun i => ?_⟩
    · simpa using hc
    · simpa using hs
    · simpa [min_eq_right (Fin.le_last j)] using hj
    · change paddedStep δ (cfg (c (min i.castSucc j)) (s (min i.castSucc j))) =
        cfg (c (min i.succ j)) (s (min i.succ j))
      by_cases hi : i.castSucc < j
      · have hle : i.succ ≤ j := Nat.succ_le_of_lt hi
        rw [min_eq_left hi.le, min_eq_left hle, paddedStep, hstep i hi]
        rfl
      · have hle := le_of_not_gt hi
        rw [min_eq_right hle, min_eq_right (hle.trans (Fin.castSucc_le_succ i)), hj]
        rfl

private theorem windows_iff_run [Inhabited α] (δ : Dispatch α Λ σ)
    (start : Control Λ σ) (first : List α) (b : ℕ) :
    (∃ (c : Fin (n + 1) → Control Λ σ) (r : Fin (n + 1) → Fin w → Option α),
      (∃ u : List α, u.length ≤ b ∧ (first ++ u).length ≤ w ∧ window w (first ++ u) = r 0) ∧
      c 0 = start ∧ c (Fin.last n) = none ∧
      ∀ i : Fin n, WindowStep δ (c i.castSucc) (c i.succ) (r i.castSucc) (r i.succ)) ↔
      BoundedRun δ n w start first b := by
  constructor
  · rintro ⟨c, r, ⟨u, hu, hw, he⟩, hc, hn, hstep⟩
    have actual (i : Fin (n + 1)) : ∃ s, s.length ≤ w ∧ window w s = r i := by
      induction i using Fin.induction with
      | zero => exact ⟨first ++ u, hw, he⟩
      | succ i ih =>
        obtain ⟨s, hs, es⟩ := ih
        have h := hstep i
        rw [← es, WindowStep, window_top hs] at h
        obtain ⟨t, ht, et, _⟩ := stackEffect_actual hs h.2
        exact ⟨t, ht, et⟩
    choose s hs es using actual
    refine ⟨u, c, s, hu, hc, window_injective (hs 0) hw ((es 0).trans he.symm),
      hn, hs, fun i => ?_⟩
    have h := hstep i
    rw [← es i.castSucc, ← es i.succ, WindowStep, window_top (hs i.castSucc)] at h
    exact (paddedStep_iff δ (hs i.succ)).mpr
      ⟨h.1, (stackEffect_window (hs i.castSucc) (hs i.succ) _).mp h.2⟩
  · rintro ⟨u, c, s, hu, hc, h0, hn, hs, hstep⟩
    refine ⟨c, fun i => window w (s i), ⟨u, hu, h0 ▸ hs 0, congrArg (window w) h0.symm⟩,
      hc, hn, fun i => ?_⟩
    rw [WindowStep, window_top (hs i.castSucc)]
    have h := (paddedStep_iff δ (hs i.succ)).mp (hstep i)
    exact ⟨h.1, (stackEffect_window (hs i.castSucc) (hs i.succ) _).mpr h.2⟩

/-- An atom belongs to one row, and describes its control or one of its stack cells. -/
abbrev Atom (n w : ℕ) (α Λ σ : Type) :=
  Fin (n + 1) × (Control Λ σ ⊕ (Fin w × Option α))

private def ctrlSlot (i : Fin (n + 1)) (c : Control Λ σ) : Atom n w α Λ σ :=
  (i, .inl c)

private def stackSlot (i : Fin (n + 1)) (j : Fin w) (x : Option α) : Atom n w α Λ σ :=
  (i, .inr (j, x))

/-- Give all atoms dense indices for the unary CNF representation. -/
def atomNumbering (controls : Control Λ σ ≃ Fin C) (symbols : Option α ≃ Fin A) :
    Atom n w α Λ σ ≃ Fin ((n + 1) * (C + w * A)) :=
  let stack := (Equiv.prodCongr (Equiv.refl (Fin w)) symbols).trans finProdFinEquiv
  let row := (Equiv.sumCongr controls stack).trans finSumFinEquiv
  (Equiv.prodCongr (Equiv.refl _) row).trans finProdFinEquiv

section Encode

variable [DecidableEq α] [DecidableEq Λ] [DecidableEq σ]

/-- One-hot rows, guarded transitions, the input/witness row and the accepting halt. -/
def controlClauses (δ : Dispatch α Λ σ) (controls : List (Control Λ σ))
    (values : List (Option α)) (n w : ℕ) (start : Control Λ σ) (first : List α) (b : ℕ) :
    Clauses (Atom n w α Λ σ) :=
  ((List.finRange (n + 1)).flatMap fun i =>
    oneHot controls (ctrlSlot i) ++ windowClauses values (stackSlot i)) ++
  ((List.finRange n).flatMap fun i =>
    stepClauses δ controls values (ctrlSlot i.castSucc) (ctrlSlot i.succ)
      (stackSlot i.castSucc) (stackSlot i.succ)) ++
  initialClauses (stackSlot 0) first b ++
  unit (ctrlSlot 0 start, true) ++ unit (ctrlSlot (Fin.last n) none, true)

/-- The same concrete bitstring language as the checked CNF verifier. -/
def encodeControl (δ : Dispatch α Λ σ) (controls : Control Λ σ ≃ Fin C)
    (symbols : Option α ≃ Fin A) (n w : ℕ) (start : Control Λ σ) (first : List α)
    (b : ℕ) : List Bool :=
  CnfSat.encodeFormula (number (Fin.val ∘ atomNumbering controls symbols)
    (controlClauses δ (alphabet controls) (alphabet symbols) n w start first b))

/-- SAT is equivalent to a bounded accepting TM2 run for some bounded initial witness. -/
theorem sat_encodeControl_iff [Inhabited α] (δ : Dispatch α Λ σ)
    (controls : Control Λ σ ≃ Fin C) (symbols : Option α ≃ Fin A)
    (start : Control Λ σ) {first : List α} (hf : first.length ≤ w) (b : ℕ) :
    CnfSat.sat (encodeControl δ controls symbols n w start first b) ↔
      BoundedRun δ n w start first b := by
  rw [encodeControl, sat_number_iff (Fin.val_injective.comp
    (atomNumbering controls symbols).injective), ← windows_iff_run]
  simp only [controlClauses, holds_append, holds_flatMap, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨a, ⟨⟨⟨⟨hr, hstep⟩, hstack⟩, hstart⟩, hhalt⟩⟩
    have hctrl (i : Fin (n + 1)) :=
      (holds_oneHot a _ _ (mem_alphabet controls)).mp (hr i).1
    have hwin (i : Fin (n + 1)) :=
      (holds_windowClauses a _ _ (mem_alphabet symbols)).mp (hr i).2
    choose c hc using hctrl
    choose r hs using hwin
    exact ⟨c, r, (holds_initialClauses (hs 0) hf b).mp hstack,
      (hc 0 _).mp ((holds_unit _ _).mp hstart),
      (hc _ _).mp ((holds_unit _ _).mp hhalt), fun i =>
        (holds_stepClauses δ (hc i.castSucc) (hc i.succ) (hs i.castSucc) (hs i.succ)
          _ (mem_alphabet controls) _ (mem_alphabet symbols)).mp (hstep i)⟩
  · rintro ⟨c, r, hstack, hstart, hhalt, hstep⟩
    let a (v : Atom n w α Λ σ) : Bool :=
      match v.2 with
      | .inl d => decide (c v.1 = d)
      | .inr (i, x) => decide (r v.1 i = x)
    have hc (i : Fin (n + 1)) : HasControl a (ctrlSlot i) (c i) :=
      fun _ => decide_eq_true_iff
    have hs (i : Fin (n + 1)) : Realises a (stackSlot i) (r i) :=
      fun _ _ => decide_eq_true_iff
    refine ⟨a, ⟨⟨⟨⟨?_, ?_⟩, (holds_initialClauses (hs 0) hf b).mpr hstack⟩,
      (holds_unit _ _).mpr ((hc 0 _).mpr hstart)⟩,
      (holds_unit _ _).mpr ((hc _ _).mpr hhalt)⟩⟩
    · exact fun i => ⟨(holds_oneHot _ _ _ (mem_alphabet controls)).mpr ⟨c i, hc i⟩,
        (holds_windowClauses _ _ _ (mem_alphabet symbols)).mpr ⟨r i, hs i⟩⟩
    · intro i
      exact (holds_stepClauses δ (hc i.castSucc) (hc i.succ) (hs i.castSucc) (hs i.succ)
        _ (mem_alphabet controls) _ (mem_alphabet symbols)).mpr (hstep i)

/-- The SAT statement in terms of the original, unpadded Mathlib step function. -/
theorem sat_encodeControl_iff_haltsWithin [Inhabited α] (δ : Dispatch α Λ σ)
    (controls : Control Λ σ ≃ Fin C) (symbols : Option α ≃ Fin A)
    (start : Control Λ σ) {first : List α} (hf : first.length ≤ w) (b : ℕ) :
    CnfSat.sat (encodeControl δ controls symbols n w start first b) ↔
      HaltsWithin δ n w start first b :=
  (sat_encodeControl_iff δ controls symbols start hf b).trans
    (boundedRun_iff_haltsWithin δ start first b)

end Encode

section Size

private def SizeAtMost (f : Clauses V) (count width : ℕ) : Prop :=
  f.length ≤ count ∧ ∀ c ∈ f, c.length ≤ width

private theorem SizeAtMost.weaken {f : Clauses V} {a b k l : ℕ}
    (h : SizeAtMost f a k) (hc : a ≤ b) (hw : k ≤ l) : SizeAtMost f b l :=
  ⟨h.1.trans hc, fun c hm => (h.2 c hm).trans hw⟩

private theorem SizeAtMost.append {f g : Clauses V} {a b k : ℕ}
    (hf : SizeAtMost f a k) (hg : SizeAtMost g b k) : SizeAtMost (f ++ g) (a + b) k := by
  refine ⟨by simpa using Nat.add_le_add hf.1 hg.1, fun c h => ?_⟩
  exact (List.mem_append.mp h).elim (hf.2 c) (hg.2 c)

private theorem SizeAtMost.flatMap {X : Type} (xs : List X) (f : X → Clauses V) {b k : ℕ}
    (h : ∀ x ∈ xs, SizeAtMost (f x) b k) : SizeAtMost (xs.flatMap f) (xs.length * b) k := by
  induction xs with
  | nil => simp [SizeAtMost]
  | cons x xs ih =>
    simpa [List.flatMap_cons, Nat.add_mul, Nat.add_comm] using
      (h x List.mem_cons_self).append (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem SizeAtMost.guardOne {f : Clauses V} {b k : ℕ}
    (h : SizeAtMost f b k) (l : V × Bool) : SizeAtMost (guard [l] f) b (k + 1) := by
  refine ⟨by simpa [TM2Tableau.guard] using h.1, ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simpa [Nat.add_comm] using Nat.succ_le_succ (h.2 d hd)

private theorem size_unit (l : V × Bool) : SizeAtMost (unit l) 1 1 := by
  simp [SizeAtMost, unit]

private theorem size_oneHot {β : Type} [DecidableEq β] (xs : List (Option β))
    (slot : Option β → V) : SizeAtMost (oneHot xs slot) (1 + xs.length * xs.length)
      (max 2 xs.length) := by
  let excludes (x : Option β) := (xs.filter fun y => decide (x ≠ y)).map fun y =>
    [(slot x, false), (slot y, false)]
  have hex x : SizeAtMost (excludes x) xs.length (max 2 xs.length) := by
    refine ⟨by simpa [excludes] using List.length_filter_le _ _, ?_⟩
    intro c hc
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hc
    exact le_max_left 2 xs.length
  have htail := SizeAtMost.flatMap xs excludes (fun x _ => hex x)
  refine ⟨?_, fun c hc => ?_⟩
  · simpa [oneHot, excludes, Nat.add_comm] using Nat.succ_le_succ htail.1
  · rcases List.mem_cons.mp hc with rfl | hm
    · simp
    · exact htail.2 c hm

private theorem size_windowClauses [DecidableEq α] (xs : List (Option α))
    (slot : Fin w → Option α → V) :
    SizeAtMost (windowClauses xs slot) (w * (1 + xs.length * xs.length)) (max 2 xs.length) := by
  simpa only [windowClauses, List.length_finRange] using
    SizeAtMost.flatMap (List.finRange w) (fun i => oneHot xs (slot i))
      (fun i _ => size_oneHot xs (slot i))

private theorem size_initialClauses (slot : Fin w → Option α → V) (first : List α) (b : ℕ) :
    SizeAtMost (initialClauses slot first b) (w + w) 2 := by
  have hholes : SizeAtMost (noHoleClauses slot) w 2 := by
    cases w with
    | zero => simp [noHoleClauses, SizeAtMost]
    | succ d =>
      have h := SizeAtMost.flatMap (List.finRange d) _ (fun i _ =>
        (size_unit (slot i.succ none, true)).guardOne (slot i.castSucc none, true))
      simp only [List.length_finRange, Nat.mul_one] at h
      exact h.weaken (Nat.le_succ _) le_rfl
  unfold initialClauses
  refine hholes.append ?_
  have h := SizeAtMost.flatMap (List.finRange w)
    (fun i => if i.val < first.length then unit (slot i first[i.val]?, true)
      else if first.length + b ≤ i.val then unit (slot i none, true) else [])
    (b := 1) (k := 2) (fun i _ => ?_)
  · simpa only [List.length_finRange, Nat.mul_one] using h
  · split
    · exact (size_unit _).weaken le_rfl (by decide)
    · split
      · exact (size_unit _).weaken le_rfl (by decide)
      · simp [SizeAtMost]

private theorem size_topCases (xs : List (Option α)) (src : Fin w → Option α → V)
    (branch : Option α → Clauses V) {b k : ℕ} (h : ∀ x, SizeAtMost (branch x) b k) :
    SizeAtMost (topCases xs src branch) (max 1 xs.length * b) (k + 1) := by
  unfold topCases
  split
  · next hw =>
    exact (SizeAtMost.flatMap xs _ (fun x _ => (h x).guardOne (src ⟨0, hw⟩ x, true))).weaken
      (Nat.mul_le_mul_right _ (le_max_right ..)) le_rfl
  · exact (h none).weaken (by simpa using Nat.mul_le_mul_right b (le_max_left 1 xs.length))
      (Nat.le_succ _)

private theorem size_stepClauses (δ : Dispatch α Λ σ) (cs : List (Control Λ σ))
    (xs : List (Option α)) (srcCtrl dstCtrl : Control Λ σ → V)
    (src dst : Fin w → Option α → V) :
    SizeAtMost (stepClauses δ cs xs srcCtrl dstCtrl src dst)
      (cs.length * (max 1 xs.length * (1 + (1 + w * max 1 xs.length)))) 4 := by
  unfold stepClauses
  refine SizeAtMost.flatMap cs _ (fun c _ => (size_topCases xs src _ (fun x => ?_)).guardOne _)
  exact ((size_unit _).weaken le_rfl (by decide : 1 ≤ 2)).append
    (stackClauses_size xs src dst (Action.stackOp (command δ c x).2 x))

variable [DecidableEq α] [DecidableEq Λ] [DecidableEq σ]

/-- The number and width of clauses, including the two control endpoint pins. -/
private theorem controlClauses_size (δ : Dispatch α Λ σ) (cs : List (Control Λ σ))
    (xs : List (Option α)) (start : Control Λ σ) (first : List α) (b : ℕ) :
    SizeAtMost (controlClauses δ cs xs n w start first b)
      ((n + 1) * (1 + cs.length * cs.length + w * (1 + xs.length * xs.length)) +
        n * (cs.length * (max 1 xs.length * (1 + (1 + w * max 1 xs.length)))) + (w + w) + 1 + 1)
      (max 4 (max cs.length xs.length)) := by
  let k := max 4 (max cs.length xs.length)
  have hk : 4 ≤ k := le_max_left ..
  have htwo : 2 ≤ k := (by decide : 2 ≤ 4).trans hk
  have hone : 1 ≤ k := (by decide : 1 ≤ 2).trans htwo
  have hctrl : max 2 cs.length ≤ k := max_le htwo ((le_max_left ..).trans (le_max_right ..))
  have hval : max 2 xs.length ≤ k := max_le htwo ((le_max_right ..).trans (le_max_right ..))
  let ctrl (i : Fin (n + 1)) : Control Λ σ → Atom n w α Λ σ := ctrlSlot i
  let stack (i : Fin (n + 1)) : Fin w → Option α → Atom n w α Λ σ := stackSlot i
  have hrow (i : Fin (n + 1)) := ((size_oneHot cs (ctrl i)).weaken le_rfl hctrl).append
    ((size_windowClauses xs (stack i)).weaken le_rfl hval)
  have hrows := SizeAtMost.flatMap (List.finRange (n + 1)) _ (fun i _ => hrow i)
  have hsteps := SizeAtMost.flatMap (List.finRange n) _ (fun i _ =>
    (size_stepClauses δ cs xs (ctrl i.castSucc) (ctrl i.succ)
      (stack i.castSucc) (stack i.succ)).weaken le_rfl hk)
  have hinit := (size_initialClauses (stack 0) first b).weaken le_rfl htwo
  have hstart := (size_unit (ctrl 0 start, true)).weaken le_rfl hone
  have hhalt := (size_unit (ctrl (Fin.last n) none, true)).weaken le_rfl hone
  simpa only [controlClauses, List.length_finRange, k] using
    ((((hrows.append hsteps).append hinit).append hstart).append hhalt)

/-- Polynomial output length in time and width, including unary index costs. -/
theorem encodeControl_length_le (δ : Dispatch α Λ σ) (controls : Control Λ σ ≃ Fin C)
    (symbols : Option α ≃ Fin A) (start : Control Λ σ) (first : List α) (b : ℕ) :
    (encodeControl δ controls symbols n w start first b).length ≤
      ((n + 1) * (1 + C * C + w * (1 + A * A)) +
        n * (C * (max 1 A * (1 + (1 + w * max 1 A)))) + (w + w) + 1 + 1) *
      (max 4 (max C A) * ((n + 1) * (C + w * A) + 3) + 1) := by
  have h := controlClauses_size (n := n) (w := w) δ (alphabet controls) (alphabet symbols)
    start first b
  have hlc : (alphabet controls).length = C := by simp [alphabet]
  have hla : (alphabet symbols).length = A := by simp [alphabet]
  obtain ⟨hcount, hwidth⟩ := h
  rw [hlc, hla] at hcount hwidth
  exact (encoded_length_le _ _ _ _ (fun v => (atomNumbering controls symbols v).isLt) hwidth).trans
    (Nat.mul_le_mul_right _ hcount)

end Size

#print axioms step_program
#print axioms holds_initialClauses
#print axioms holds_stepClauses
#print axioms sat_encodeControl_iff
#print axioms sat_encodeControl_iff_haltsWithin
#print axioms encodeControl_length_le

end OMA.S_opg_p_vs_np.TM2Control
