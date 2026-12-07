import CnfSat

/-!
# Bounded stack transitions for a TM2 computation tableau

AI agents by Baris Ari

A row stores finite control and a top-first window on each stack. An empty marker extends
each window. Push checks the boundary before shifting, and pop fills the boundary with
an empty marker. The bounded interpreter agrees with every Mathlib TM2 statement when
its push budget is available.

For a scheduled single-stack program, use one-hot clauses for each row, local clauses
for consecutive rows, and unit clauses for the given endpoints. Starting from an actual
stack, each local block reconstructs an actual next stack. Dense variable indices give
a polynomial bit-length bound in the existing unary CNF format.
-/

namespace OMA.S_opg_p_vs_np.TM2Tableau

open Function Turing

variable {K : Type} {Γ : K → Type}

/-- Clauses over typed atoms, prior to numbering the atoms for the SAT language. -/
abbrev Clauses (V : Type) := List (List (V × Bool))

/-- Satisfaction of a collection of clauses under a fixed assignment. -/
def Holds (a : V → Bool) (f : Clauses V) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, a l.1 = l.2

/-- Conjunction is concatenation of clauses. -/
theorem holds_append (a : V → Bool) (f g : Clauses V) :
    Holds a (f ++ g) ↔ Holds a f ∧ Holds a g := by
  simp only [Holds, List.mem_append, or_imp, forall_and]

/-- A flattened collection is satisfied exactly when each block is satisfied. -/
theorem holds_flatMap (a : V → Bool) (xs : List X) (f : X → Clauses V) :
    Holds a (xs.flatMap f) ↔ ∀ x ∈ xs, Holds a (f x) := by
  simp only [Holds, List.mem_flatMap]
  constructor
  · exact fun h x hx c hc => h c ⟨x, hx, hc⟩
  · rintro h c ⟨x, hx, hc⟩
    exact h x hx c hc

/-- Assert a single literal. -/
def unit (l : V × Bool) : Clauses V := [[l]]

/-- A unit clause imposes the value of its literal. -/
theorem holds_unit (a : V → Bool) (l : V × Bool) :
    Holds a (unit l) ↔ a l.1 = l.2 := by
  simp only [Holds, unit, List.mem_singleton, forall_eq, exists_eq_left]

/-- Add the negation of a conjunction of literals to each consequent clause. -/
def guard (g : List (V × Bool)) (f : Clauses V) : Clauses V :=
  f.map fun c => (g.map fun l => (l.1, !l.2)) ++ c

/-- Guarded clauses enforce the block precisely when all guard literals hold. -/
theorem holds_guard (a : V → Bool) (g : List (V × Bool)) (f : Clauses V) :
    Holds a (guard g f) ↔ ((∀ l ∈ g, a l.1 = l.2) → Holds a f) := by
  classical
  constructor
  · intro h hg c hc
    obtain ⟨l, hl, hl'⟩ := h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rcases List.mem_append.mp hl with hbad | hgood
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hbad
      cases hbit : j.2 <;> simp [hg j hj, hbit] at hl'
    · exact ⟨l, hgood, hl'⟩
  · intro h c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    by_cases hg : ∀ l ∈ g, a l.1 = l.2
    · obtain ⟨l, hl, hl'⟩ := h hg d hd
      exact ⟨l, List.mem_append_right _ hl, hl'⟩
    · push Not at hg
      obtain ⟨l, hl, hl'⟩ := hg
      refine ⟨(l.1, !l.2), List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩), ?_⟩
      cases hbit : l.2 <;> cases ha : a l.1 <;> simp_all

/-- Use the existing unary-index SAT literal and formula types. -/
def number (index : V → ℕ) (f : Clauses V) : CnfSat.Formula :=
  f.map fun c => c.map fun l => ⟨index l.1, l.2⟩

/-- Injective numbering preserves satisfiability in the existing SAT language. -/
theorem sat_number_iff {index : V → ℕ} (hi : Injective index) (f : Clauses V) :
    CnfSat.sat (CnfSat.encodeFormula (number index f)) ↔ ∃ a, Holds a f := by
  rw [CnfSat.sat_encode]
  have transport (b : ℕ → Bool) :
      (∀ c ∈ number index f, ∃ l ∈ c, b l.index = l.polarity) ↔
      Holds (b ∘ index) f := by
    constructor
    · intro h c hc
      obtain ⟨l, hj, hl⟩ := h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      change l ∈ c.map (fun j => ⟨index j.1, j.2⟩ : V × Bool → CnfSat.Literal) at hj
      obtain ⟨j, hj', rfl⟩ := List.mem_map.mp hj
      exact ⟨j, hj', hl⟩
    · intro h c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨j, hj, hl⟩ := h d hd
      exact ⟨_, List.mem_map.mpr ⟨j, hj, rfl⟩, hl⟩
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b ∘ index, (transport b).mp hb⟩
  · rintro ⟨a, ha⟩
    classical
    let b (n : ℕ) := if h : ∃ v, index v = n then a (Classical.choose h) else false
    have hb : b ∘ index = a := by
      funext v
      have h : ∃ u, index u = index v := ⟨v, rfl⟩
      simp [b, h, hi (Classical.choose_spec h)]
    exact ⟨b, (transport b).mpr (hb.symm ▸ ha)⟩

/-- If each clause has at most W literals below index N, its unary code costs at most W(N+3)+1. -/
theorem encoded_length_le (index : V → ℕ) (f : Clauses V) (N W : ℕ)
    (hindex : ∀ v, index v < N) (hwidth : ∀ c ∈ f, c.length ≤ W) :
    (CnfSat.encodeFormula (number index f)).length ≤ f.length * (W * (N + 3) + 1) := by
  have lit (c : List (V × Bool)) :
      (c.flatMap fun l => CnfSat.encodeLiteral ⟨index l.1, l.2⟩).length ≤
        c.length * (N + 3) := by
    induction c with
    | nil => simp
    | cons a c ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h : (CnfSat.encodeLiteral ⟨index a.1, a.2⟩).length ≤ N + 3 := by
        have := hindex a.1
        simp [CnfSat.encodeLiteral, CnfSat.encodeIndex]
        omega
      omega
  induction f with
  | nil => simp [CnfSat.encodeFormula, number]
  | cons c f ih =>
    have hc := (lit c).trans (Nat.mul_le_mul_right (N + 3) (hwidth c (by simp)))
    have hf := ih (fun d hd => hwidth d (List.mem_cons_of_mem _ hd))
    simp only [number, List.map_cons, CnfSat.encodeFormula, List.flatMap_map,
      List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

/-- A top-first stack projected onto a window of fixed width. -/
def window (w : ℕ) (s : List α) : Fin w → Option α := fun i => s[i.val]?

/-- A window of a sufficiently short stack determines the entire stack. -/
theorem window_injective {w : ℕ} {s t : List α}
    (hs : s.length ≤ w) (ht : t.length ≤ w) (h : window w s = window w t) : s = t := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w
  · exact congrFun h ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Extend a window by one empty boundary cell. -/
def extend (r : Fin w → Option α) (i : ℕ) : Option α :=
  if h : i < w then r ⟨i, h⟩ else none

/-- Reading past a bounded stack agrees with reading its extended window. -/
theorem extend_window {w i : ℕ} {s : List α} (hs : s.length ≤ w) :
    extend (window w s) i = s[i]? := by
  unfold extend
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]

/-- Total top-first push on the window. Its final input cell is discarded. -/
def pushWindow (a : α) (r : Fin w → Option α) (i : Fin w) : Option α :=
  match i.val with
  | 0 => some a
  | n + 1 => extend r n

/-- A bounded window of a pushed stack is computed by the local shift. -/
theorem window_push (w : ℕ) (a : α) (s : List α) :
    window w (a :: s) = pushWindow a (window w s) := by
  funext ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ i =>
    change s[i]? = extend (window w s) i
    simp [extend, window, show i < w by omega]

/-- Pop shifts the window towards its top, filling the boundary with none. -/
def popWindow (r : Fin w → Option α) (i : Fin w) : Option α := extend r (i.val + 1)

/-- Pop on a bounded stack agrees with the local shift, including the empty case. -/
theorem window_pop {w : ℕ} {s : List α} (hs : s.length ≤ w) :
    window w s.tail = popWindow (window w s) := by
  funext i
  rw [popWindow, extend_window hs]
  cases s <;> simp [window]

/-- The top of a bounded list, even at width zero, is read from its extended window. -/
theorem window_top {w : ℕ} {s : List α} (hs : s.length ≤ w) :
    extend (window w s) 0 = s.head? := by
  rw [extend_window hs]
  cases s <;> rfl

/-- An empty cell just before the window boundary is exactly the push capacity check. -/
theorem window_room {w : ℕ} {s : List α} :
    0 < w ∧ extend (window w s) (w - 1) = none ↔ s.length < w := by
  by_cases hw : 0 < w
  · simp [hw, extend, window, show w - 1 < w by omega]
    omega
  · simp [show w = 0 by omega]

/-- A row of the stack-machine tableau. -/
structure Row (Γ : K → Type) (Λ σ : Type) (w : ℕ) where
  label : Option Λ
  state : σ
  stack : ∀ k, Fin w → Option (Γ k)

/-- Truncate each stack to its top window. -/
def pack (w : ℕ) (c : TM2.Cfg Γ Λ σ) : Row Γ Λ σ w :=
  ⟨c.l, c.var, fun k => window w (c.stk k)⟩

/-- Every stack fits in a window of width w. -/
def Fits (w : ℕ) (s : ∀ k, List (Γ k)) : Prop := ∀ k, (s k).length ≤ w

/-- Packing is injective on configurations that fit. -/
theorem pack_injective {w : ℕ} {a b : TM2.Cfg Γ Λ σ}
    (ha : Fits w a.stk) (hb : Fits w b.stk) (h : pack w a = pack w b) : a = b := by
  have hl : a.l = b.l := congrArg Row.label h
  have hv : a.var = b.var := congrArg Row.state h
  have hs : a.stk = b.stk := funext fun k =>
    window_injective (ha k) (hb k) (congrArg (fun r => r.stack k) h)
  cases a
  cases b
  simp_all

section Statement
variable {Λ σ : Type} [DecidableEq K]

/-- The width-bounded interpreter applies the actual TM2 primitives to local stack cells. -/
def runStmt (w : ℕ) :
    TM2.Stmt Γ Λ σ → σ → (∀ k, Fin w → Option (Γ k)) → Option (Row Γ Λ σ w)
  | .push k f q, v, s =>
    if 0 < w ∧ (extend (s k) (w - 1)).isNone then
      runStmt w q v (update s k (pushWindow (f v) (s k)))
    else none
  | .peek k f q, v, s => runStmt w q (f v (extend (s k) 0)) s
  | .pop k f q, v, s => runStmt w q (f v (extend (s k) 0)) (update s k (popWindow (s k)))
  | .load f q, v, s => runStmt w q (f v) s
  | .branch f q r, v, s => if f v then runStmt w q v s else runStmt w r v s
  | .goto f, v, s => some ⟨some (f v), v, s⟩
  | .halt, v, s => some ⟨none, v, s⟩

/-- The number of pushes along a syntax path is bounded by this machine-dependent constant. -/
def pushBudget : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => pushBudget q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushBudget q
  | .branch _ q r => max (pushBudget q) (pushBudget r)
  | .goto _ | .halt => 0

/-- Projecting a dependent update updates just the corresponding window. -/
private theorem window_update (w : ℕ) (s : ∀ k, List (Γ k)) (k : K) (t : List (Γ k)) :
    (fun j => window w (update s k t j)) =
      update (fun j => window w (s j)) k (window w t) := by
  funext j
  by_cases h : j = k
  · subst j
    simp
  · simp [update_of_ne h]

/-- After a legal push, the actual stacks still fit. -/
private theorem fits_push {w : ℕ} {s : ∀ k, List (Γ k)} (hs : Fits w s)
    {k : K} (h : (s k).length < w) (a : Γ k) : Fits w (update s k (a :: s k)) := by
  intro j
  by_cases hj : j = k
  · subst j
    simpa using h
  · simpa [update_of_ne hj] using hs j

/-- Popping cannot increase any stack length. -/
private theorem fits_pop {w : ℕ} {s : ∀ k, List (Γ k)} (hs : Fits w s) (k : K) :
    Fits w (update s k (s k).tail) := by
  intro j
  by_cases hj : j = k
  · subst j
    simpa using (Nat.sub_le ((s k).length) 1).trans (hs k)
  · simpa [update_of_ne hj] using hs j

/-- A successful bounded statement execution is exactly the packed Mathlib result. -/
theorem runStmt_sound (q : TM2.Stmt Γ Λ σ) {w : ℕ} {v : σ} {s : ∀ k, List (Γ k)}
    (hs : Fits w s) {r : Row Γ Λ σ w}
    (h : runStmt w q v (fun k => window w (s k)) = some r) :
    Fits w (TM2.stepAux q v s).stk ∧ r = pack w (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih =>
    simp only [runStmt, Option.isNone_iff_eq_none, window_room] at h
    split at h
    · next hroom =>
      rw [← window_push, ← window_update] at h
      exact ih (fits_push hs hroom _) h
    · contradiction
  | peek k f q ih =>
    rw [runStmt, window_top (hs k)] at h
    exact ih hs h
  | pop k f q ih =>
    rw [runStmt, window_top (hs k), ← window_pop (hs k), ← window_update] at h
    exact ih (fits_pop hs k) h
  | load f q ih => exact ih hs h
  | branch f q p ihq ihp =>
    cases hf : f v
    · simpa [runStmt, hf] using ihp hs (by simpa [runStmt, hf] using h)
    · simpa [runStmt, hf] using ihq hs (by simpa [runStmt, hf] using h)
  | goto f | halt =>
    exact ⟨hs, (Option.some.inj h).symm⟩

/-- With the push budget available, the bounded interpreter never overflows. -/
theorem runStmt_complete (q : TM2.Stmt Γ Λ σ) {w : ℕ} {v : σ} {s : ∀ k, List (Γ k)}
    (hs : ∀ k, (s k).length + pushBudget q ≤ w) :
    runStmt w q v (fun k => window w (s k)) = some (pack w (TM2.stepAux q v s)) := by
  induction q generalizing v s with
  | push k f q ih =>
    have hk := hs k
    simp only [pushBudget] at hk
    have hr : (s k).length < w := by omega
    simp only [runStmt, Option.isNone_iff_eq_none, window_room, hr,
      if_true, TM2.stepAux]
    rw [← window_push, ← window_update]
    apply ih
    intro j
    have hj := hs j
    simp only [pushBudget] at hj
    by_cases h : j = k
    · subst j
      simp only [update_self, List.length_cons]
      omega
    · rw [update_of_ne h]
      omega
  | peek k f q ih =>
    rw [runStmt, window_top ((Nat.le_add_right ..).trans (hs k)), TM2.stepAux]
    exact ih hs
  | pop k f q ih =>
    have hfit : Fits w s := fun j => (Nat.le_add_right ..).trans (hs j)
    rw [runStmt, window_top (hfit k), ← window_pop (hfit k), ← window_update, TM2.stepAux]
    apply ih
    intro j
    have hj := hs j
    simp only [pushBudget] at hj
    by_cases h : j = k
    · subst j
      simp only [update_self]
      rw [List.length_tail]
      exact (Nat.add_le_add_right (Nat.sub_le _ _) _).trans hj
    · rwa [update_of_ne h]
  | load f q ih => exact ih hs
  | branch f q p ihq ihp =>
    cases hf : f v
    · simpa [runStmt, hf] using ihp
        (fun k => (Nat.add_le_add_left (le_max_right _ _) _).trans (hs k))
    · simpa [runStmt, hf] using ihq
        (fun k => (Nat.add_le_add_left (le_max_left _ _) _).trans (hs k))
  | goto f | halt => rfl

end Statement

section Windows
variable {α V : Type} {w : ℕ}

/-- A primitive stack action and, for reads, the observed symbol including the empty marker. -/
inductive StackOp (α : Type) where
  | keep
  | push (x : α)
  | peek (x : Option α)
  | pop (x : Option α)

/-- A true bit for each coordinate/value pair identifies the value of that cell. -/
def Realises (a : V → Bool) (slot : Fin w → Option α → V) (r : Fin w → Option α) : Prop :=
  ∀ i x, a (slot i x) = true ↔ r i = x

/-- Force at least one value and prohibit two different values for a coordinate. -/
def oneHot [DecidableEq α] (values : List (Option α)) (slot : Option α → V) : Clauses V :=
  (values.map fun x => (slot x, true)) ::
    values.flatMap fun x =>
      (values.filter fun y => decide (x ≠ y)).map fun y => [(slot x, false), (slot y, false)]

/-- A satisfied one-hot block determines one semantic cell. -/
theorem holds_oneHot [DecidableEq α] (a : V → Bool) (values : List (Option α)) (slot : Option α → V)
    (hc : ∀ x, x ∈ values) :
    Holds a (oneHot values slot) ↔ ∃ x, ∀ y, a (slot y) = true ↔ x = y := by
  constructor
  · intro h
    obtain ⟨l, hl, hl'⟩ := h (values.map fun x => (slot x, true)) (List.mem_cons_self ..)
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    refine ⟨x, fun y => ⟨fun hy => ?_, fun he => he ▸ hl'⟩⟩
    by_contra hne
    have hp : [(slot x, false), (slot y, false)] ∈ oneHot values slot := by
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨x, hc x, List.mem_map.mpr
        ⟨y, List.mem_filter.mpr ⟨hc y, decide_eq_true hne⟩, rfl⟩⟩
    obtain ⟨j, hj, hj'⟩ := h _ hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · simp [hl'] at hj'
    · simp [hy] at hj'
  · rintro ⟨x, hx⟩ c hc'
    rcases List.mem_cons.mp hc' with rfl | hr
    · exact ⟨(slot x, true), List.mem_map.mpr ⟨x, hc x, rfl⟩, (hx x).mpr rfl⟩
    · obtain ⟨y, _, hz⟩ := List.mem_flatMap.mp hr
      change c ∈ (values.filter fun z => decide (y ≠ z)).map
        (fun z => [(slot y, false), (slot z, false)]) at hz
      obtain ⟨z, hzf, rfl⟩ := List.mem_map.mp hz
      have hne : y ≠ z := of_decide_eq_true (List.mem_filter.mp hzf).2
      by_cases hy : y = x
      · have hn : a (slot z) ≠ true := fun ht => hne (hy.trans ((hx z).mp ht))
        exact ⟨(slot z, false), by simp, Bool.eq_false_iff.mpr hn⟩
      · have hn : a (slot y) ≠ true := fun ht => hy ((hx y).mp ht).symm
        exact ⟨(slot y, false), by simp, Bool.eq_false_iff.mpr hn⟩

/-- Per-cell one-hot constraints for a stack window. -/
def windowClauses [DecidableEq α] (values : List (Option α))
    (slot : Fin w → Option α → V) : Clauses V :=
  (List.finRange w).flatMap fun i => oneHot values (slot i)

/-- A satisfied window block has a semantic window and conversely. -/
theorem holds_windowClauses [DecidableEq α] (a : V → Bool) (values : List (Option α))
    (slot : Fin w → Option α → V) (hc : ∀ x, x ∈ values) :
    Holds a (windowClauses values slot) ↔ ∃ r, Realises a slot r := by
  simp only [windowClauses, holds_flatMap, List.mem_finRange, true_implies,
    holds_oneHot a values _ hc, Realises]
  exact Classical.skolem

/-- Force a particular value at a window address. Outside the window its value is empty. -/
def atValue (slot : Fin w → Option α → V) (i : ℕ) (x : Option α) : Clauses V :=
  if hi : i < w then unit (slot ⟨i, hi⟩ x, true) else if x = none then [] else [[]]

/-- Testing an address agrees with the extended window. -/
theorem holds_atValue {a : V → Bool} {slot : Fin w → Option α → V} {r : Fin w → Option α}
    (h : Realises a slot r) (i : ℕ) (x : Option α) :
    Holds a (atValue slot i x) ↔ extend r i = x := by
  by_cases hi : i < w
  · simpa [atValue, extend, hi, holds_unit] using h ⟨i, hi⟩ x
  · cases x <;> simp [atValue, extend, hi, Holds]

/-- Copy one window address, which may be outside the window, into a destination cell. -/
def copyCell (values : List (Option α)) (src dst : Fin w → Option α → V)
    (i : ℕ) (j : Fin w) : Clauses V :=
  if hi : i < w then
    values.flatMap fun x => guard [(src ⟨i, hi⟩ x, true)] (unit (dst j x, true))
  else unit (dst j none, true)

/-- The copy implications enforce equality under one-hot assignments. -/
theorem holds_copyCell {a : V → Bool} {src dst : Fin w → Option α → V}
    {s t : Fin w → Option α} (hs : Realises a src s) (ht : Realises a dst t)
    (values : List (Option α)) (hc : ∀ x, x ∈ values) (i : ℕ) (j : Fin w) :
    Holds a (copyCell values src dst i j) ↔ t j = extend s i := by
  by_cases hi : i < w
  · rw [copyCell, dif_pos hi, extend, dif_pos hi]
    simp only [holds_flatMap, holds_guard, List.mem_singleton, forall_eq,
      holds_unit, hs _ _, ht _ _]
    exact ⟨fun h => h _ (hc _) rfl, fun h _ _ hx => h.trans hx⟩
  · rw [copyCell, dif_neg hi, extend, dif_neg hi, holds_unit, ht]

/-- Local clauses enforcing one primitive stack operation between two one-hot windows. -/
def stackClauses (values : List (Option α)) (src dst : Fin w → Option α → V)
    (op : StackOp α) : Clauses V :=
  let copy (f : Fin w → ℕ) := (List.finRange w).flatMap fun i => copyCell values src dst (f i) i
  match op with
  | .keep => copy Fin.val
  | .peek x => atValue src 0 x ++ copy Fin.val
  | .pop x => atValue src 0 x ++ copy (fun i => i.val + 1)
  | .push x =>
    (if 0 < w then atValue src (w - 1) none else [[]]) ++
      (List.finRange w).flatMap fun i =>
        if i.val = 0 then unit (dst i (some x), true) else copyCell values src dst (i.val - 1) i

/-- Local stack-window semantics, with overflow ruled out before shifting. -/
def StackEffect (op : StackOp α) (s t : Fin w → Option α) : Prop :=
  match op with
  | .keep => t = s
  | .push x => (0 < w ∧ extend s (w - 1) = none) ∧ t = pushWindow x s
  | .peek x => extend s 0 = x ∧ t = s
  | .pop x => extend s 0 = x ∧ t = popWindow s

/-- The emitted clauses enforce exactly the specified stack-window action. -/
theorem holds_stackClauses {a : V → Bool} {src dst : Fin w → Option α → V}
    {s t : Fin w → Option α} (hs : Realises a src s) (ht : Realises a dst t)
    (values : List (Option α)) (hc : ∀ x, x ∈ values) (op : StackOp α) :
    Holds a (stackClauses values src dst op) ↔ StackEffect op s t := by
  have same (i : Fin w) : extend s i.val = s i := dif_pos i.isLt
  cases op with
  | keep =>
    simp [stackClauses, StackEffect, holds_flatMap, holds_copyCell hs ht values hc, same,
      funext_iff]
  | peek x =>
    simp [stackClauses, StackEffect, holds_append, holds_atValue hs, holds_flatMap, same,
      holds_copyCell hs ht values hc, funext_iff]
  | pop x =>
    simp [stackClauses, StackEffect, holds_append, holds_atValue hs, holds_flatMap, popWindow,
      holds_copyCell hs ht values hc, funext_iff]
  | push x =>
    simp only [stackClauses, StackEffect, holds_append, holds_flatMap, List.mem_finRange,
      true_implies, funext_iff]
    have hroom :
        Holds a (if 0 < w then atValue src (w - 1) none else [[]]) ↔
          0 < w ∧ extend s (w - 1) = none := by
      by_cases hw : 0 < w
      · rw [if_pos hw, holds_atValue hs]
        exact (and_iff_right hw).symm
      · simp [hw, Holds]
    rw [hroom]
    apply and_congr_right
    intro _
    apply forall_congr'
    rintro ⟨i, hi⟩
    cases i with
    | zero => simpa [pushWindow, holds_unit] using ht ⟨0, hi⟩ (some x)
    | succ i => simpa [pushWindow] using holds_copyCell hs ht values hc i ⟨i + 1, hi⟩

/-- The action on actual lists, including the space budget and read check. -/
def ListEffect (w : ℕ) (op : StackOp α) (s t : List α) : Prop :=
  match op with
  | .keep => t = s
  | .push x => s.length < w ∧ t = x :: s
  | .peek x => s.head? = x ∧ t = s
  | .pop x => s.head? = x ∧ t = s.tail

/-- The stack action is exact for actual bounded lists. -/
theorem stackEffect_window {s t : List α} (hs : s.length ≤ w) (ht : t.length ≤ w)
    (op : StackOp α) :
    StackEffect op (window w s) (window w t) ↔ ListEffect w op s t := by
  have eq_of_fit {u : List α} (hu : u.length ≤ w) :
      window w t = window w u ↔ t = u :=
    ⟨window_injective ht hu, congrArg (window w)⟩
  cases op with
  | keep => exact eq_of_fit hs
  | peek x => simp [StackEffect, ListEffect, window_top hs, eq_of_fit hs]
  | pop x =>
    have htail : s.tail.length ≤ w := by
      rw [List.length_tail]
      exact (Nat.sub_le s.length 1).trans hs
    simp [StackEffect, ListEffect, window_top hs, ← window_pop hs, eq_of_fit htail]
  | push x =>
    simp only [StackEffect, window_room, ← window_push]
    exact and_congr_right fun h => eq_of_fit (by simpa using h)

/-- From a genuine source stack, the window relation produces a genuine bounded target stack. -/
theorem stackEffect_actual {s : List α} {r : Fin w → Option α} (hs : s.length ≤ w)
    {op : StackOp α} (h : StackEffect op (window w s) r) :
    ∃ t, t.length ≤ w ∧ window w t = r ∧ ListEffect w op s t := by
  cases op with
  | keep => exact ⟨s, hs, h.symm, rfl⟩
  | push x =>
    have hr := window_room.mp h.1
    exact ⟨x :: s, by simpa using hr, (window_push w x s).trans h.2.symm, hr, rfl⟩
  | peek x =>
    exact ⟨s, hs, h.2.symm, (window_top hs).symm.trans h.1, rfl⟩
  | pop x =>
    exact ⟨s.tail, by rw [List.length_tail]; exact (Nat.sub_le s.length 1).trans hs,
      (window_pop hs).trans h.2.symm, (window_top hs).symm.trans h.1, rfl⟩

end Windows

section Instructions
variable {Λ : Type} [DecidableEq K] [∀ k, DecidableEq (Γ k)]

/-- An actual TM2 instruction with a Boolean register recording whether each read agreed. -/
def instruction (k : K) (op : StackOp (Γ k)) (next : TM2.Stmt Γ Λ Bool) :
    TM2.Stmt Γ Λ Bool :=
  match op with
  | .keep => next
  | .push x => .push k (fun _ => x) next
  | .peek x => .peek k (fun ok y => ok && decide (y = x)) next
  | .pop x => .pop k (fun ok y => ok && decide (y = x)) next

/-- The list relation exactly describes a successful TM2 primitive with a halting continuation. -/
theorem listEffect_stepAux (k : K) (op : StackOp (Γ k)) (w : ℕ)
    (s : ∀ j, List (Γ j)) (t : List (Γ k)) (ht : t.length ≤ w) :
    ListEffect w op (s k) t ↔
      let c := TM2.stepAux (instruction (Λ := Λ) k op .halt) true s
      c.var = true ∧ c.stk k = t := by
  cases op with
  | keep => simp [ListEffect, instruction, eq_comm]
  | push x =>
    simp only [ListEffect, instruction, TM2.stepAux, update_self, true_and]
    constructor
    · exact fun h => h.2.symm
    · intro h
      refine ⟨?_, h.symm⟩
      rwa [← h, List.length_cons, Nat.succ_le_iff] at ht
  | peek x => simp [ListEffect, instruction, eq_comm]
  | pop x => simp [ListEffect, instruction, eq_comm]

end Instructions

/-- A uniform clause count per block gives a bound for their concatenation. -/
private theorem flatMap_length_le (xs : List X) (f : X → List Y) (b : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [List.flatMap_cons, Nat.add_mul, Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

section Size
variable {α V : Type} {w : ℕ}

/-- Pinning an address uses at most one clause of length at most one. -/
private theorem atValue_size (slot : Fin w → Option α → V) (i : ℕ) (x : Option α) :
    (atValue slot i x).length ≤ 1 ∧ ∀ c ∈ atValue slot i x, c.length ≤ 1 := by
  unfold atValue
  split
  · simp [unit]
  · split <;> simp

/-- Copying a cell uses at most one binary clause per possible symbol, or a boundary unit. -/
private theorem copyCell_size (values : List (Option α)) (src dst : Fin w → Option α → V)
    (i : ℕ) (j : Fin w) :
    (copyCell values src dst i j).length ≤ max 1 values.length ∧
      ∀ c ∈ copyCell values src dst i j, c.length ≤ 2 := by
  unfold copyCell
  split
  · constructor
    · exact (flatMap_length_le _ _ 1 (by simp [guard, unit])).trans
        (by simp)
    · intro c hc
      obtain ⟨_, _, hc⟩ := List.mem_flatMap.mp hc
      simp only [guard, List.map_cons, List.map_nil, unit, List.cons_append, List.nil_append,
        List.mem_singleton] at hc
      rw [hc]
      exact le_rfl
  · simp [unit]

/-- A stack instruction has linear clause count and constant clause width. -/
theorem stackClauses_size (values : List (Option α)) (src dst : Fin w → Option α → V)
    (op : StackOp α) :
    (stackClauses values src dst op).length ≤ 1 + w * max 1 values.length ∧
      ∀ c ∈ stackClauses values src dst op, c.length ≤ 2 := by
  let copy (f : Fin w → ℕ) := (List.finRange w).flatMap fun i => copyCell values src dst (f i) i
  have block (f : Fin w → ℕ) :
      (copy f).length ≤ w * max 1 values.length ∧ ∀ c ∈ copy f, c.length ≤ 2 := by
    constructor
    · simpa only [copy, List.length_finRange] using
        flatMap_length_le (List.finRange w) _ _ (fun i _ =>
          (copyCell_size values src dst (f i) i).1)
    · intro c hc
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
      exact (copyCell_size values src dst (f i) i).2 c hi
  have join (f g : Clauses V) (hf : f.length ≤ 1 ∧ ∀ c ∈ f, c.length ≤ 1)
      (hg : g.length ≤ w * max 1 values.length ∧ ∀ c ∈ g, c.length ≤ 2) :
      (f ++ g).length ≤ 1 + w * max 1 values.length ∧ ∀ c ∈ f ++ g, c.length ≤ 2 := by
    refine ⟨by simpa using Nat.add_le_add hf.1 hg.1, fun c hc => ?_⟩
    exact (List.mem_append.mp hc).elim (fun h => (hf.2 c h).trans (by decide)) (hg.2 c)
  cases op with
  | keep => exact join [] (copy Fin.val) (by simp) (block Fin.val)
  | peek x => exact join _ _ (atValue_size src 0 x) (block Fin.val)
  | pop x => exact join _ _ (atValue_size src 0 x) (block (fun i => i.val + 1))
  | push x =>
    unfold stackClauses
    have hp :
        (if 0 < w then atValue src (w - 1) none else [[]]).length ≤ 1 ∧
          ∀ c ∈ (if 0 < w then atValue src (w - 1) none else [[]]), c.length ≤ 1 := by
      by_cases hw : 0 < w
      · simpa [hw] using atValue_size src (w - 1) (none : Option α)
      · simp [hw]
    apply join _ _ hp
    let cell (i : Fin w) :=
      if i.val = 0 then unit (dst i (some x), true) else copyCell values src dst (i.val - 1) i
    have hcell (i : Fin w) :
        (cell i).length ≤ max 1 values.length ∧ ∀ c ∈ cell i, c.length ≤ 2 := by
      unfold cell
      split
      · simp [unit]
      · exact copyCell_size values src dst _ _
    constructor
    · simpa using flatMap_length_le (List.finRange w) cell _ (fun i _ => (hcell i).1)
    · intro c hc
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
      exact (hcell i).2 c hi

/-- Unary bit length of the stack instruction block itself for any bounded numbering. -/
theorem stackClauses_encoded_length (values : List (Option α)) (src dst : Fin w → Option α → V)
    (op : StackOp α) (index : V → ℕ) (N : ℕ) (hindex : ∀ v, index v < N) :
    (CnfSat.encodeFormula (number index (stackClauses values src dst op))).length ≤
      (1 + w * max 1 values.length) * (2 * (N + 3) + 1) := by
  have hs := stackClauses_size values src dst op
  exact (encoded_length_le index _ N 2 hindex hs.2).trans (Nat.mul_le_mul_right _ hs.1)

end Size

section Trace
variable {α : Type} [DecidableEq α] {n w A : ℕ}

/-- A fixed-order, single-stack TM2 program, with reads checked by the Boolean register. -/
def scheduledProgram (ops : Fin n → StackOp α) (i : Fin (n + 1)) :
    TM2.Stmt (fun _ : Unit => α) (Fin (n + 1)) Bool :=
  if hi : i.val < n then
    instruction () (ops ⟨i.val, hi⟩) (.goto (fun _ => (⟨i.val, hi⟩ : Fin n).succ))
  else .halt

/-- A live configuration at one scheduled label, with all earlier reads successful. -/
def scheduledCfg (i : Fin (n + 1)) (s : List α) :
    TM2.Cfg (fun _ : Unit => α) (Fin (n + 1)) Bool :=
  ⟨some i, true, fun _ => s⟩

/-- The successful transitions of the actual TM2 program obey exactly the local list relation. -/
theorem scheduled_step_iff (ops : Fin n → StackOp α) (i : Fin n) (s t : List α)
    (ht : t.length ≤ w) :
    TM2.step (scheduledProgram ops) (scheduledCfg i.castSucc s) =
      some (scheduledCfg i.succ t) ↔ ListEffect w (ops i) s t := by
  have hw : i.val < n := i.isLt
  have hstep :
      TM2.step (scheduledProgram ops) (scheduledCfg i.castSucc s) =
        some (TM2.stepAux (instruction () (ops i) (.goto (fun _ => i.succ))) true
          (fun _ : Unit => s)) := by
    simp [scheduledCfg, scheduledProgram, hw]
  rw [hstep, listEffect_stepAux (Λ := Fin (n + 1)) () (ops i) w (fun _ : Unit => s) t ht]
  cases ops i <;> simp [instruction, scheduledCfg, TM2.Cfg.mk.injEq, funext_iff]

/-- The last label of a scheduled program halts, preserving its stack and register. -/
theorem scheduled_halts (ops : Fin n → StackOp α) (s : List α) :
    TM2.step (scheduledProgram ops) (scheduledCfg (Fin.last n) s) =
      some ⟨none, true, fun _ => s⟩ := by
  simp [scheduledProgram, scheduledCfg]

/-- Bounded accepting runs of the scheduled Mathlib TM2 program between given stack words. -/
def AcceptingTrace (w : ℕ) (ops : Fin n → StackOp α) (first last : List α) : Prop :=
  ∃ s : Fin (n + 1) → List α,
    s 0 = first ∧ s (Fin.last n) = last ∧ (∀ i, (s i).length ≤ w) ∧
    ∀ i : Fin n, TM2.step (scheduledProgram ops) (scheduledCfg i.castSucc (s i.castSucc)) =
      some (scheduledCfg i.succ (s i.succ))

/-- Bundle the scheduled program with the input and output conventions of FinTM2. -/
def scheduledMachine [Fintype α] (ops : Fin n → StackOp α) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => α
  Λ := Fin (n + 1)
  main := 0
  σ := Bool
  initialState := true
  m := scheduledProgram ops

/-- An accepting trace yields the exact Mathlib input/output judgement in n + 1 steps. -/
theorem acceptingTrace_outputs [Fintype α] {ops : Fin n → StackOp α} {first last : List α}
    (h : AcceptingTrace w ops first last) :
    Nonempty (TM2OutputsInTime (scheduledMachine ops) first (some last) (n + 1)) := by
  rcases h with ⟨s, hfirst, hlast, _, hstep⟩
  let next := TM2.step (scheduledProgram ops)
  have live (i : Fin (n + 1)) :
      (flip Option.bind next)^[i.val] (some (scheduledCfg 0 (s 0))) =
        some (scheduledCfg i (s i)) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      simp only [Fin.val_castSucc] at ih
      rw [Fin.val_succ, Function.iterate_succ_apply', ih]
      exact hstep i
  have hstart : initList (scheduledMachine ops) first = scheduledCfg 0 (s 0) := by
    rw [hfirst]
    congr
  have hhalt : haltList (scheduledMachine ops) last =
      (⟨none, true, fun _ : Unit => s (Fin.last n)⟩ : (scheduledMachine ops).Cfg) := by
    rw [hlast]
    congr
  refine ⟨⟨⟨n + 1, ?_⟩, le_rfl⟩⟩
  change (flip Option.bind next)^[n + 1] (some (initList (scheduledMachine ops) first)) =
    some (haltList (scheduledMachine ops) last)
  have hlastLive := live (Fin.last n)
  simp only [Fin.val_last] at hlastLive
  rw [hstart, hhalt, Function.iterate_succ_apply', hlastLive]
  exact scheduled_halts ops _

/-- Typed address of a one-hot bit for one cell in one row. -/
abbrev TraceAtom (n w : ℕ) (α : Type) := Fin (n + 1) × Fin w × Option α

/-- Dense numbering for all row, cell and symbol coordinates. -/
def traceNumbering (symbols : Option α ≃ Fin A) : TraceAtom n w α ≃ Fin ((n + 1) * (w * A)) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) symbols).trans finProdFinEquiv)).trans finProdFinEquiv

/-- Enumerate all symbols including the empty marker in their numbering order. -/
def alphabet (symbols : Option α ≃ Fin A) : List (Option α) :=
  (List.finRange A).map symbols.symm

omit [DecidableEq α] in
/-- The alphabet listing covers every possible cell value. -/
theorem mem_alphabet (symbols : Option α ≃ Fin A) (x : Option α) :
    x ∈ alphabet symbols := by
  exact List.mem_map.mpr ⟨symbols x, List.mem_finRange _, symbols.symm_apply_apply x⟩

/-- Set all coordinates in a row to the given window. -/
def pinWindow (slot : Fin w → Option α → V) (r : Fin w → Option α) : Clauses V :=
  (List.finRange w).flatMap fun i => unit (slot i (r i), true)

omit [DecidableEq α] in
/-- Under a one-hot assignment, pinned coordinates determine the whole window. -/
theorem holds_pinWindow {a : V → Bool} {slot : Fin w → Option α → V}
    {r : Fin w → Option α} (hr : Realises a slot r) (t : Fin w → Option α) :
    Holds a (pinWindow slot t) ↔ r = t := by
  simp only [pinWindow, holds_flatMap, holds_unit, List.mem_finRange, true_implies,
    hr _ _, funext_iff]

/-- Each row is one-hot, each consecutive pair obeys its primitive, and both ends are pinned. -/
def traceClauses (values : List (Option α)) (w : ℕ) (ops : Fin n → StackOp α)
    (first last : List α) : Clauses (TraceAtom n w α) :=
  let slot (i : Fin (n + 1)) (j : Fin w) (x : Option α) : TraceAtom n w α := (i, j, x)
  ((List.finRange (n + 1)).flatMap fun i => windowClauses values (slot i)) ++
  ((List.finRange n).flatMap fun i =>
    stackClauses values (slot i.castSucc) (slot i.succ) (ops i)) ++
  pinWindow (slot 0) (window w first) ++ pinWindow (slot (Fin.last n)) (window w last)

/-- A correct window tableau is equivalent to a genuine accepting trace of the TM2 program. -/
theorem tableau_iff_acceptingTrace (ops : Fin n → StackOp α) {first last : List α}
    (hf : first.length ≤ w) (hl : last.length ≤ w) :
    (∃ r : Fin (n + 1) → Fin w → Option α,
      r 0 = window w first ∧ r (Fin.last n) = window w last ∧
      ∀ i : Fin n, StackEffect (ops i) (r i.castSucc) (r i.succ)) ↔
      AcceptingTrace w ops first last := by
  constructor
  · rintro ⟨r, hfirst, hlast, hstep⟩
    have actual (i : Fin (n + 1)) : ∃ s, s.length ≤ w ∧ window w s = r i := by
      induction i using Fin.induction with
      | zero => exact ⟨first, hf, hfirst.symm⟩
      | succ i ih =>
        obtain ⟨s, hs, he⟩ := ih
        obtain ⟨t, ht, he', _⟩ := stackEffect_actual hs (he.symm ▸ hstep i)
        exact ⟨t, ht, he'⟩
    choose s hs hw using actual
    refine ⟨s, window_injective (hs 0) hf ((hw 0).trans hfirst),
      window_injective (hs _) hl ((hw _).trans hlast), hs, fun i => ?_⟩
    apply (scheduled_step_iff ops i _ _ (hs _)).mpr
    apply (stackEffect_window (hs i.castSucc) (hs i.succ) (ops i)).mp
    rw [hw, hw]
    exact hstep i
  · rintro ⟨s, rfl, rfl, hs, hstep⟩
    exact ⟨fun i => window w (s i), rfl, rfl, fun i =>
      (stackEffect_window (hs i.castSucc) (hs i.succ) (ops i)).mpr
        ((scheduled_step_iff ops i _ _ (hs _)).mp (hstep i))⟩

/-- The bitstring generator uses the existing Left to Solve unary CNF encoding. -/
def encodeTrace (symbols : Option α ≃ Fin A) (w : ℕ) (ops : Fin n → StackOp α)
    (first last : List α) : List Bool :=
  CnfSat.encodeFormula
    (number ((↑) ∘ traceNumbering symbols) (traceClauses (alphabet symbols) w ops first last))

/-- The existing SAT language accepts the output exactly for bounded successful TM2 traces. -/
theorem sat_encodeTrace_iff (symbols : Option α ≃ Fin A) (ops : Fin n → StackOp α)
    {first last : List α} (hf : first.length ≤ w) (hl : last.length ≤ w) :
    CnfSat.sat (encodeTrace symbols w ops first last) ↔ AcceptingTrace w ops first last := by
  rw [encodeTrace, sat_number_iff (Fin.val_injective.comp (traceNumbering symbols).injective),
    ← tableau_iff_acceptingTrace ops hf hl]
  simp only [traceClauses, holds_append, holds_flatMap, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨a, ⟨⟨hr, hs⟩, hf'⟩, hl'⟩
    have hrows (i : Fin (n + 1)) :=
      (holds_windowClauses a (alphabet symbols) _ (mem_alphabet symbols)).mp (hr i)
    choose r hreal using hrows
    exact ⟨r, (holds_pinWindow (hreal 0) _).mp hf',
      (holds_pinWindow (hreal (Fin.last n)) _).mp hl', fun i =>
        (holds_stackClauses (hreal i.castSucc) (hreal i.succ) _ (mem_alphabet symbols) _).mp (hs i)⟩
  · rintro ⟨r, hr0, hrn, hstep⟩
    let a (v : TraceAtom n w α) := decide (r v.1 v.2.1 = v.2.2)
    have hreal (i : Fin (n + 1)) : Realises a (fun j x => (i, j, x)) (r i) :=
      fun _ _ => decide_eq_true_iff
    exact ⟨a, ⟨⟨fun i => (holds_windowClauses a _ _ (mem_alphabet symbols)).mpr ⟨r i, hreal i⟩,
      fun i =>
        (holds_stackClauses (hreal i.castSucc) (hreal i.succ) _ (mem_alphabet symbols) _).mpr
          (hstep i)⟩, (holds_pinWindow (hreal 0) _).mpr hr0⟩,
      (holds_pinWindow (hreal (Fin.last n)) _).mpr hrn⟩

/-- A one-hot row has at most one long clause and a quadratic number of exclusions per cell. -/
private theorem windowClauses_size (values : List (Option α)) (slot : Fin w → Option α → V) :
    (windowClauses values slot).length ≤ w * (1 + values.length * values.length) ∧
      ∀ c ∈ windowClauses values slot, c.length ≤ max 2 values.length := by
  unfold windowClauses
  constructor
  · have bound (i : Fin w) :
        (oneHot values (slot i)).length ≤ 1 + values.length * values.length := by
      have h := flatMap_length_le values
        (fun x => (values.filter fun y => decide (x ≠ y)).map
          fun y => [(slot i x, false), (slot i y, false)])
        values.length (fun _ _ => by simpa only [List.length_map] using List.length_filter_le _ _)
      simp only [oneHot, List.length_cons]
      omega
    simpa only [List.length_finRange] using flatMap_length_le (List.finRange w)
      (fun i => oneHot values (slot i)) _ (fun i _ => bound i)
  · intro c hc
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    rcases List.mem_cons.mp hi with rfl | h
    · simp
    · obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
      change c ∈ (values.filter fun y => decide (x ≠ y)).map
        (fun y => [(slot i x, false), (slot i y, false)]) at hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact le_max_left 2 values.length

omit [DecidableEq α] in
/-- Boundary pins contribute one unit clause per cell. -/
private theorem pinWindow_size (slot : Fin w → Option α → V) (r : Fin w → Option α) :
    (pinWindow slot r).length ≤ w ∧ ∀ c ∈ pinWindow slot r, c.length ≤ 2 := by
  constructor
  · simpa only [pinWindow, List.length_finRange, Nat.mul_one] using
      flatMap_length_le (List.finRange w) (fun i => unit (slot i (r i), true)) 1 (by simp [unit])
  · intro c hc
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    rw [unit, List.mem_singleton] at hi
    subst c
    simp

/-- The full tableau has linear clause count in the number of rows times window width. -/
theorem traceClauses_size (values : List (Option α)) (w : ℕ) (ops : Fin n → StackOp α)
    (first last : List α) :
    (traceClauses values w ops first last).length ≤
      (n + 1) * (w * (1 + values.length * values.length)) +
        n * (1 + w * max 1 values.length) + w + w ∧
      ∀ c ∈ traceClauses values w ops first last, c.length ≤ max 2 values.length := by
  let slot (i : Fin (n + 1)) (j : Fin w) (x : Option α) : TraceAtom n w α := (i, j, x)
  have hrows := flatMap_length_le (List.finRange (n + 1)) (fun i => windowClauses values (slot i))
    _ (fun i _ => (windowClauses_size values (slot i)).1)
  have hsteps := flatMap_length_le (List.finRange n)
    (fun i => stackClauses values (slot i.castSucc) (slot i.succ) (ops i))
    _ (fun i _ => (stackClauses_size values (slot i.castSucc) (slot i.succ) (ops i)).1)
  have hf := pinWindow_size (slot 0) (window w first)
  have hl := pinWindow_size (slot (Fin.last n)) (window w last)
  constructor
  · simp only [traceClauses, List.length_append]
    rw [List.length_finRange] at hrows hsteps
    have h := Nat.add_le_add (Nat.add_le_add hrows hsteps) (Nat.add_le_add hf.1 hl.1)
    simpa only [Nat.add_assoc, slot] using h
  · intro c hc
    simp only [traceClauses, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ((⟨i, _, hi⟩ | ⟨i, _, hi⟩) | h) | h
    · exact (windowClauses_size values (slot i)).2 c hi
    · exact ((stackClauses_size values (slot i.castSucc) (slot i.succ) (ops i)).2 c hi).trans
        (le_max_left ..)
    · exact (hf.2 c h).trans (le_max_left ..)
    · exact (hl.2 c h).trans (le_max_left ..)

/-- Explicit polynomial bit-length bound, counting the cost of unary indices. -/
theorem encodeTrace_length_le (symbols : Option α ≃ Fin A) (w : ℕ) (ops : Fin n → StackOp α)
    (first last : List α) :
    (encodeTrace symbols w ops first last).length ≤
      ((n + 1) * (w * (1 + A * A)) + n * (1 + w * max 1 A) + w + w) *
        (max 2 A * ((n + 1) * (w * A) + 3) + 1) := by
  have h := traceClauses_size (alphabet symbols) w ops first last
  simp only [alphabet, List.length_map, List.length_finRange] at h
  unfold encodeTrace
  exact (encoded_length_le _ _ _ _ (fun v => (traceNumbering symbols v).isLt) h.2).trans
    (Nat.mul_le_mul_right _ h.1)

end Trace

#print axioms runStmt_sound
#print axioms runStmt_complete
#print axioms holds_stackClauses
#print axioms listEffect_stepAux
#print axioms acceptingTrace_outputs
#print axioms sat_encodeTrace_iff
#print axioms encodeTrace_length_le

end OMA.S_opg_p_vs_np.TM2Tableau
