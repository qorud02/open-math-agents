import TM2Multistack

/-!
# CNF for bounded multi-stack TM2 tableaux

AI agents by Baris Ari

Symbolic stack cells are constants or references to the original row. Following a statement
enumerates only the possible observations at peeks, pops and the push boundary. At a leaf,
unit and copy clauses specify the entire successor, including each unchanged stack.
-/

namespace OMA.S_opg_p_vs_np.TM2MultistackCnf

open Turing TM2Tableau
open Function (update update_self update_of_ne Injective)

variable {K : Type} {Γ : K → Type} {Λ σ : Type} {w : ℕ}

/-- A row coordinate determines the type of its possible values. -/
inductive Slot (K : Type) (w : ℕ) where
  | label
  | state
  | cell (k : K) (i : Fin w)
  deriving DecidableEq

/-- Stack emptiness and a halted control label are represented by their own values. -/
abbrev Value (Γ : K → Type) (Λ σ : Type) : Slot K w → Type
  | .label => Option Λ
  | .state => σ
  | .cell k _ => Option (Γ k)

instance [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)] (s : Slot K w) :
    DecidableEq (Value Γ Λ σ s) := by
  cases s <;> unfold Value <;> infer_instance

/-- Finite enumerations supplied to the emitter, with a common bound on value counts. -/
structure Alphabet (Γ : K → Type) (Λ σ : Type) where
  keys : List K
  labels : List (Option Λ)
  states : List σ
  symbols : ∀ k, List (Option (Γ k))
  mem_keys : ∀ k, k ∈ keys
  mem_labels : ∀ q, q ∈ labels
  mem_states : ∀ v, v ∈ states
  mem_symbols : ∀ k x, x ∈ symbols k
  cap : ℕ
  labels_le : labels.length ≤ cap
  states_le : states.length ≤ cap
  symbols_le : ∀ k, (symbols k).length ≤ cap

variable (A : Alphabet Γ Λ σ)

/-- The coordinates of one row, including all cells on every stack. -/
def Alphabet.slots (w : ℕ) : List (Slot K w) :=
  .label :: .state :: A.keys.flatMap fun k => (List.finRange w).map (.cell k)

/-- The row coordinate list covers the full typed window. -/
@[simp] theorem mem_slots (s : Slot K w) : s ∈ A.slots w := by
  cases s with
  | label | state => simp [Alphabet.slots]
  | cell k i =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨k, A.mem_keys k, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩))

/-- All possible values of a row coordinate. -/
def Alphabet.values : (s : Slot K w) → List (Value Γ Λ σ s)
  | .label => A.labels
  | .state => A.states
  | .cell k _ => A.symbols k

/-- The alphabet enumerates every possible coordinate value. -/
@[simp] theorem mem_values (s : Slot K w) (x : Value Γ Λ σ s) : x ∈ A.values s := by
  cases s
  · exact A.mem_labels x
  · exact A.mem_states x
  · exact A.mem_symbols _ x

/-- Read a coordinate from a semantic row. -/
def value (r : Row Γ Λ σ w) : (s : Slot K w) → Value Γ Λ σ s
  | .label => r.label
  | .state => r.state
  | .cell k i => r.stack k i

/-- A row variable family, using any ambient type of propositional atoms. -/
abbrev Vars (Γ : K → Type) (Λ σ : Type) (w : ℕ) (V : Type) :=
  (s : Slot K w) → Value Γ Λ σ s → V

/-- Each coordinate has precisely the true atom denoting its semantic value. -/
def Realises {V : Type} (a : V → Bool) (v : Vars Γ Λ σ w V) (r : Row Γ Λ σ w) : Prop :=
  ∀ s x, a (v s x) = true ↔ value r s = x

/-- Pointwise agreement on row coordinates is equality of rows. -/
theorem row_ext {r t : Row Γ Λ σ w} (h : ∀ s, value r s = value t s) : r = t := by
  have hl := h .label
  have hv := h .state
  have hs : r.stack = t.stack := funext fun k => funext fun i => h (.cell k i)
  cases r
  cases t
  simp_all [value]

/-- An assignment realises at most one semantic row for a given family of atoms. -/
theorem Realises.unique {V : Type} {a : V → Bool} {v : Vars Γ Λ σ w V}
    {r t : Row Γ Λ σ w} (hr : Realises a v r) (ht : Realises a v t) : r = t :=
  row_ext fun s => (hr s _).mp ((ht s _).mpr rfl)

/-- One positive clause followed by negative pairs in nested list order. -/
def oneHot [DecidableEq X] (xs : List X) (v : X → V) : Clauses V :=
  (xs.map fun x => (v x, true)) :: xs.flatMap fun x =>
    xs.flatMap fun y => if x = y then [] else [[(v x, false), (v y, false)]]

/-- Mapping the value list by a function injective there preserves the ordered pair filter. -/
theorem oneHot_map {Y : Type} [DecidableEq X] [DecidableEq Y] (xs : List X) (f : X → Y)
    (v : Y → V) (hf : Set.InjOn f {x | x ∈ xs}) :
    oneHot (xs.map f) v = oneHot xs (v ∘ f) := by
  simp only [oneHot, List.map_map, List.flatMap_map, Function.comp_def]
  congr 1
  refine List.flatMap_congr fun x hx => List.flatMap_congr fun y hy => ?_
  simp only [show f x = f y ↔ x = y from ⟨hf hx hy, congrArg f⟩]

/-- Numbering the literals of a block applies the index to its variable family. -/
theorem number_oneHot [DecidableEq X] (xs : List X) (v : X → V) (idx : V → ℕ) :
    number idx (oneHot xs v) = number id (oneHot xs (idx ∘ v)) := by
  simp only [oneHot, number, List.map_cons, List.map_map, List.map_flatMap,
    Function.comp_def, id_eq]
  congr 1
  refine List.flatMap_congr fun x _ => List.flatMap_congr fun y _ => ?_
  split <;> rfl

/-- The one-hot block selects exactly one of the listed values. -/
private theorem holds_oneHot [DecidableEq X] (xs : List X) (v : X → V) (a : V → Bool)
    (cover : ∀ x, x ∈ xs) :
    Holds a (oneHot xs v) ↔ ∃ x, ∀ y, a (v y) = true ↔ x = y := by
  constructor
  · intro h
    obtain ⟨_, hl, hval⟩ := h _ (List.mem_cons_self ..)
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
    refine ⟨x, fun y => ⟨fun hy => ?_, fun he => he ▸ hval⟩⟩
    by_contra hne
    have hc : [(v x, false), (v y, false)] ∈ oneHot xs v :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, cover x,
        List.mem_flatMap.mpr ⟨y, cover y, by simp [hne]⟩⟩)
    obtain ⟨l, hm, hh⟩ := h _ hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp_all
  · rintro ⟨x, hx⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨(v x, true), List.mem_map.mpr ⟨x, cover x, rfl⟩, (hx x).mpr rfl⟩
    · obtain ⟨y, _, h⟩ := List.mem_flatMap.mp hc
      obtain ⟨z, _, h⟩ := List.mem_flatMap.mp h
      split at h
      · simp at h
      · next hne =>
        obtain rfl := List.mem_singleton.mp h
        by_cases hy : x = y
        · exact ⟨(v z, false), by simp, Bool.eq_false_iff.mpr (fun hz => hne (hy ▸ (hx z).mp hz))⟩
        · exact ⟨(v y, false), by simp, Bool.eq_false_iff.mpr (hy ∘ (hx y).mp)⟩

/-- Impose one-hot constraints at every coordinate. -/
def rowClauses [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)]
    (v : Vars Γ Λ σ w V) : Clauses V :=
  (A.slots w).flatMap fun s => oneHot (A.values s) (v s)

/-- A one-hot block is satisfied exactly when it realises a row. -/
theorem holds_rowClauses [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)]
    (a : V → Bool) (v : Vars Γ Λ σ w V) :
    Holds a (rowClauses A v) ↔ ∃ r, Realises a v r := by
  simp only [rowClauses, holds_flatMap, mem_slots, true_implies]
  simp only [holds_oneHot _ _ _ (mem_values A _)]
  constructor
  · intro h
    let x s := Classical.choose (h s)
    let r : Row Γ Λ σ w := ⟨x .label, x .state, fun k i => x (.cell k i)⟩
    exact ⟨r, fun s => by cases s <;> exact Classical.choose_spec (h _)⟩
  · rintro ⟨r, hr⟩ s
    exact ⟨value r s, hr s⟩

/-- Pin each coordinate to the given row. -/
def pinRow (v : Vars Γ Λ σ w V) (r : Row Γ Λ σ w) : Clauses V :=
  (A.slots w).flatMap fun s => unit (v s (value r s), true)

/-- Pinning all coordinates fixes the label, register and every stack. -/
theorem holds_pinRow {a : V → Bool} {v : Vars Γ Λ σ w V} {r : Row Γ Λ σ w}
    (hr : Realises a v r) (t : Row Γ Λ σ w) :
    Holds a (pinRow A v t) ↔ r = t := by
  simp only [pinRow, holds_flatMap, mem_slots, true_implies, holds_unit, hr _ _]
  exact ⟨row_ext, fun h s => congrArg (fun p => value p s) h⟩

/-- A symbolic cell is a written constant or a copy of an original cell. -/
abbrev Expr (α : Type) (w : ℕ) := Option α ⊕ Fin w

/-- A symbolic description of every cell of every stack. -/
abbrev Windows (Γ : K → Type) (w : ℕ) := ∀ k, Fin w → Expr (Γ k) w

private def readExpr (s : Fin w → Expr α w) (i : ℕ) : Expr α w :=
  if h : i < w then s ⟨i, h⟩ else .inl none

private def evalExpr (s : Fin w → Option α) : Expr α w → Option α
  | .inl x => x
  | .inr i => s i

private def evalWindows (r : Row Γ Λ σ w) (s : Windows Γ w) :
    ∀ k, Fin w → Option (Γ k) := fun k i => evalExpr (r.stack k) (s k i)

/-- Symbolic reads agree with the extended concrete window. -/
private theorem eval_read (r : Fin w → Option α) (s : Fin w → Expr α w) (i : ℕ) :
    evalExpr r (readExpr s i) = extend (fun j => evalExpr r (s j)) i := by
  by_cases hi : i < w <;> simp [readExpr, extend, hi, evalExpr]

private def pushExpr (x : α) (s : Fin w → Expr α w) (i : Fin w) : Expr α w :=
  match i.val with
  | 0 => .inl (some x)
  | j + 1 => readExpr s j

private def popExpr (s : Fin w → Expr α w) (i : Fin w) : Expr α w :=
  readExpr s (i.val + 1)

/-- Evaluating a symbolic push gives the concrete shifted window. -/
private theorem eval_push (r : Fin w → Option α) (s : Fin w → Expr α w) (x : α) :
    (fun i => evalExpr r (pushExpr x s i)) = pushWindow x (fun i => evalExpr r (s i)) := by
  funext ⟨i, hi⟩
  cases i
  · rfl
  · exact eval_read r s _

/-- Evaluating a symbolic pop gives the concrete shifted window. -/
private theorem eval_pop (r : Fin w → Option α) (s : Fin w → Expr α w) :
    (fun i => evalExpr r (popExpr s i)) = popWindow (fun i => evalExpr r (s i)) :=
  funext fun i => eval_read r s (i.val + 1)

/-- Evaluating a stack update preserves all other stacks. -/
private theorem eval_update [DecidableEq K] (r : Row Γ Λ σ w) (s : Windows Γ w)
    (k : K) (t : Fin w → Expr (Γ k) w) :
    evalWindows r (update s k t) =
      update (evalWindows r s) k (fun i => evalExpr (r.stack k) (t i)) := by
  funext j i
  by_cases h : j = k
  · subst j
    simp [evalWindows]
  · simp [evalWindows, update_of_ne h]

/-- Condition a block on observing one specified value in a symbolic cell. -/
private def whenValue [DecidableEq α] (src : Fin w → Option α → V)
    (e : Expr α w) (x : Option α) (f : Clauses V) : Clauses V :=
  match e with
  | .inl y => if y = x then f else []
  | .inr i => guard [(src i x, true)] f

/-- A symbolic comparison enables its consequent exactly at the matched value. -/
private theorem holds_whenValue [DecidableEq α] {a : V → Bool}
    {src : Fin w → Option α → V} {s : Fin w → Option α} (hs : TM2Tableau.Realises a src s)
    (e : Expr α w) (x : Option α) (f : Clauses V) :
    Holds a (whenValue src e x f) ↔ (evalExpr s e = x → Holds a f) := by
  cases e with
  | inl y => by_cases h : y = x <;> simp [whenValue, h, evalExpr, Holds]
  | inr i => simp [whenValue, holds_guard, evalExpr, hs _ _]

/-- Emit the constant or guarded copy for one output cell. -/
private def emitCell (xs : List (Option α)) (src dst : Fin w → Option α → V)
    (j : Fin w) : Expr α w → Clauses V
  | .inl x => unit (dst j x, true)
  | .inr i => copyCell xs src dst i.val j

/-- Under one-hot assignments, the cell clauses enforce the evaluated expression. -/
private theorem holds_emitCell {a : V → Bool}
    {src dst : Fin w → Option α → V} {s t : Fin w → Option α}
    (hs : TM2Tableau.Realises a src s) (ht : TM2Tableau.Realises a dst t)
    (xs : List (Option α)) (cover : ∀ x, x ∈ xs) (j : Fin w) (e : Expr α w) :
    Holds a (emitCell xs src dst j e) ↔ t j = evalExpr s e := by
  cases e with
  | inl x => exact (holds_unit _ _).trans (ht _ _)
  | inr i => simpa [emitCell, evalExpr, extend, i.isLt] using
      holds_copyCell hs ht xs cover i.val j

/-- The leaf specifies both control fields and copies or writes every output stack cell. -/
private def emitLeaf (src dst : Vars Γ Λ σ w V) (q : Option Λ) (v : σ)
    (s : Windows Γ w) : Clauses V :=
  unit (dst .label q, true) ++ unit (dst .state v, true) ++
    A.keys.flatMap fun k => (List.finRange w).flatMap fun i =>
      emitCell (A.symbols k) (fun j => src (.cell k j)) (fun j => dst (.cell k j)) i (s k i)

/-- A leaf enforces the complete successor row. -/
private theorem holds_emitLeaf {a : V → Bool} {src dst : Vars Γ Λ σ w V}
    {r t : Row Γ Λ σ w} (hr : Realises a src r) (ht : Realises a dst t)
    (q : Option Λ) (v : σ) (s : Windows Γ w) :
    Holds a (emitLeaf A src dst q v s) ↔ some ⟨q, v, evalWindows r s⟩ = some t := by
  simp only [emitLeaf, holds_append, holds_unit, ht _ _, holds_flatMap, Alphabet.mem_keys,
    List.mem_finRange, true_implies, Option.some.injEq]
  simp only [holds_emitCell (fun i x => hr (.cell _ i) x) (fun i x => ht (.cell _ i) x)
    _ (A.mem_symbols _) _, value]
  constructor
  · rintro ⟨⟨hq, hv⟩, hs⟩
    exact (row_ext (fun slot => by
      cases slot with
      | label => exact hq
      | state => exact hv
      | cell k i => exact hs k i)).symm
  · rintro rfl
    exact ⟨⟨rfl, rfl⟩, fun _ _ => rfl⟩

section Statement
variable [DecidableEq K] [∀ k, DecidableEq (Γ k)]

/-- The only observations on a statement path are stack reads and push-boundary checks. -/
def stmtClauses (src dst : Vars Γ Λ σ w V) :
    TM2.Stmt Γ Λ σ → σ → Windows Γ w → Clauses V
  | .push k f q, v, s =>
    if 0 < w then
      (A.symbols k).flatMap fun x =>
        whenValue (fun i => src (.cell k i)) (readExpr (s k) (w - 1)) x
          (if x = none then stmtClauses src dst q v (update s k (pushExpr (f v) (s k)))
           else [[]])
    else [[]]
  | .peek k f q, v, s =>
    (A.symbols k).flatMap fun x =>
      whenValue (fun i => src (.cell k i)) (readExpr (s k) 0) x (stmtClauses src dst q (f v x) s)
  | .pop k f q, v, s =>
    (A.symbols k).flatMap fun x =>
      whenValue (fun i => src (.cell k i)) (readExpr (s k) 0) x
        (stmtClauses src dst q (f v x) (update s k (popExpr (s k))))
  | .load f q, v, s => stmtClauses src dst q (f v) s
  | .branch f q p, v, s =>
    if f v then stmtClauses src dst q v s else stmtClauses src dst p v s
  | .goto f, v, s => emitLeaf A src dst (some (f v)) v s
  | .halt, v, s => emitLeaf A src dst none v s

/-- Every guard fixes one observation. Its actual value selects exactly one continuation. -/
theorem holds_stmtClauses {a : V → Bool} {src dst : Vars Γ Λ σ w V}
    {r t : Row Γ Λ σ w} (hr : Realises a src r) (ht : Realises a dst t)
    (q : TM2.Stmt Γ Λ σ) (v : σ) (s : Windows Γ w) :
    Holds a (stmtClauses A src dst q v s) ↔ runStmt w q v (evalWindows r s) = some t := by
  have choose (k : K) (e : Expr (Γ k) w) (f : Option (Γ k) → Clauses V) :
      Holds a ((A.symbols k).flatMap fun x => whenValue (fun i => src (.cell k i)) e x (f x)) ↔
        Holds a (f (evalExpr (r.stack k) e)) := by
    simp only [holds_flatMap, Alphabet.mem_symbols, true_implies,
      holds_whenValue (fun i x => hr (.cell k i) x)]
    exact ⟨fun h => h _ rfl, fun h _ hx => hx ▸ h⟩
  induction q generalizing v s with
  | push k f q ih =>
    by_cases hw : 0 < w
    · rw [stmtClauses, if_pos hw, choose, eval_read, runStmt]
      change Holds a (if extend (evalWindows r s k) (w - 1) = none then _ else _) ↔ _
      by_cases h : extend (evalWindows r s k) (w - 1) = none
      · simp only [h, hw, Option.isNone_none, and_true, if_true, ih _ _, eval_update, eval_push]
        rfl
      · simp [h, hw, Option.isNone_iff_eq_none, Holds]
    · simp [stmtClauses, runStmt, hw, Holds]
  | peek k f q ih =>
    rw [stmtClauses, choose, eval_read]
    exact ih (f v (extend (evalWindows r s k) 0)) s
  | pop k f q ih =>
    rw [stmtClauses, choose, eval_read]
    have hh := ih (f v (extend (evalWindows r s k) 0)) (update s k (popExpr (s k)))
    rw [eval_update, eval_pop] at hh
    exact hh
  | load f q ih => exact ih _ _
  | branch f q p ihq ihp => cases hf : f v <;> simp [stmtClauses, runStmt, hf, ihq, ihp]
  | goto f | halt => exact holds_emitLeaf A hr ht _ _ _

end Statement


section Tableau
variable [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)]

/-- Initially every symbolic cell refers to itself. -/
def identityWindows : Windows Γ w := fun _ i => .inr i

private def stepBlock (program : Λ → TM2.Stmt Γ Λ σ) (src dst : Vars Γ Λ σ w V)
    (q : Option Λ) (v : σ) : Clauses V :=
  match q with
  | none => emitLeaf A src dst none v identityWindows
  | some l => stmtClauses A src dst (program l) v identityWindows

/-- Guard a whole statement by its starting label and register value. -/
def stepClauses (program : Λ → TM2.Stmt Γ Λ σ) (src dst : Vars Γ Λ σ w V) : Clauses V :=
  A.labels.flatMap fun (q : Option Λ) => A.states.flatMap fun (v : σ) =>
    guard [(src .label q, true), (src .state v, true)] (stepBlock A program src dst q v)

/-- A whole row step stutters at halt and otherwise interprets the selected statement. -/
def nextRow (program : Λ → TM2.Stmt Γ Λ σ) (r : Row Γ Λ σ w) : Option (Row Γ Λ σ w) :=
  match r.label with
  | none => some r
  | some q => runStmt w (program q) r.state r.stack

omit [DecidableEq Λ] [DecidableEq σ] in
/-- Given one-hot rows, the clauses enforce the exact bounded transition or reject overflow. -/
theorem holds_stepClauses (program : Λ → TM2.Stmt Γ Λ σ)
    {a : V → Bool} {src dst : Vars Γ Λ σ w V} {r t : Row Γ Λ σ w}
    (hr : Realises a src r) (ht : Realises a dst t) :
    Holds a (stepClauses A program src dst) ↔ nextRow program r = some t := by
  simp only [stepClauses, holds_flatMap, Alphabet.mem_labels, Alphabet.mem_states, true_implies,
    holds_guard, List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_implies,
    implies_true, and_true, and_imp, hr _ _, value]
  have select :
      (∀ l u, r.label = l → r.state = u → Holds a (stepBlock A program src dst l u)) ↔
        Holds a (stepBlock A program src dst r.label r.state) :=
    ⟨fun h => h _ _ rfl rfl, fun h _ _ hl hv => hl ▸ hv ▸ h⟩
  refine select.trans ?_
  cases r with
  | mk label state stack =>
    cases label with
    | none => exact holds_emitLeaf A hr ht none state identityWindows
    | some q => exact holds_stmtClauses A hr ht (program q) state identityWindows

omit [DecidableEq Λ] [DecidableEq σ] in
/-- A fixed source row permits at most one successor across all satisfying assignments. -/
theorem unique_successor (program : Λ → TM2.Stmt Γ Λ σ)
    {a b : V → Bool} {src dst : Vars Γ Λ σ w V} {r t u : Row Γ Λ σ w}
    (har : Realises a src r) (hat : Realises a dst t)
    (hbr : Realises b src r) (hbu : Realises b dst u)
    (ha : Holds a (stepClauses A program src dst)) (hb : Holds b (stepClauses A program src dst)) :
    t = u :=
  Option.some.inj (((holds_stepClauses A program har hat).mp ha).symm.trans
    ((holds_stepClauses A program hbr hbu).mp hb))

/-- A distinct atom for each row, coordinate and coordinate value. -/
abbrev Atom (Γ : K → Type) (Λ σ : Type) (n w : ℕ) :=
  Fin (n + 1) × (Σ s : Slot K w, Value Γ Λ σ s)

/-- View the atoms for one row as a family of row variables. -/
def rowVars (i : Fin (n + 1)) : Vars Γ Λ σ w (Atom Γ Λ σ n w) :=
  fun s x => (i, ⟨s, x⟩)

/-- The common tableau core checks every row and consecutive pair and pins the final row. -/
def pathClauses (program : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (last : Row Γ Λ σ w) :
    Clauses (Atom Γ Λ σ n w) :=
  ((List.finRange (n + 1)).flatMap fun i => rowClauses A (rowVars i)) ++
  ((List.finRange n).flatMap fun i =>
    stepClauses A program (rowVars i.castSucc) (rowVars i.succ)) ++
  pinRow A (rowVars (Fin.last n)) last

/-- Fix the initial row as well as the whole path and final row. -/
def tableauClauses (program : Λ → TM2.Stmt Γ Λ σ) (n : ℕ)
    (first last : Row Γ Λ σ w) : Clauses (Atom Γ Λ σ n w) :=
  pathClauses A program n last ++ pinRow A (rowVars 0) first

/-- The tableau assignment associated with a semantic sequence of rows. -/
def assignment (rows : Fin (n + 1) → Row Γ Λ σ w) (a : Atom Γ Λ σ n w) : Bool :=
  decide (value (rows a.1) a.2.1 = a.2.2)

omit [DecidableEq K] in
/-- The assignment from a sequence of rows realises each row in that sequence. -/
theorem assignment_realises (rows : Fin (n + 1) → Row Γ Λ σ w) (i : Fin (n + 1)) :
    Realises (assignment rows) (rowVars i) (rows i) := by
  intro s x
  change decide (value (rows i) s = x) = true ↔ value (rows i) s = x
  exact ⟨of_decide_eq_true, decide_eq_true⟩

/-- Decode all rows at once, preserving the full final configuration and every transition. -/
theorem holds_pathClauses (program : Λ → TM2.Stmt Γ Λ σ) (n : ℕ) (last : Row Γ Λ σ w)
    (a : Atom Γ Λ σ n w → Bool) :
    Holds a (pathClauses A program n last) ↔
      ∃ rows : Fin (n + 1) → Row Γ Λ σ w, (∀ i, Realises a (rowVars i) (rows i)) ∧
        (∀ i : Fin n, nextRow program (rows i.castSucc) = some (rows i.succ)) ∧
        rows (Fin.last n) = last := by
  simp only [pathClauses, holds_append, holds_flatMap, List.mem_finRange, true_implies,
    holds_rowClauses]
  constructor
  · rintro ⟨⟨hr, hsteps⟩, hlast⟩
    choose rows hreal using hr
    exact ⟨rows, hreal, fun i => (holds_stepClauses A program (hreal i.castSucc)
      (hreal i.succ)).mp (hsteps i), (holds_pinRow A (hreal _) _).mp hlast⟩
  · rintro ⟨rows, hr, hsteps, hlast⟩
    exact ⟨⟨fun i => ⟨rows i, hr i⟩, fun i =>
      (holds_stepClauses A program (hr _) (hr _)).mpr (hsteps i)⟩,
      (holds_pinRow A (hr _) _).mpr hlast⟩

/-- Satisfiability with both rows pinned is equivalent to a sequence of bounded transitions. -/
theorem tableauClauses_iff (program : Λ → TM2.Stmt Γ Λ σ) (n : ℕ)
    (first last : Row Γ Λ σ w) :
    (∃ a, Holds a (tableauClauses A program n first last)) ↔
      ∃ rows : Fin (n + 1) → Row Γ Λ σ w, rows 0 = first ∧ rows (Fin.last n) = last ∧
        ∀ i : Fin n, nextRow program (rows i.castSucc) = some (rows i.succ) := by
  simp only [tableauClauses, holds_append, holds_pathClauses]
  constructor
  · rintro ⟨a, ⟨rows, hr, hsteps, hlast⟩, hfirst⟩
    exact ⟨rows, (holds_pinRow A (hr _) _).mp hfirst, hlast, hsteps⟩
  · rintro ⟨rows, hfirst, hlast, hsteps⟩
    exact ⟨assignment rows, ⟨rows, assignment_realises rows, hsteps, hlast⟩,
      (holds_pinRow A (assignment_realises rows _) _).mpr hfirst⟩

/-- Enumerate atoms in row-major order for dense unary indices. -/
def atoms (n w : ℕ) : List (Atom Γ Λ σ n w) :=
  (List.finRange (n + 1)).flatMap fun i =>
    (A.slots w).flatMap fun s => (A.values s).map fun x => rowVars i s x

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)] in
/-- Every typed atom is present in the numbering list. -/
@[simp] theorem mem_atoms (a : Atom Γ Λ σ n w) : a ∈ atoms A n w := by
  obtain ⟨i, s, x⟩ := a
  exact List.mem_flatMap.mpr ⟨i, by simp,
    List.mem_flatMap.mpr ⟨s, by simp, List.mem_map.mpr ⟨x, by simp, rfl⟩⟩⟩

/-- Number each atom by its first occurrence. Canonical distinct enumerations give consecutive
indices; duplicates are harmless and keep the same upper bound. -/
def index (a : Atom Γ Λ σ n w) : ℕ := (atoms A n w).idxOf a

/-- Every variable index lies below the length of the enumeration. -/
theorem index_lt_atoms (a : Atom Γ Λ σ n w) : index A a < (atoms A n w).length :=
  List.idxOf_lt_length_of_mem (mem_atoms A a)

/-- First occurrences distinguish any two different atoms. -/
theorem index_injective : Injective (index A (n := n) (w := w)) := by
  intro a b h
  exact (List.idxOf_inj (mem_atoms A a)).mp h

/-- The fixed-endpoint formula in the existing unary-index SAT format. -/
def encodeTableau (program : Λ → TM2.Stmt Γ Λ σ) (n : ℕ)
    (first last : Row Γ Λ σ w) : CnfSat.Bits :=
  CnfSat.encodeFormula (number (index A) (tableauClauses A program n first last))

/-- Specialisation to the exact initial and output configurations of the existing tableau. -/
theorem sat_encodeTableau_iff (tm : FinTM2) (A : Alphabet tm.Γ tm.Λ tm.σ)
    [DecidableEq tm.Λ] [DecidableEq tm.σ] [∀ k, DecidableEq (tm.Γ k)]
    (n w : ℕ) (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) :
    CnfSat.sat (encodeTableau A tm.m n (pack w (initList tm input)) (pack w (haltList tm output))) ↔
      TM2Multistack.Tableau tm n w input output := by
  rw [encodeTableau, sat_number_iff (index_injective A), tableauClauses_iff]
  have same (r : Row tm.Γ tm.Λ tm.σ w) : nextRow tm.m r = TM2Multistack.rowStep tm r := by
    cases r with
    | mk q v s => cases q <;> rfl
  simp only [TM2Multistack.Tableau, same]

/-- With the standard width budget, SAT is exactly bounded execution to the given output. -/
theorem sat_bounded_run_iff (tm : FinTM2) (A : Alphabet tm.Γ tm.Λ tm.σ)
    [DecidableEq tm.Λ] [DecidableEq tm.σ] [∀ k, DecidableEq (tm.Γ k)]
    (n w : ℕ) (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁))
    (hw : input.length + n * TM2Multistack.machineBudget tm ≤ w) (ho : output.length ≤ w) :
    CnfSat.sat (encodeTableau A tm.m n (pack w (initList tm input)) (pack w (haltList tm output))) ↔
      Nonempty (TM2OutputsInTime tm input (some output) n) := by
  rw [sat_encodeTableau_iff]
  exact ⟨TM2Multistack.tableau_sound tm ((Nat.le_add_right ..).trans hw) ho,
    TM2Multistack.tableau_complete tm hw⟩

end Tableau


section Size

/-- A simultaneous bound on the number of clauses and the literals per clause. -/
structure SizeBound (f : Clauses V) (count width : ℕ) : Prop where
  count_le : f.length ≤ count
  width_le : ∀ c ∈ f, c.length ≤ width

/-- Increasing either bound preserves the size guarantee. -/
private theorem SizeBound.weaken {f : Clauses V} {c d b e : ℕ} (h : SizeBound f c b)
    (hc : c ≤ d) (hb : b ≤ e) : SizeBound f d e :=
  ⟨h.count_le.trans hc, fun cl hcl => (h.width_le cl hcl).trans hb⟩

/-- Concatenating clause blocks adds their counts and preserves a common width. -/
private theorem SizeBound.append {f g : Clauses V} {c d b : ℕ}
    (hf : SizeBound f c b) (hg : SizeBound g d b) : SizeBound (f ++ g) (c + d) b :=
  ⟨by simpa using Nat.add_le_add hf.count_le hg.count_le,
    fun cl h => (List.mem_append.mp h).elim (hf.width_le cl) (hg.width_le cl)⟩

/-- A uniform output count per list element bounds the flattened length. -/
private theorem length_flatMap_le (xs : List X) (f : X → List Y) (c : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ c) : (xs.flatMap f).length ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [List.flatMap_cons, Nat.add_mul, Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- List-wise concatenation sums counts and preserves a common clause width. -/
private theorem SizeBound.flatMap (xs : List X) (f : X → Clauses V) (c b : ℕ)
    (h : ∀ x ∈ xs, SizeBound (f x) c b) : SizeBound (xs.flatMap f) (xs.length * c) b :=
  ⟨length_flatMap_le xs f c (fun x hx => (h x hx).count_le), fun cl hc => by
    obtain ⟨x, hx, hcl⟩ := List.mem_flatMap.mp hc
    exact (h x hx).width_le cl hcl⟩

/-- Guarding a block adds the guard length to each clause. -/
private theorem SizeBound.guard {f : Clauses V} {c b : ℕ} (h : SizeBound f c b)
    (g : List (V × Bool)) : SizeBound (TM2Tableau.guard g f) c (b + g.length) := by
  refine ⟨by simpa [TM2Tableau.guard] using h.count_le, fun cl hc => ?_⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  simpa [Nat.add_comm] using Nat.add_le_add_right (h.width_le d hd) g.length

/-- A unit clause uses one literal. -/
private theorem unit_size (l : V × Bool) : SizeBound (unit l) 1 1 :=
  ⟨by simp [unit], by simp [unit]⟩

/-- An empty formula needs no clauses. -/
private theorem empty_size (c b : ℕ) : SizeBound ([] : Clauses V) c b :=
  ⟨by simp, by simp⟩

/-- Rejection uses a single empty clause. -/
private theorem reject_size (b : ℕ) : SizeBound ([[]] : Clauses V) 1 b :=
  ⟨by simp, by simp⟩

/-- A symbolic comparison adds at most one literal to each clause. -/
private theorem whenValue_size [DecidableEq α] (src : Fin w → Option α → V)
    (e : Expr α w) (x : Option α) {f : Clauses V} {c b : ℕ} (h : SizeBound f c b) :
    SizeBound (whenValue src e x f) c (b + 1) := by
  cases e with
  | inl y =>
    by_cases he : y = x
    · simpa [whenValue, he] using h.weaken le_rfl (Nat.le_succ b)
    · simpa [whenValue, he] using empty_size c (b + 1) (V := V)
  | inr i => simpa [whenValue] using h.guard [(src i x, true)]

/-- A constant uses a unit clause and a copy uses one implication per value. -/
private theorem emitCell_size (xs : List (Option α)) (src dst : Fin w → Option α → V)
    (j : Fin w) (e : Expr α w) :
    SizeBound (emitCell xs src dst j e) (xs.length + 1) 2 := by
  cases e with
  | inl x => exact (unit_size _).weaken (by omega) (by decide)
  | inr i =>
    simp only [emitCell, copyCell, i.isLt, dif_pos]
    apply (SizeBound.flatMap xs _ 1 2 (fun x _ =>
      (unit_size (dst j x, true)).guard [(src i x, true)])).weaken _ le_rfl
    omega

/-- The number of coordinates of a single row. -/
def rowSlots (w : ℕ) : ℕ := 2 + A.keys.length * w

/-- There are two control coordinates and one coordinate per stack cell. -/
private theorem slots_length (w : ℕ) : (A.slots w).length = rowSlots A w := by
  simp only [Alphabet.slots, List.length_cons, List.length_flatMap, List.length_map,
    List.length_finRange, List.map_const', List.sum_replicate_nat, rowSlots]
  omega

/-- A completed branch needs a linear number of unit and copy clauses. -/
def leafCount (w : ℕ) : ℕ := 2 + A.keys.length * (w * (A.cap + 1))

/-- The leaf uses two control clauses plus the clauses for each output cell. -/
private theorem emitLeaf_size (src dst : Vars Γ Λ σ w V) (q : Option Λ) (v : σ)
    (s : Windows Γ w) :
    SizeBound (emitLeaf A src dst q v s) (leafCount A w) 2 := by
  have hcell (k i) := (emitCell_size (A.symbols k) (fun j => src (.cell k j))
    (fun j => dst (.cell k j)) i (s k i)).weaken (Nat.add_le_add_right (A.symbols_le k) 1) le_rfl
  have hstack (k : K) := SizeBound.flatMap (List.finRange w) _ (A.cap + 1) 2
    (fun i _ => hcell k i)
  have hall := SizeBound.flatMap A.keys _ (w * (A.cap + 1)) 2
    (fun k _ => by simpa only [List.length_finRange] using hstack k)
  exact ((unit_size _).append (unit_size _)).weaken le_rfl (by decide) |>.append hall

/-- A bound on the number of stack observations along any branch of a statement. -/
def observationDepth : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q => observationDepth q + 1
  | .load _ q => observationDepth q
  | .branch _ q p => max (observationDepth q) (observationDepth p)
  | .goto _ | .halt => 0

section
variable [DecidableEq K] [∀ k, DecidableEq (Γ k)]

/-- At most one literal per stack observation, and a width-independent number of branches. -/
theorem stmtClauses_size (src dst : Vars Γ Λ σ w V) (q : TM2.Stmt Γ Λ σ)
    (v : σ) (s : Windows Γ w) :
    SizeBound (stmtClauses A src dst q v s)
      ((A.cap + 1) ^ observationDepth q * leafCount A w) (2 + observationDepth q) := by
  let count (q : TM2.Stmt Γ Λ σ) := (A.cap + 1) ^ observationDepth q * leafCount A w
  have hpos (q : TM2.Stmt Γ Λ σ) : 1 ≤ count q :=
    Nat.succ_le_of_lt (by unfold count leafCount; positivity)
  have concat (k : K) (e : Expr (Γ k) w) (f : Option (Γ k) → Clauses V)
      (q : TM2.Stmt Γ Λ σ) (h : ∀ x, SizeBound (f x) (count q) (2 + observationDepth q)) :
      SizeBound ((A.symbols k).flatMap fun x => whenValue (fun i => src (.cell k i)) e x (f x))
        ((A.cap + 1) * count q) (2 + observationDepth q + 1) :=
    (SizeBound.flatMap _ _ _ _ (fun x _ => whenValue_size _ _ _ (h x))).weaken
      (Nat.mul_le_mul_right _ ((A.symbols_le k).trans (Nat.le_succ _))) le_rfl
  have monotone {q p : TM2.Stmt Γ Λ σ} (h : observationDepth q ≤ observationDepth p) :
      count q ≤ count p := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (Nat.succ_pos _) h)
  change SizeBound _ (count q) _
  induction q generalizing v s with
  | push k f q ih =>
    by_cases hw : 0 < w
    · rw [stmtClauses, if_pos hw]
      let next (x : Option (Γ k)) :=
        if x = none then stmtClauses A src dst q v (update s k (pushExpr (f v) (s k))) else [[]]
      have hb := concat k (readExpr (s k) (w - 1)) next q (fun x => by
        by_cases hx : x = none
        · simpa [next, hx] using ih v (update s k (pushExpr (f v) (s k)))
        · simpa [next, hx] using
            (reject_size (V := V) (2 + observationDepth q)).weaken (hpos q) le_rfl)
      simpa only [next, count, observationDepth, pow_succ', Nat.mul_assoc, Nat.add_assoc] using hb
    · simpa only [stmtClauses, if_neg hw] using (reject_size (V := V) _).weaken (hpos _) le_rfl
  | peek k f q ih =>
    rw [stmtClauses]
    simpa only [count, observationDepth, pow_succ', Nat.mul_assoc, Nat.add_assoc] using
      concat k (readExpr (s k) 0) _ q (fun x => ih (f v x) s)
  | pop k f q ih =>
    rw [stmtClauses]
    simpa only [count, observationDepth, pow_succ', Nat.mul_assoc, Nat.add_assoc] using
      concat k (readExpr (s k) 0) _ q (fun x => ih (f v x) (update s k (popExpr (s k))))
  | load f q ih => exact ih _ _
  | branch f q p ihq ihp =>
    cases hf : f v
    · rw [stmtClauses, if_neg (by simp [hf])]
      exact (ihp _ _).weaken (monotone (le_max_right ..)) (Nat.add_le_add_left (le_max_right ..) _)
    · rw [stmtClauses, if_pos (by simp [hf])]
      exact (ihq _ _).weaken (monotone (le_max_left ..)) (Nat.add_le_add_left (le_max_left ..) _)
  | goto f | halt =>
    simpa [stmtClauses, count, observationDepth] using emitLeaf_size A src dst _ v s

end

/-- Maximum observation depth over the finite set of labels, including halt. -/
def programDepth (program : Λ → TM2.Stmt Γ Λ σ) : ℕ :=
  (A.labels.map fun q => q.elim 0 (fun l => observationDepth (program l))).foldr max 0

/-- Every labelled statement lies within the program observation-depth bound. -/
theorem observationDepth_le (program : Λ → TM2.Stmt Γ Λ σ) (q : Λ) :
    observationDepth (program q) ≤ programDepth A program := by
  have bound (xs : List ℕ) (d : ℕ) (hd : d ∈ xs) : d ≤ xs.foldr max 0 := by
    induction xs with
    | nil => simp at hd
    | cons h hs ih =>
      rcases List.mem_cons.mp hd with rfl | ht
      · exact le_max_left ..
      · exact (ih ht).trans (le_max_right ..)
  exact bound _ _ (List.mem_map.mpr ⟨some q, A.mem_labels _, rfl⟩)

/-- One positive clause and at most a quadratic number of pairs enforce one-hotness. -/
theorem oneHot_size [DecidableEq X] (xs : List X) (v : X → V) :
    SizeBound (oneHot xs v) (1 + xs.length * xs.length) (max xs.length 2) := by
  have pairs : SizeBound (xs.flatMap fun x =>
      xs.flatMap fun y => if x = y then [] else [[(v x, false), (v y, false)]])
      (xs.length * xs.length) 2 := by
    apply SizeBound.flatMap
    intro x _
    suffices SizeBound (xs.flatMap fun y => if x = y then [] else [[(v x, false), (v y, false)]])
        (xs.length * 1) 2 by simpa using this
    apply SizeBound.flatMap
    intro y _
    split
    · exact empty_size _ _
    · exact ⟨by simp, by simp⟩
  have first : SizeBound [xs.map fun x => (v x, true)] 1 (max xs.length 2) := by
    exact ⟨by simp, by simp⟩
  exact first.append (pairs.weaken le_rfl (le_max_right ..))

section
variable [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)]

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)] in
/-- Each slot's list fits in the static register bank for the alphabet. -/
theorem values_length_le (s : Slot K w) : (A.values s).length ≤ A.cap := by
  cases s
  · exact A.labels_le
  · exact A.states_le
  · exact A.symbols_le _

omit [DecidableEq K] in
/-- The one-hot clause count is linear in the number of row coordinates. -/
private theorem rowClauses_size (v : Vars Γ Λ σ w V) :
    SizeBound (rowClauses A v) (rowSlots A w * (1 + A.cap ^ 2)) (max A.cap 2) := by
  rw [rowClauses, ← slots_length]
  apply SizeBound.flatMap
  intro s _
  have h := values_length_le A s
  exact (oneHot_size _ _).weaken
    (Nat.add_le_add_left (by simpa only [pow_two] using Nat.mul_le_mul h h) 1)
    (max_le_max_right 2 h)

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)] in
/-- Pinning a row uses one unit clause per coordinate. -/
private theorem pinRow_size (v : Vars Γ Λ σ w V) (r : Row Γ Λ σ w) :
    SizeBound (pinRow A v r) (rowSlots A w) 1 := by
  simpa [pinRow, slots_length] using SizeBound.flatMap (A.slots w) _ 1 1
    (fun s _ => unit_size (v s (value r s), true))

/-- Maximum number of label, register and stack-observation branches per step. -/
def stepPatterns (program : Λ → TM2.Stmt Γ Λ σ) : ℕ :=
  A.cap ^ 2 * (A.cap + 1) ^ programDepth A program

omit [DecidableEq Λ] [DecidableEq σ] in
/-- Whole steps have a constant number of patterns, linear clause count and constant width. -/
theorem stepClauses_size (program : Λ → TM2.Stmt Γ Λ σ) (src dst : Vars Γ Λ σ w V) :
    SizeBound (stepClauses A program src dst)
      (stepPatterns A program * leafCount A w) (programDepth A program + 4) := by
  let d := programDepth A program
  let count := (A.cap + 1) ^ d * leafCount A w
  have inner (q : Option Λ) (v : σ) :
      SizeBound (stepBlock A program src dst q v) count (2 + d) := by
    cases q with
    | none =>
      apply (emitLeaf_size A src dst none v identityWindows).weaken _ (Nat.le_add_right ..)
      have h : 1 ≤ (A.cap + 1) ^ d := Nat.succ_le_of_lt (by positivity)
      simpa using Nat.mul_le_mul_right (leafCount A w) h
    | some l =>
      have h := observationDepth_le A program l
      exact (stmtClauses_size A src dst (program l) v identityWindows).weaken
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)) (Nat.add_le_add_left h _)
  have h (q : Option Λ) :
      SizeBound (A.states.flatMap fun v => guard [(src .label q, true), (src .state v, true)]
        (stepBlock A program src dst q v))
        (A.cap * count) (d + 4) := by
    have each (v : σ) := (inner q v).guard [(src .label q, true), (src .state v, true)]
    have out := SizeBound.flatMap A.states _ count (d + 4) (fun v _ => by
      convert each v using 1
      simp
      omega)
    exact out.weaken (Nat.mul_le_mul_right _ A.states_le) le_rfl
  have out := (SizeBound.flatMap A.labels _ (A.cap * count) (d + 4) (fun q _ => h q)).weaken
    (Nat.mul_le_mul_right _ A.labels_le) le_rfl
  simpa only [stepClauses, stepPatterns, pow_two, count, d, ← Nat.mul_assoc] using out

/-- Maximum number of indexed variables in the formula. -/
def atomBound (n w : ℕ) : ℕ := (n + 1) * (rowSlots A w * A.cap)

omit [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ k, DecidableEq (Γ k)] in
/-- The enumeration has at most the alphabet cap of atoms per coordinate. -/
theorem atoms_length_le (n w : ℕ) : (atoms A n w).length ≤ atomBound A n w := by
  have perRow (i : Fin (n + 1)) :
      ((A.slots w).flatMap fun s => (A.values s).map (rowVars i s)).length ≤
        rowSlots A w * A.cap := by
    rw [← slots_length]
    apply length_flatMap_le
    intro s _
    simpa only [List.length_map] using values_length_le A s
  simpa only [atoms, atomBound, List.length_finRange] using
    length_flatMap_le (List.finRange (n + 1)) _ _ (fun i _ => perRow i)

/-- Clause count bound including the two exact endpoint checks. -/
def tableauCount (program : Λ → TM2.Stmt Γ Λ σ) (n w : ℕ) : ℕ :=
  (n + 1) * (rowSlots A w * (1 + A.cap ^ 2)) +
    n * (stepPatterns A program * leafCount A w) + rowSlots A w + rowSlots A w

/-- The largest clause is bounded by the alphabet and by the observation depth. -/
def tableauWidth (program : Λ → TM2.Stmt Γ Λ σ) : ℕ :=
  max A.cap (programDepth A program + 4)

/-- Add the clauses for all rows, consecutive transitions and both endpoints. -/
theorem tableauClauses_size (program : Λ → TM2.Stmt Γ Λ σ) (n : ℕ)
    (first last : Row Γ Λ σ w) :
    SizeBound (tableauClauses A program n first last)
      (tableauCount A program n w) (tableauWidth A program) := by
  let b := tableauWidth A program
  have hrow (i : Fin (n + 1)) :
      SizeBound (rowClauses A (rowVars (w := w) i))
        (rowSlots A w * (1 + A.cap ^ 2)) b := by
    apply (rowClauses_size A _).weaken le_rfl
    unfold b tableauWidth
    omega
  have hstep (i : Fin n) :
      SizeBound (stepClauses A program (rowVars (w := w) i.castSucc) (rowVars i.succ))
        (stepPatterns A program * leafCount A w) b :=
    (stepClauses_size A _ _ _).weaken le_rfl (le_max_right ..)
  have hpin (i : Fin (n + 1)) (r : Row Γ Λ σ w) :
      SizeBound (pinRow A (rowVars i) r) (rowSlots A w) b := by
    apply (pinRow_size A _ _).weaken le_rfl
    unfold b tableauWidth
    omega
  have hrows := SizeBound.flatMap (List.finRange (n + 1)) _ _ b (fun i _ => hrow i)
  have hsteps := SizeBound.flatMap (List.finRange n) _ _ b (fun i _ => hstep i)
  simpa only [tableauClauses, pathClauses, tableauCount, List.length_finRange] using
    ((hrows.append hsteps).append (hpin (Fin.last n) last)).append (hpin 0 first)

/-- The SAT encoding has polynomial bit length even when variable indices are written in unary. -/
theorem encodeTableau_length_le (program : Λ → TM2.Stmt Γ Λ σ) (n : ℕ)
    (first last : Row Γ Λ σ w) :
    (encodeTableau A program n first last).length ≤
      tableauCount A program n w * (tableauWidth A program * (atomBound A n w + 3) + 1) := by
  have size := tableauClauses_size A program n first last
  exact (encoded_length_le _ _ _ _ (fun a => (index_lt_atoms A a).trans_le (atoms_length_le A n w))
    size.width_le).trans (Nat.mul_le_mul_right _ size.count_le)

end
end Size

#print axioms holds_rowClauses
#print axioms holds_stmtClauses
#print axioms holds_stepClauses
#print axioms unique_successor
#print axioms sat_encodeTableau_iff
#print axioms sat_bounded_run_iff
#print axioms stepClauses_size
#print axioms encodeTableau_length_le

end OMA.S_opg_p_vs_np.TM2MultistackCnf
