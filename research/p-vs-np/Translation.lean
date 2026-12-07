import DictionaryConstruction

/-!
# Binary-to-unary CNF translation on a finite multistack machine

AI agents by Baris Ari

The controller copies the input before calling the existing dictionary builder. On success it
reads each binary literal from the saved input, prepares the canonical reversed query, and
calls the existing lookup on a fresh copy of the dictionary. It preserves the clause and
polarity bits and writes into a reversed output stack. One final reversal produces the exact
unary encoding. The status bit from the dictionary builder selects the malformed fallback.
-/

namespace OMA.S_opg_p_vs_np.CnfSat.DenseRenumbering

open Computability Function StateTransition Turing

noncomputable section

private abbrev builder := dictionaryConstructionMachine.tm
private abbrev lookup := dictionaryLookupMachine.tm

private inductive Work
  | raw | temp | word | acc | out
  deriving DecidableEq

private instance : Fintype Work where
  elems := {.raw, .temp, .word, .acc, .out}
  complete k := by cases k <;> simp

private inductive Route
  | saveInput | copyInput | saveTable | copyTable | forwardWord | emitIndex
  | clearRaw | clearTable | reverseOutput
  deriving DecidableEq

private instance : Fintype Route where
  elems := {.saveInput, .copyInput, .saveTable, .copyTable, .forwardWord, .emitIndex,
    .clearRaw, .clearTable, .reverseOutput}
  complete r := by cases r <;> simp

private inductive Phase
  | move (route : Route)
  | status | scan | readWord | trim | startFrame | frameWord | reject | stop
  deriving DecidableEq

private instance : Fintype Phase where
  elems := Finset.univ.image Phase.move ∪
    {.status, .scan, .readWord, .trim, .startFrame, .frameWord, .reject, .stop}
  complete p := by cases p <;> simp

private abbrev Key := Work ⊕ (builder.K ⊕ lookup.K)
private abbrev Label := Phase ⊕ (builder.Λ ⊕ lookup.Λ)
private abbrev State := Option Bool
private abbrev Alphabet {K : Type} (_ : K) := Bool
private abbrev Stmt := TM2.Stmt (Alphabet (K := Key)) Label State

private instance : Fintype Key :=
  letI : Fintype builder.K := builder.kFin
  letI : Fintype lookup.K := lookup.kFin
  inferInstanceAs (Fintype (Work ⊕ (builder.K ⊕ lookup.K)))

private instance : Fintype Label :=
  letI : Fintype builder.Λ := builder.ΛFin
  letI : Fintype lookup.Λ := lookup.ΛFin
  inferInstanceAs (Fintype (Phase ⊕ (builder.Λ ⊕ lookup.Λ)))

private abbrev dKey (k : builder.K) : Key := .inr (.inl k)
private abbrev lKey (k : lookup.K) : Key := .inr (.inr k)
private abbrev dIn := dKey builder.k₀
private abbrev dOut := dKey builder.k₁
private abbrev lIn := lKey lookup.k₀
private abbrev lOut := lKey lookup.k₁
private abbrev dLabel (l : builder.Λ) : Label := .inr (.inl l)
private abbrev lLabel (l : lookup.Λ) : Label := .inr (.inr l)

private abbrev Stocks := Key → Bits
private abbrev ControlCfg := TM2.Cfg (Alphabet (K := Key)) Label State

/-- Inject a submachine's stack operations, retaining its local state and redirecting halt. -/
private def lift {K L : Type}
    (key : K → Key) (label : L → Label) (resume : Phase) :
    TM2.Stmt (Alphabet (K := K)) L State → Stmt
  | .push k f q => .push (key k) f (lift key label resume q)
  | .peek k f q => .peek (key k) f (lift key label resume q)
  | .pop k f q => .pop (key k) f (lift key label resume q)
  | .load f q => .load f (lift key label resume q)
  | .branch f p q => .branch f (lift key label resume p) (lift key label resume q)
  | .goto f => .goto (label ∘ f)
  | .halt => .goto (fun _ => .inl resume)

/-- A submachine halt resumes the controller; other labels stay in the same submachine. -/
private def embed {K L : Type}
    (label : L → Label) (resume : Phase) (stackBank : (K → Bits) → Stocks)
    (c : TM2.Cfg (Alphabet (K := K)) L State) : ControlCfg :=
  ⟨some ((c.l.map label).getD (.inl resume)), c.var, stackBank c.stk⟩

/-- A lifted statement executes on the same submachine stacks in one TM2 transition. -/
private theorem lift_correct {K L : Type} [DecidableEq K] (key : K → Key)
    (label : L → Label) (resume : Phase) (stackBank : (K → Bits) → Stocks)
    (read : ∀ s k, stackBank s (key k) = s k)
    (write : ∀ s k v, update (stackBank s) (key k) v = stackBank (update s k v))
    (q : TM2.Stmt (Alphabet (K := K)) L State) (v : State) (s : K → Bits) :
    TM2.stepAux (lift key label resume q) v (stackBank s) =
      embed label resume stackBank (TM2.stepAux q v s) := by
  induction q generalizing v s with
  | push k f q ih => simp only [lift, TM2.stepAux, read, write, ih]
  | peek k f q ih => simp only [lift, TM2.stepAux, read, ih]
  | pop k f q ih => simp only [lift, TM2.stepAux, read, write, ih]
  | load f q ih => exact ih (f v) s
  | branch f p q ihp ihq =>
    cases h : f v <;> simp [lift, h, ihp, ihq]
  | goto f => rfl
  | halt => rfl

/-- A move reverses its source onto up to two destinations, or clears it. -/
private def moveSource : Route → Key
  | .saveInput | .clearRaw => .inl .raw
  | .copyInput | .copyTable => .inl .temp
  | .saveTable | .clearTable => dOut
  | .forwardWord => .inl .word
  | .emitIndex => lOut
  | .reverseOutput => .inl .acc

private def moveTargets : Route → List Key
  | .saveInput | .saveTable | .forwardWord => [.inl .temp]
  | .copyInput => [.inl .raw, dIn]
  | .copyTable => [dOut, lIn]
  | .emitIndex => [.inl .acc]
  | .reverseOutput => [.inl .out]
  | .clearRaw | .clearTable => []

private def moveNext : Route → Label
  | .saveInput => .inl (.move .copyInput)
  | .copyInput => dLabel builder.main
  | .saveTable => .inl (.move .copyTable)
  | .copyTable => .inl (.move .forwardWord)
  | .forwardWord => .inl .startFrame
  | .emitIndex => .inl .scan
  | .clearRaw => .inl .reject
  | .clearTable => .inl (.move .reverseOutput)
  | .reverseOutput => .inl .stop

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))
private abbrev go (p : Phase) : Stmt := jump (.inl p)
private def put (k : Key) (b : Bool) (q : Stmt) : Stmt := .push k (fun _ => b) q

private def readBit (pop : Bool) (k : Key) (empty : Stmt)
    (bit : Bool → Stmt) : Stmt :=
  let next := .branch Option.isSome (.branch (fun s => s.getD false) (bit true) (bit false)) empty
  if pop then .pop k (fun _ x => x) next else .peek k (fun _ x => x) next

/-- The controller keeps the unscanned source on raw and assembles the output on acc. -/
private def control : Phase → Stmt
  | .move route => readBit true (moveSource route) (jump (moveNext route)) fun b =>
    (moveTargets route).foldr (fun k q => put k b q) (go (.move route))
  | .status => readBit true dOut (go (.move .clearRaw)) fun b =>
    if b then go .scan else go (.move .clearRaw)
  | .scan => readBit true (.inl .raw) (go (.move .clearTable)) fun marker =>
    if marker then readBit true (.inl .raw) (go (.move .clearRaw)) fun sign =>
      put (.inl .acc) true (put (.inl .acc) sign (go .readWord))
    else put (.inl .acc) false (go .scan)
  | .readWord => readBit true (.inl .raw) (go (.move .clearRaw)) fun marker =>
    if marker then readBit true (.inl .raw) (go (.move .clearRaw)) fun b =>
      put (.inl .word) b (go .readWord)
    else go .trim
  | .trim => readBit false (.inl .word) (go (.move .saveTable)) fun b =>
    if b then go (.move .saveTable)
    else .pop (.inl .word) (fun _ _ => none) (go .trim)
  | .startFrame => put lIn false (go .frameWord)
  | .frameWord => readBit true (.inl .temp) (jump (lLabel lookup.main)) fun b =>
    put lIn b (put lIn true (go .frameWord))
  | .reject => put (.inl .out) false (.load (fun _ => none) .halt)
  | .stop => .halt

private def program : Label → Stmt
  | .inl phase => control phase
  | .inr (.inl l) => lift dKey dLabel .status (builder.m l)
  | .inr (.inr l) => lift lKey lLabel (.move .emitIndex) (lookup.m l)

private abbrev machine : FinTM2 where
  K := Key
  k₀ := .inl .raw
  k₁ := .inl .out
  Γ := Alphabet
  Λ := Label
  main := .inl (.move .saveInput)
  σ := State
  initialState := none
  m := program

private def atLabel (l : Label) (s : Stocks) : machine.Cfg := ⟨some l, none, s⟩
private abbrev cfg (p : Phase) (s : Stocks) := atLabel (.inl p) s

private abbrev Run (a b : machine.Cfg) (n : ℕ) :=
  EvalsToInTime machine.step a (some b) n

/-- Charge one controller transition before a run. -/
private def prepend {a b c : machine.Cfg} {n : ℕ} (h : machine.step a = some b)
    (run : Run b c n) : Run a c (n + 1) :=
  ⟨⟨run.steps + 1, by rw [iterate_succ_apply]; exact (congrArg _ h).trans run.evals_in_steps⟩,
    Nat.succ_le_succ run.steps_le_m⟩

/-- Relax a time bound. -/
private def relax {a b : machine.Cfg} {n m : ℕ} (run : Run a b n) (h : n ≤ m) : Run a b m :=
  ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

/-- Join two runs and charge their combined bound. -/
private def thenRun {a b c : machine.Cfg} {m n p : ℕ}
    (first : Run a b m) (second : Run b c n) (h : m + n ≤ p) : Run a c p :=
  relax (EvalsToInTime.trans _ _ _ _ _ _ first second) (by omega)

/-- Join successive runs with their summed time bounds. -/
private def chain {a b c : machine.Cfg} {m n : ℕ}
    (first : Run a b m) (second : Run b c n) : Run a c (m + n) :=
  thenRun first second (Nat.le_refl _)

/-- Split a stack bank over the two summands of its key type. -/
private def bank {A B : Type} (a : A → Bits) (b : B → Bits) : A ⊕ B → Bits :=
  Sum.elim a b

/-- Reading the left bank returns its own stack. -/
@[simp] private theorem bank_left {A B : Type} (a : A → Bits) (b : B → Bits) (k : A) :
    bank a b (.inl k) = a k := rfl

/-- Reading the right bank returns its own stack. -/
@[simp] private theorem bank_right {A B : Type} (a : A → Bits) (b : B → Bits) (k : B) :
    bank a b (.inr k) = b k := rfl

/-- An update to a left key leaves the right bank untouched. -/
@[simp] private theorem bank_update_left {A B : Type} [DecidableEq A] [DecidableEq B]
    (a : A → Bits) (b : B → Bits) (k : A) (v : Bits) :
    update (bank a b) (.inl k) v = bank (update a k v) b := by
  funext j
  cases j with
  | inl j => by_cases h : j = k <;> simp [update, h]
  | inr j => simp [update]

/-- An update to a right key leaves the left bank untouched. -/
@[simp] private theorem bank_update_right {A B : Type} [DecidableEq A] [DecidableEq B]
    (a : A → Bits) (b : B → Bits) (k : B) (v : Bits) :
    update (bank a b) (.inr k) v = bank a (update b k v) := by
  funext j
  cases j with
  | inl j => simp [update]
  | inr j => by_cases h : j = k <;> simp [update, h]

/-- Transport the exact number of steps of a subroutine that finishes at a configuration. -/
private theorem iterate_sim {A B : Type} (f : A → Option A) (g : B → Option B) (e : A → B)
    (hs : ∀ {a b}, f a = some b → g (e a) = some (e b))
    (n : ℕ) {a b : A} (h : (flip bind f)^[n] (some a) = some b) :
    (flip bind g)^[n] (some (e a)) = some (e b) := by
  induction n generalizing a with
  | zero => simpa using congrArg (Option.map e) h
  | succ n ih =>
    rw [iterate_succ_apply] at h ⊢
    change (flip bind f)^[n] (f a) = some b at h
    change (flip bind g)^[n] (g (e a)) = some (e b)
    cases hf : f a with
    | none =>
      have hn : (flip bind f)^[n] none = none :=
        iterate_fixed (f := flip bind f) (x := none) rfl n
      rw [hf] at h
      change (flip bind f)^[n] none = some b at h
      rw [hn] at h
      contradiction
    | some c =>
      rw [hs hf]
      exact ih (by simpa [hf] using h)

/-- Run a subroutine in place, finishing at the continuation with its exact output stacks. -/
private def simulate {M : FinTM2} (e : M.Cfg → machine.Cfg)
    (hs : ∀ {a b}, M.step a = some b → machine.step (e a) = some (e b))
    {a b : M.Cfg} {n : ℕ} (run : EvalsToInTime M.step a (some b) n) : Run (e a) (e b) n :=
  ⟨⟨run.steps, iterate_sim _ _ _ hs _ run.evals_in_steps⟩, run.steps_le_m⟩

/-- The builder occupies its own stack bank, and leaves the saved input untouched. -/
private def embedBuilder (w : Work → Bits) (l : lookup.K → Bits)
    (c : builder.Cfg) : machine.Cfg :=
  embed dLabel .status (fun d => bank w (bank d l)) c

/-- A builder transition is simulated without changing the controller stacks. -/
private theorem stepBuilder (w : Work → Bits) (l : lookup.K → Bits) {a b : builder.Cfg}
    (h : builder.step a = some b) :
    machine.step (embedBuilder w l a) = some (embedBuilder w l b) := by
  rcases a with ⟨_ | pc, v, s⟩
  · cases h
  · change some (TM2.stepAux (builder.m pc) v s) = some b at h
    rw [← Option.some.inj h]
    change some (TM2.stepAux (lift dKey dLabel .status (builder.m pc)) v (bank w (bank s l))) = _
    exact congrArg some (lift_correct dKey dLabel .status (fun d => bank w (bank d l))
      (by intros; rfl) (by intros; simp) (builder.m pc) v s)

/-- Lookup similarly preserves every stack outside its own bank. -/
private def embedLookup (w : Work → Bits) (d : builder.K → Bits)
    (c : lookup.Cfg) : machine.Cfg :=
  embed lLabel (.move .emitIndex) (fun l => bank w (bank d l)) c

/-- A lookup transition is simulated without changing the dictionary or controller stacks. -/
private theorem stepLookup (w : Work → Bits) (d : builder.K → Bits) {a b : lookup.Cfg}
    (h : lookup.step a = some b) :
    machine.step (embedLookup w d a) = some (embedLookup w d b) := by
  rcases a with ⟨_ | pc, v, s⟩
  · cases h
  · change some (TM2.stepAux (lookup.m pc) v s) = some b at h
    rw [← Option.some.inj h]
    change some (TM2.stepAux (lift lKey lLabel (.move .emitIndex) (lookup.m pc)) v
      (bank w (bank d s))) = _
    exact congrArg some (lift_correct lKey lLabel (.move .emitIndex) (fun l => bank w (bank d l))
      (by intros; rfl) (by intros; simp) (lookup.m pc) v s)

open scoped Classical in
/-- Prefix a block to each of the distinct destination stacks. -/
private def addPrefix (ks : List Key) (bs : Bits) (s : Stocks) : Stocks :=
  fun k => if k ∈ ks then bs ++ s k else s k

/-- Adding an empty block preserves every stack. -/
@[simp] private theorem prefix_nil (ks : List Key) (s : Stocks) : addPrefix ks [] s = s := by
  funext k
  by_cases h : k ∈ ks <;> simp [addPrefix, h]

/-- An empty list of destinations leaves all stacks unchanged. -/
private theorem prefix_empty (bs : Bits) (s : Stocks) : addPrefix [] bs s = s := by
  funext k
  simp [addPrefix]

/-- Adding a destination overwrites that stack with its prefixed value. -/
private theorem prefix_cons (k : Key) (ks : List Key) (bs : Bits) (s : Stocks) :
    addPrefix (k :: ks) bs s = update (addPrefix ks bs s) k (bs ++ s k) := by
  classical
  funext j
  by_cases h : j = k
  · subst j; simp [addPrefix]
  · rw [update_of_ne h]
    change (if j ∈ k :: ks then bs ++ s j else s j) =
      (if j ∈ ks then bs ++ s j else s j)
    by_cases hm : j ∈ ks
    · rw [if_pos (List.mem_cons_of_mem k hm), if_pos hm]
    · have hn : j ∉ k :: ks := fun hj => hm ((List.mem_cons.mp hj).resolve_left h)
      rw [if_neg hn, if_neg hm]

/-- Two successive prefixes concatenate on each destination. -/
private theorem prefix_append (ks : List Key) (a b : Bits) (s : Stocks) :
    addPrefix ks a (addPrefix ks b s) = addPrefix ks (a ++ b) s := by
  funext k
  by_cases h : k ∈ ks <;> simp [addPrefix, h, List.append_assoc]

/-- Updating a stack outside the destinations commutes with prefixing. -/
private theorem prefix_update (ks : List Key) (bs : Bits) (s : Stocks) (k : Key) (v : Bits)
    (h : k ∉ ks) : addPrefix ks bs (update s k v) = update (addPrefix ks bs s) k v := by
  funext j
  by_cases hj : j = k
  · subst j; simp [addPrefix, h]
  · by_cases hm : j ∈ ks <;> simp [addPrefix, hm, update_of_ne hj]

/-- A sequence of pushes adds one bit to each distinct target before executing its continuation. -/
private theorem pushTargets (ks : List Key) (h : ks.Nodup) (b : Bool) (q : Stmt)
    (v : State) (s : Stocks) :
    TM2.stepAux (ks.foldr (fun k next => put k b next) q) v s =
      TM2.stepAux q v (addPrefix ks [b] s) := by
  induction ks generalizing s with
  | nil => rw [List.foldr_nil, prefix_empty]
  | cons k ks ih =>
    obtain ⟨hk, ht⟩ := List.nodup_cons.mp h
    rw [List.foldr_cons]
    change TM2.stepAux (ks.foldr (fun k next => put k b next) q) v (update s k (b :: s k)) = _
    rw [ih ht, prefix_update _ _ _ _ _ hk, prefix_cons]
    rfl

/-- Each move pushes to any destination at most once. -/
private theorem move_distinct (r : Route) : (moveTargets r).Nodup := by
  cases r <;> simp [moveTargets]

/-- A move always removes bits from a stack outside its destinations. -/
private theorem source_not_target (r : Route) : moveSource r ∉ moveTargets r := by
  cases r <;> simp [moveSource, moveTargets]

/-- The move loop empties the source and adds its reverse to each destination. -/
private def moveRun (r : Route) (xs : Bits) (s : Stocks) (hs : s (moveSource r) = []) :
    Run (cfg (.move r) (update s (moveSource r) xs))
      (atLabel (moveNext r) (addPrefix (moveTargets r) xs.reverse s)) (xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    have hu : update s (moveSource r) [] = s := by
      rw [← hs, update_eq_self]
    simp only [hu, List.reverse_nil, prefix_nil, List.length_nil, Nat.zero_add]
    apply prepend _ (EvalsToInTime.refl _ _)
    change some (TM2.stepAux (control (.move r)) none s) = _
    simp [control, readBit, hs, jump, hu, atLabel]; rfl
  | cons b xs ih =>
    let k := moveSource r
    let ks := moveTargets r
    have he : (addPrefix ks [b] s) k = [] := by
      simp [addPrefix, k, ks, source_not_target, hs]
    have ht : machine.step (cfg (.move r) (update s k (b :: xs))) =
        some (cfg (.move r) (update (addPrefix ks [b] s) k xs)) := by
      change some (TM2.stepAux (control (.move r)) none (update s k (b :: xs))) = _
      cases b <;>
        simp [control, readBit, k, ks, pushTargets, move_distinct, prefix_update,
          source_not_target, jump, atLabel, update_idem] <;> rfl
    simpa only [k, ks, prefix_append, List.reverse_cons, List.length_cons]
      using prepend ht (ih (addPrefix ks [b] s) he)
private def work (r t w a o : Bits) : Work → Bits
  | .raw => r
  | .temp => t
  | .word => w
  | .acc => a
  | .out => o

private def ports {K : Type} [DecidableEq K] (ki ko : K) (i o : Bits) : K → Bits :=
  update (update (fun _ => []) ki i) ko o

/-- The input port contains the designated input bits. -/
@[simp] private theorem ports_in {K : Type} [DecidableEq K] {ki ko : K}
    (h : ki ≠ ko) (i o : Bits) : ports ki ko i o ki = i := by
  simp [ports, update_of_ne h]

/-- The output port contains the designated output bits. -/
@[simp] private theorem ports_out {K : Type} [DecidableEq K] (ki ko : K) (i o : Bits) :
    ports ki ko i o ko = o := by simp [ports]

/-- Updating the input port preserves the separate output port. -/
@[simp] private theorem ports_update_in {K : Type} [DecidableEq K] {ki ko : K}
    (h : ki ≠ ko) (i o v : Bits) : update (ports ki ko i o) ki v = ports ki ko v o := by
  funext k
  by_cases hi : k = ki
  · subst k; simp [h]
  · by_cases ho : k = ko
    · subst k; simp [ports, Ne.symm h]
    · simp [ports, update_of_ne hi, update_of_ne ho]

/-- Updating the output port preserves the stored input. -/
@[simp] private theorem ports_update_out {K : Type} [DecidableEq K] (ki ko : K)
    (i o v : Bits) : update (ports ki ko i o) ko v = ports ki ko i v := by
  simp [ports, update_idem]

/-- The builder uses separate input and output stacks. -/
private theorem builder_ports : builder.k₀ ≠ builder.k₁ := by decide
/-- Lookup uses separate input and output stacks. -/
private theorem lookup_ports : lookup.k₀ ≠ lookup.k₁ := by decide

private abbrev dPorts := ports builder.k₀ builder.k₁
private abbrev lPorts := ports lookup.k₀ lookup.k₁

/-- Read the builder input port in a controller configuration. -/
@[simp] private theorem builder_read_in (i o : Bits) : dPorts i o builder.k₀ = i :=
  ports_in builder_ports i o

/-- Rewrite a controller update to the builder input port. -/
@[simp] private theorem builder_write_in (i o v : Bits) :
    update (dPorts i o) builder.k₀ v = dPorts v o :=
  ports_update_in builder_ports i o v

/-- Read the lookup input port in a controller configuration. -/
@[simp] private theorem lookup_read_in (i o : Bits) : lPorts i o lookup.k₀ = i :=
  ports_in lookup_ports i o

/-- Rewrite a controller update to the lookup input port. -/
@[simp] private theorem lookup_write_in (i o v : Bits) :
    update (lPorts i o) lookup.k₀ v = lPorts v o :=
  ports_update_in lookup_ports i o v

/-- Only the input and output ports of the submachines can be occupied between calls. -/
private abbrev store (r t w a o di dout li lo : Bits) : Stocks :=
  bank (work r t w a o) (bank (dPorts di dout) (lPorts li lo))

/-- Update the saved raw input in the controller bank. -/
@[simp] private theorem work_update_raw (r t w a o v : Bits) :
    update (work r t w a o) .raw v = work v t w a o := by
  funext k
  cases k <;> rfl

/-- Update the temporary stack in the controller bank. -/
@[simp] private theorem work_update_temp (r t w a o v : Bits) :
    update (work r t w a o) .temp v = work r v w a o := by
  funext k
  cases k <;> rfl

/-- Update the current binary word in the controller bank. -/
@[simp] private theorem work_update_word (r t w a o v : Bits) :
    update (work r t w a o) .word v = work r t v a o := by
  funext k
  cases k <;> rfl

/-- Update the reversed output in the controller bank. -/
@[simp] private theorem work_update_acc (r t w a o v : Bits) :
    update (work r t w a o) .acc v = work r t w v o := by
  funext k
  cases k <;> rfl

/-- Update the final output in the controller bank. -/
@[simp] private theorem work_update_out (r t w a o v : Bits) :
    update (work r t w a o) .out v = work r t w a v := by
  funext k
  cases k <;> rfl

/-- An empty stack remains empty when its alphabet is rewritten. -/
@[simp] private theorem cast_list_nil {A B : Type} (h : A = B) :
    cast (congrArg List h) [] = ([] : List B) := by cases h; rfl

/-- A submachine initially has only its input port populated. -/
private theorem initial_ports (M : FinTM2) (hΓ : M.Γ = Alphabet) (x : List (M.Γ M.k₀))
    (xs : Bits) (hx : cast (congrArg List (congrFun hΓ M.k₀)) x = xs)
    (h : M.k₀ ≠ M.k₁) :
    (fun k => cast (congrArg List (congrFun hΓ k)) ((initList M x).stk k)) =
      ports M.k₀ M.k₁ xs [] := by
  funext k
  by_cases hi : k = M.k₀
  · subst k
    simp [initList, hx, h]
  · by_cases ho : k = M.k₁
    · subst k; simp [initList, Ne.symm h]; exact cast_list_nil (congrFun hΓ M.k₁)
    · simp [initList, ports, update_of_ne ho, hi]
      exact cast_list_nil (congrFun hΓ k)

/-- A completed submachine has only its output port populated. -/
private theorem final_ports (M : FinTM2) (hΓ : M.Γ = Alphabet) (x : List (M.Γ M.k₁))
    (xs : Bits) (hx : cast (congrArg List (congrFun hΓ M.k₁)) x = xs)
    (h : M.k₀ ≠ M.k₁) :
    (fun k => cast (congrArg List (congrFun hΓ k)) ((haltList M x).stk k)) =
      ports M.k₀ M.k₁ [] xs := by
  funext k
  by_cases ho : k = M.k₁
  · subst k; simp [haltList, hx]
  · by_cases hi : k = M.k₀
    · subst k; simp [haltList, h]; exact cast_list_nil (congrFun hΓ M.k₀)
    · simp [haltList, ports, ho]
      exact cast_list_nil (congrFun hΓ k)

/-- Start the controller with the input on its raw stack. -/
private theorem init_eq (raw : Bits) :
    initList machine raw = cfg (.move .saveInput) (store raw [] [] [] [] [] [] [] []) := by
  change _ = atLabel (.inl (.move .saveInput)) _
  unfold initList atLabel
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _) | k | k <;> simp [work, ports, machine]

/-- At halt only the final output stack is populated. -/
private theorem halt_eq (out : Bits) :
    haltList machine out = ⟨none, none, store [] [] [] [] out [] [] [] []⟩ := by
  unfold haltList
  congr 1
  funext k
  rcases k with (_ | _ | _ | _ | _) | k | k <;> simp [work, ports, machine]

attribute [local simp] work ports_in ports_out builder_ports lookup_ports

/-- Preserve the raw input while loading one identical copy into the dictionary builder. -/
private def copyInputRun (r : Bits) :
    Run (initList machine r)
      (atLabel (dLabel builder.main) (store r [] [] [] [] r [] [] [])) (2 * r.length + 2) := by
  have saved := moveRun .saveInput r (store [] [] [] [] [] [] [] [] []) (by rfl)
  have copied := moveRun .copyInput r.reverse (store [] [] [] [] [] [] [] [] []) (by rfl)
  simp only [moveSource, moveNext, moveTargets, prefix_cons, prefix_empty, bank_left, bank_right,
    bank_update_left, bank_update_right, builder_read_in, builder_write_in, work,
    List.reverse_reverse, List.length_reverse, List.append_nil, work_update_raw,
    work_update_temp] at saved copied
  rw [init_eq]
  exact thenRun saved copied (by omega)

/-- Interpret the two endpoints of the already-checked dictionary call. -/
private def buildRun (r : Bits) :
    Run (atLabel (dLabel builder.main) (store r [] [] [] [] r [] [] []))
      (cfg .status (store r [] [] [] [] [] (encodeDictionary ((parse r).map dictionary)) [] []))
      (4 * r.length ^ 2 + 9 * r.length + 4) := by
  have h := dictionaryConstructionMachine.outputsFun r
  change EvalsToInTime builder.step (initList builder (List.map id r))
    (some (haltList builder (List.map id (encodeDictionary ((parse r).map dictionary))))) _ at h
  simp only [id, List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, dictionaryConstructionMachine] at h
  have hh := simulate (embedBuilder (work r [] [] [] []) (lPorts [] []))
    (stepBuilder (work r [] [] [] []) (lPorts [] [])) h
  have hi := initial_ports builder rfl r r rfl builder_ports
  let out := encodeDictionary ((parse r).map dictionary)
  have ho := final_ports builder rfl out out rfl builder_ports
  change (initList builder r).stk = dPorts r [] at hi
  change (haltList builder _).stk = dPorts [] _ at ho
  change Run (atLabel (dLabel builder.main)
      (bank (work r [] [] [] []) (bank (initList builder r).stk (lPorts [] []))))
    (cfg .status (bank (work r [] [] [] [])
      (bank (haltList builder (encodeDictionary ((parse r).map dictionary))).stk
        (lPorts [] [])))) _ at hh
  rw [hi, ho] at hh
  exact hh
attribute [local simp] control readBit put jump atLabel bank_update_left bank_update_right
  work_update_raw work_update_temp work_update_word work_update_acc work_update_out
  ports_update_in ports_update_out

/-- Read one complete framed payload, accumulating its bits high end first. -/
private def readWordRun (xs tail prior acc table : Bits) :
    Run (cfg .readWord (store (encodeBitsWithEnd xs ++ tail) [] prior acc [] [] table [] []))
      (cfg .trim (store tail [] (xs.reverse ++ prior) acc [] [] table [] [])) (xs.length + 1) := by
  induction xs generalizing prior with
  | nil =>
    exact prepend (by simp [FinTM2.step, machine, program, encodeBitsWithEnd]; rfl)
      (EvalsToInTime.refl _ _)
  | cons b xs ih =>
    have hs : machine.step
        (cfg .readWord
          (store (encodeBitsWithEnd (b :: xs) ++ tail) [] prior acc [] [] table [] [])) =
        some (cfg .readWord
          (store (encodeBitsWithEnd xs ++ tail) [] (b :: prior) acc [] [] table [] [])) := by
      cases b <;> simp [FinTM2.step, machine, program, encodeBitsWithEnd] <;> rfl
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using prepend hs (ih (b :: prior))

/-- Appending a high zero does not change the canonical name. -/
private theorem normalise_snoc_zero (w : Bits) :
    normalise (w ++ [false]) = normalise w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, normalise, ih]

/-- A word whose high bit is one is already canonical. -/
private theorem normalise_snoc_one (w : Bits) :
    normalise (w ++ [true]) = w ++ [true] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.cons_append, normalise, ih]
    cases w <;> rfl

/-- Remove redundant high zeros, leaving the canonical name reversed. -/
private def trimRun (w tail acc table : Bits) :
    Run (cfg .trim (store tail [] w acc [] [] table [] []))
      (cfg (.move .saveTable)
        (store tail [] (normalise w.reverse).reverse acc [] [] table [] [])) (w.length + 1) := by
  induction w with
  | nil =>
    exact prepend (by simp [FinTM2.step, machine, program]; rfl) (EvalsToInTime.refl _ _)
  | cons b w ih =>
    cases b
    · simpa only [List.reverse_cons, normalise_snoc_zero, List.length_cons] using
        prepend (a := cfg .trim (store tail [] (false :: w) acc [] [] table [] []))
          (by simp [FinTM2.step, machine, program]; rfl) ih
    · simp only [List.reverse_cons, normalise_snoc_one, List.reverse_append, List.reverse_reverse]
      exact relax (prepend (by simp [FinTM2.step, machine, program]; rfl)
        (EvalsToInTime.refl _ _)) (by omega)

/-- Prepend the reverse query frame to the copied dictionary. -/
private def frameRun (w prior tail acc table : Bits) :
    Run (cfg .frameWord (store tail w [] acc [] [] table (encodeBitsWithEnd prior ++ table) []))
      (atLabel (lLabel lookup.main)
        (store tail [] [] acc [] [] table (encodeBitsWithEnd (w.reverse ++ prior) ++ table) []))
      (w.length + 1) := by
  induction w generalizing prior with
  | nil =>
    exact prepend (by simp [FinTM2.step, machine, program]; rfl) (EvalsToInTime.refl _ _)
  | cons b w ih =>
    have hs : machine.step
        (cfg .frameWord
          (store tail (b :: w) [] acc [] [] table (encodeBitsWithEnd prior ++ table) [])) =
        some (cfg .frameWord
          (store tail w [] acc [] [] table (encodeBitsWithEnd (b :: prior) ++ table) [])) := by
      cases b <;> simp [FinTM2.step, machine, program, encodeBitsWithEnd] <;> rfl
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using prepend hs (ih (b :: prior))

/-- Copy the table, restore the canonical word's forward order, and load lookup's input. -/
private def prepareRun (q tail acc table : Bits) :
    Run (cfg (.move .saveTable) (store tail [] q.reverse acc [] [] table [] []))
      (atLabel (lLabel lookup.main)
        (store tail [] [] acc [] [] table (encodeBitsWithEnd q.reverse ++ table) []))
      (2 * table.length + 2 * q.length + 5) := by
  have save := moveRun .saveTable table (store tail [] q.reverse acc [] [] [] [] []) (by rfl)
  have copy := moveRun .copyTable table.reverse
    (store tail [] q.reverse acc [] [] [] [] []) (by rfl)
  have forward := moveRun .forwardWord q.reverse
    (store tail [] [] acc [] [] table table []) (by rfl)
  simp only [moveSource, moveNext, moveTargets, prefix_cons, prefix_empty, bank_left, bank_right,
    bank_update_left, bank_update_right, ports_out, lookup_read_in, lookup_write_in,
    ports_update_out,
    work, work_update_word, work_update_temp, List.reverse_reverse,
    List.length_reverse, List.append_nil] at save copy forward
  have frame := frameRun q [] tail acc table
  simp only [List.append_nil] at frame
  have startFrame : machine.step
      (cfg .startFrame (store tail q [] acc [] [] table table [])) =
      some (cfg .frameWord
        (store tail q [] acc [] [] table (encodeBitsWithEnd [] ++ table) [])) := by
    simp [FinTM2.step, machine, program, encodeBitsWithEnd]; rfl
  exact relax (chain save (chain copy (chain forward (prepend startFrame frame)))) (by omega)

/-- Call the checked lookup with its exact framed input and retain the builder's dictionary. -/
private def lookupRun (q : Bits) (table : List Bits) (tail acc : Bits) :
    Run (atLabel (lLabel lookup.main)
        (store tail [] [] acc [] [] (dictionaryFrames table) (encodeLookup (q, table)) []))
      (cfg (.move .emitIndex)
        (store tail [] [] acc [] [] (dictionaryFrames table) [] (encodeIndex (table.idxOf q))))
      (4 * (encodeLookup (q, table)).length + 7) := by
  have h := dictionaryLookupMachine.outputsFun (q, table)
  change EvalsToInTime lookup.step (initList lookup (List.map id (encodeLookup (q, table))))
    (some (haltList lookup (List.map id (encodeIndex (table.idxOf q))))) _ at h
  simp only [id, List.map_id_fun, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X,
    Polynomial.eval_ofNat, dictionaryLookupMachine] at h
  have hh := simulate (embedLookup (work tail [] [] acc []) (dPorts [] (dictionaryFrames table)))
    (stepLookup (work tail [] [] acc []) (dPorts [] (dictionaryFrames table))) h
  let query := encodeLookup (q, table)
  have hi := initial_ports lookup rfl query query rfl lookup_ports
  let result := encodeIndex (table.idxOf q)
  have ho := final_ports lookup rfl result result rfl lookup_ports
  change (initList lookup (encodeLookup (q, table))).stk =
    lPorts (encodeLookup (q, table)) [] at hi
  change (haltList lookup (encodeIndex (table.idxOf q))).stk =
    lPorts [] (encodeIndex (table.idxOf q)) at ho
  change Run (atLabel (lLabel lookup.main)
      (bank (work tail [] [] acc []) (bank (dPorts [] (dictionaryFrames table))
        (initList lookup (encodeLookup (q, table))).stk)))
    (cfg (.move .emitIndex)
      (bank (work tail [] [] acc []) (bank (dPorts [] (dictionaryFrames table))
        (haltList lookup (encodeIndex (table.idxOf q))).stk))) _ at hh
  rw [hi, ho] at hh
  exact hh

/-- Append the unary index to the reversed output and resume scanning the raw input. -/
private def emitRun (bits tail acc table : Bits) :
    Run (cfg (.move .emitIndex) (store tail [] [] acc [] [] table [] bits))
      (cfg .scan (store tail [] [] (bits.reverse ++ acc) [] [] table [] []))
      (bits.length + 1) := by
  have h := moveRun .emitIndex bits (store tail [] [] acc [] [] table [] []) (by rfl)
  simpa only [moveSource, moveNext, moveTargets, prefix_cons, prefix_empty, bank_left,
    bank_update_left, bank_update_right, ports_update_out, work_update_acc, work] using h
/-- A frame uses two bits per payload bit and one terminator. -/
private theorem frame_length (w : Bits) : (encodeBitsWithEnd w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [encodeBitsWithEnd, List.length_cons]; omega

/-- Every name is at most as long as its source encoding. -/
private theorem word_length_le {f : BinaryFormula} {c : List BinaryLiteral} {l : BinaryLiteral}
    (hc : c ∈ f) (hl : l ∈ c) : l.index.length ≤ (encodeBinary f).length := by
  have hclause : l.index.length ≤ (c.flatMap encodeBinaryLiteral).length := by
    obtain ⟨before, after, rfl⟩ := List.append_of_mem hl
    simp only [List.flatMap_append, List.flatMap_cons, List.length_append, encodeBinaryLiteral,
      List.length_cons, frame_length]
    omega
  induction f with
  | nil => simp at hc
  | cons d f ih =>
    rcases List.mem_cons.mp hc with rfl | hm
    · simp only [encodeBinary, List.length_append, List.length_cons]
      omega
    · have := ih hm
      simp only [encodeBinary, List.length_append, List.length_cons]
      omega

/-- The complete dictionary payload fits within the raw input length. -/
private theorem table_length_le (f : BinaryFormula) :
    (dictionaryFrames (dictionary f)).length ≤ (encodeBinary f).length := by
  simpa only [parse_encode, Option.map_some, encodeDictionary, List.tail_cons]
    using dictionaryConstruction_payload_length_le (encodeBinary f)

private def literalOutput (f : BinaryFormula) (l : BinaryLiteral) : Bits :=
  encodeLiteral ⟨index f l.index, l.polarity⟩

private def literalCost (f : BinaryFormula) : ℕ := 20 * (encodeBinary f).length + 30

/-- Consume one literal, append its unary spelling, and keep the dictionary unchanged. -/
private def literalRun {f : BinaryFormula} {c : List BinaryLiteral} (l : BinaryLiteral)
    (hc : c ∈ f) (hl : l ∈ c) (tail acc : Bits) :
    Run (cfg .scan (store (encodeBinaryLiteral l ++ tail) [] [] acc [] []
        (dictionaryFrames (dictionary f)) [] []))
      (cfg .scan (store tail [] [] ((literalOutput f l).reverse ++ acc) [] []
        (dictionaryFrames (dictionary f)) [] [])) (literalCost f) := by
  let table := dictionaryFrames (dictionary f)
  let w := l.index
  let q := normalise w
  let a := l.polarity :: true :: acc
  let number := encodeIndex (index f w)
  have start : machine.step
      (cfg .scan (store (encodeBinaryLiteral l ++ tail) [] [] acc [] [] table [] [])) =
      some (cfg .readWord (store (encodeBitsWithEnd w ++ tail) [] [] a [] [] table [] [])) := by
    cases l with
    | mk w polarity =>
      cases polarity <;> simp [FinTM2.step, machine, program, encodeBinaryLiteral, w, a] <;> rfl
  have read := readWordRun w tail [] a table
  simp only [List.append_nil] at read
  have trim := trimRun w.reverse tail a table
  simp only [List.reverse_reverse, List.length_reverse] at trim
  have prepare := prepareRun q tail a table
  change Run _ (atLabel (lLabel lookup.main) (store tail [] [] a [] [] table
    (encodeLookup (q, dictionary f)) [])) _ at prepare
  have search := lookupRun q (dictionary f) tail a
  have emit := emitRun number tail a table
  have emitted : Run (cfg (.move .emitIndex) (store tail [] [] a [] [] table [] number))
      (cfg .scan (store tail [] [] ((literalOutput f l).reverse ++ acc) [] [] table [] []))
      (number.length + 1) := by
    simpa only [literalOutput, encodeLiteral, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append,
      ← show number = encodeIndex (index f l.index) from rfl, a]
      using emit
  have run := chain (prepend start read) (chain trim (chain prepare (chain search emitted)))
  exact relax run (by
      have hraw := word_length_le hc hl
      have htable := table_length_le f
      have hlookup := encodeLookup_length_le hc hl
      have hq : 2 * q.length ≤ (encodeLookup (q, dictionary f)).length := by
        simp only [encodeLookup, List.length_append, frame_length, List.length_reverse]
        omega
      have hindex := (index_lt hc hl).trans_le (variables_length_le f)
      have hover := input_overhead_le f
      change _ ≤ 20 * (encodeBinary f).length + 30
      simp only [number, encodeIndex, List.length_append, List.length_replicate,
        List.length_singleton, w, table, q] at *
      omega)

/-- Scan every literal of one clause and then emit its delimiter. -/
private def clauseRun (f : BinaryFormula) (host c : List BinaryLiteral)
    (hc : host ∈ f) (valid : c ⊆ host) (tail acc : Bits) :
    Run (cfg .scan (store (c.flatMap encodeBinaryLiteral ++ false :: tail) [] [] acc [] []
        (dictionaryFrames (dictionary f)) [] []))
      (cfg .scan (store tail [] [] (false :: ((c.flatMap (literalOutput f)).reverse ++ acc)) [] []
        (dictionaryFrames (dictionary f)) [] []))
      (((c.flatMap encodeBinaryLiteral).length + 1) * literalCost f) := by
  induction c generalizing acc with
  | nil =>
    simp only [List.flatMap_nil, List.nil_append, List.reverse_nil, List.length_nil, Nat.zero_add,
      one_mul]
    exact relax (prepend (by simp [FinTM2.step, machine, program]; rfl)
      (EvalsToInTime.refl _ _)) (by simp [literalCost])
  | cons l c ih =>
    have first := literalRun l hc (valid List.mem_cons_self)
      (c.flatMap encodeBinaryLiteral ++ false :: tail) acc
    have rest := ih (fun _ hi => valid (List.mem_cons_of_mem _ hi))
      ((literalOutput f l).reverse ++ acc)
    simp only [List.flatMap_cons, List.append_assoc, List.reverse_append]
    exact thenRun first rest (by
      simp only [List.length_append, Nat.add_assoc, Nat.add_mul]
      have hpos : 1 ≤ (encodeBinaryLiteral l).length := by simp [encodeBinaryLiteral]
      have hm := Nat.mul_le_mul_right (literalCost f) hpos
      simp only [one_mul] at hm
      omega)

/-- Flattening the mapped clause emits exactly the literal output blocks. -/
private theorem clauseOutput_eq (f : BinaryFormula) (c : List BinaryLiteral) :
    (c.map (fun l => (⟨index f l.index, l.polarity⟩ : Literal))).flatMap encodeLiteral =
      c.flatMap (literalOutput f) :=
  List.flatMap_map _ _ _

/-- The repeated-query loop preserves clause structure and produces the exact reversed output. -/
private def scanRun (f g : BinaryFormula) (hg : g ⊆ f) (acc : Bits) :
    Run (cfg .scan (store (encodeBinary g) [] [] acc [] [] (dictionaryFrames (dictionary f)) [] []))
      (cfg .scan (store [] [] []
        ((encodeFormula (g.map (List.map fun l => ⟨index f l.index, l.polarity⟩))).reverse ++ acc)
        [] [] (dictionaryFrames (dictionary f)) [] []))
      ((encodeBinary g).length * literalCost f) := by
  induction g generalizing acc with
  | nil =>
    simpa only [encodeBinary, List.map_nil, encodeFormula, List.reverse_nil, List.nil_append,
      List.length_nil, Nat.zero_mul] using EvalsToInTime.refl machine.step
        (cfg .scan (store [] [] [] acc [] [] (dictionaryFrames (dictionary f)) [] []))
  | cons c g ih =>
    have cur := clauseRun f c c (hg List.mem_cons_self) (List.Subset.refl c) (encodeBinary g) acc
    have rest := ih (fun d hd => hg (List.mem_cons_of_mem _ hd))
      (false :: ((c.flatMap (literalOutput f)).reverse ++ acc))
    simp only [encodeBinary, List.map_cons, encodeFormula, clauseOutput_eq, List.reverse_append,
      List.reverse_cons, List.append_assoc, List.singleton_append]
    exact thenRun cur rest (by
      simp only [List.length_append, List.length_cons, Nat.add_mul]
      omega)
/-- Clear the preserved dictionary and reverse the output once, leaving all work stacks empty. -/
private def finishRun (table out : Bits) :
    Run (cfg .scan (store [] [] [] out.reverse [] [] table [] [])) (haltList machine out)
      (table.length + out.length + 4) := by
  have start : machine.step (cfg .scan (store [] [] [] out.reverse [] [] table [] [])) =
      some (cfg (.move .clearTable) (store [] [] [] out.reverse [] [] table [] [])) := by
    simp [FinTM2.step, machine, program]; rfl
  have clear := moveRun .clearTable table (store [] [] [] out.reverse [] [] [] [] []) (by rfl)
  have reverse := moveRun .reverseOutput out.reverse (store [] [] [] [] [] [] [] [] []) (by rfl)
  simp only [moveSource, moveNext, moveTargets, prefix_cons, prefix_empty, bank_left,
    bank_update_left, bank_update_right, ports_update_out, work, work_update_acc, work_update_out,
    List.reverse_reverse, List.length_reverse, List.append_nil] at clear reverse
  have stop : machine.step (cfg .stop (store [] [] [] [] out [] [] [] [])) =
      some (haltList machine out) := by
    rw [halt_eq]
    rfl
  exact relax (chain (prepend start clear) (chain reverse (prepend stop
    (EvalsToInTime.refl _ _)))) (by omega)

/-- Malformed input discards the saved raw tape and writes the one-empty-clause fallback. -/
private def rejectRun (raw : Bits) :
    Run (cfg .status (store raw [] [] [] [] [] [false] [] []))
      (haltList machine [false]) (raw.length + 3) := by
  have status : machine.step (cfg .status (store raw [] [] [] [] [] [false] [] [])) =
      some (cfg (.move .clearRaw) (store raw [] [] [] [] [] [] [] [])) := by
    simp [FinTM2.step, machine, program]; rfl
  have clear := moveRun .clearRaw raw (store [] [] [] [] [] [] [] [] []) (by rfl)
  simp only [moveSource, moveNext, moveTargets, prefix_empty, bank_update_left,
    work_update_raw] at clear
  have stop : machine.step (cfg .reject (store [] [] [] [] [] [] [] [] [])) =
      some (haltList machine [false]) := by
    rw [halt_eq]
    simp [FinTM2.step, machine, program]; rfl
  exact thenRun (prepend status clear) (prepend stop (EvalsToInTime.refl _ _)) (by omega)

/-- Starting at the builder's success flag is an explicit prepared-input interface. -/
private def preparedRun (f : BinaryFormula) :
    let n := (encodeBinary f).length
    Run (cfg .status (store (encodeBinary f) [] [] [] [] []
        (encodeDictionary (some (dictionary f))) [] []))
      (haltList machine (encodeFormula (renumber f))) (25 * n ^ 2 + 40 * n + 8) := by
  dsimp only
  let raw := encodeBinary f
  let table := dictionaryFrames (dictionary f)
  let out := encodeFormula (renumber f)
  have start : machine.step (cfg .status (store raw [] [] [] [] [] (true :: table) [] [])) =
      some (cfg .scan (store raw [] [] [] [] [] table [] [])) := by
    simp [FinTM2.step, machine, program]; rfl
  have scan := scanRun f f (List.Subset.refl f) []
  simp only [List.append_nil] at scan
  change Run (cfg .scan (store raw [] [] [] [] [] table [] []))
    (cfg .scan (store [] [] [] out.reverse [] [] table [] [])) _ at scan
  have htable := table_length_le f
  have hout := output_length_le_input_sq_add_input f
  have sum : raw.length * literalCost f =
      20 * raw.length ^ 2 + 30 * raw.length := by
    dsimp [literalCost, raw]
    ring
  exact thenRun (prepend start scan) (finishRun table out) (by
    change raw.length * literalCost f + 1 + (table.length + out.length + 4) ≤
      25 * raw.length ^ 2 + 40 * raw.length + 8
    change table.length ≤ raw.length at htable
    change out.length ≤ raw.length ^ 2 + raw.length at hout
    rw [sum]
    omega)

/-- End-to-end execution for every raw bitstring, including malformed encodings. -/
private def translationRun (raw : Bits) :
    Run (initList machine raw) (haltList machine (translate raw))
      (30 * raw.length ^ 2 + 60 * raw.length + 20) := by
  have prefixRun := thenRun (copyInputRun raw) (buildRun raw)
    (p := 4 * raw.length ^ 2 + 11 * raw.length + 6) (by omega)
  cases h : parse raw with
  | none =>
    simp only [h, Option.map_none, encodeDictionary] at prefixRun
    simpa only [translate, h, Option.map_none, Option.getD_none] using
      thenRun prefixRun (rejectRun raw)
        (p := 30 * raw.length ^ 2 + 60 * raw.length + 20) (by omega)
  | some f =>
    rw [← parse_eq_some_iff.mp h] at prefixRun ⊢
    simp only [parse_encode, Option.map_some] at prefixRun
    rw [translate_encode]
    exact thenRun prefixRun (preparedRun f) (by omega)

/-- A finite TM2 computes the exact binary-to-unary CNF translation in quadratic time. -/
def translationMachine : TM2ComputableInPolyTime (id : Bits → Bits) id translate where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 30 * Polynomial.X ^ 2 + 60 * Polynomial.X + 20
  outputsFun raw := by
    change Run (initList machine (List.map id raw))
      (haltList machine (List.map id (translate raw))) _
    simpa only [List.map_id, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat] using translationRun raw

/-- The explicit bound holds on the total, raw-input translation. -/
theorem translationMachine_steps_le (raw : Bits) :
    (translationMachine.outputsFun raw).steps ≤ 30 * raw.length ^ 2 + 60 * raw.length + 20 := by
  have h := (translationMachine.outputsFun raw).steps_le_m
  change _ ≤ (30 * Polynomial.X ^ 2 + 60 * Polynomial.X + 20 : Polynomial ℕ).eval raw.length at h
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat] using h

/-- The computed forward map preserves satisfiability for all raw inputs. -/
theorem translationMachine_preserves_sat (raw : Bits) : sat (translate raw) ↔ binarySat raw :=
  sat_translate raw

#print axioms scanRun
#print axioms preparedRun
#print axioms translationMachine
#print axioms translationMachine_steps_le
#print axioms translationMachine_preserves_sat
end

end OMA.S_opg_p_vs_np.CnfSat.DenseRenumbering
