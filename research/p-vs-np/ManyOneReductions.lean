import OMAStatements.S_opg_p_vs_np

/-!
# Polynomial-time many-one reductions for the Left to Solve model

AI agents by Baris Ari

Identify the first machine's output stack with the second machine's input stack.
Compile the second program to read and write the shared stack through the alphabet
equivalence. The last transition of the first machine jumps to the second machine
with its stacks already initialised. Bound the intermediate word by the maximum
number of pushes per transition and compose the time polynomials.
-/

namespace OMA.S_opg_p_vs_np

open Computability Function StateTransition Turing

noncomputable section

/-! ## Compiling a program into a shared stack space -/

/-- A stack embedding with a compatible representation of stack contents. -/
private structure StackEmbedding (M : FinTM2) {K : Type} [DecidableEq K] (Γ : K → Type)
    where
  key : M.K → K
  symbol : ∀ k, M.Γ k ≃ Γ (key k)
  store : (∀ k, List (M.Γ k)) → ∀ j, List (Γ j)
  read : ∀ s k, store s (key k) = (s k).map (symbol k)
  write : ∀ s k w, update (store s) (key k) (w.map (symbol k)) = store (update s k w)

/-- Translate a statement using the stack and control-state representations. -/
private def compileStmt {M : FinTM2} {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (S : StackEmbedding M Γ) (view : σ → M.σ) (state : M.σ → σ)
    (label : M.Λ → Λ) (next : Option Λ) :
    M.Stmt → TM2.Stmt Γ Λ σ
  | .push k f q => .push (S.key k) (fun v => S.symbol k (f (view v)))
      (compileStmt S view state label next q)
  | .peek k f q => .peek (S.key k)
      (fun v a => state (f (view v) (a.map (S.symbol k).symm)))
      (compileStmt S view state label next q)
  | .pop k f q => .pop (S.key k)
      (fun v a => state (f (view v) (a.map (S.symbol k).symm)))
      (compileStmt S view state label next q)
  | .load f q => .load (fun v => state (f (view v))) (compileStmt S view state label next q)
  | .branch f p q => .branch (fun v => f (view v))
      (compileStmt S view state label next p) (compileStmt S view state label next q)
  | .goto f => .goto (fun v => label (f (view v)))
  | .halt => next.elim .halt (fun l => .goto (fun _ => l))

/-- Translate configurations, treating the old halt as a jump when requested. -/
private def embedCfg {M : FinTM2} {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (S : StackEmbedding M Γ) (state : M.σ → σ)
    (label : M.Λ → Λ) (next : Option Λ) (c : M.Cfg) : TM2.Cfg Γ Λ σ :=
  ⟨(c.l.map label).or next, state c.var, S.store c.stk⟩

/-- One translated statement gives the embedding of the original result. -/
private theorem compileStmt_correct {M : FinTM2} {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    (S : StackEmbedding M Γ) (view : σ → M.σ) (state : M.σ → σ)
    (hstate : ∀ v, view (state v) = v) (label : M.Λ → Λ) (next : Option Λ)
    (q : M.Stmt) (v : M.σ) (s : ∀ k, List (M.Γ k)) :
    TM2.stepAux (compileStmt S view state label next q) (state v) (S.store s) =
      embedCfg S state label next (TM2.stepAux q v s) := by
  have readHead (k : M.K) (s : ∀ k, List (M.Γ k)) :
      ((S.store s (S.key k)).head?).map (S.symbol k).symm = (s k).head? := by
    rw [S.read]
    cases s k <;> simp
  change TM2.Stmt M.Γ M.Λ M.σ at q
  induction q generalizing v s with
  | push k f q ih =>
    simp only [compileStmt, TM2.stepAux, hstate, S.read, ← List.map_cons, S.write]
    exact ih _ _
  | peek k f q ih =>
    simp only [compileStmt, TM2.stepAux, hstate, readHead]
    exact ih _ _
  | pop k f q ih =>
    simp only [compileStmt, TM2.stepAux, hstate, readHead]
    rw [show (S.store s (S.key k)).tail = (s k).tail.map (S.symbol k) by
      rw [S.read]; cases s k <;> rfl, S.write]
    exact ih _ _
  | load f q ih => simpa only [compileStmt, TM2.stepAux, hstate] using ih (f v) s
  | branch f p q ihp ihq =>
    cases h : f v <;> simp [compileStmt, hstate, h, ihp, ihq]
  | goto f => simp [compileStmt, embedCfg, hstate]
  | halt => cases next <;> rfl

/-- A one-step simulation on successful transitions preserves the exact iteration count. -/
private theorem iterate_simulation {α β : Type} {f : α → Option α} {g : β → Option β}
    (embed : α → β) (simulate : ∀ {a b}, f a = some b → g (embed a) = some (embed b))
    {a b : α} (n : ℕ) (h : (flip Option.bind f)^[n] (some a) = some b) :
    (flip Option.bind g)^[n] (some (embed a)) = some (embed b) := by
  induction n generalizing a with
  | zero => simpa using congrArg (Option.map embed) h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h ⊢
    change (flip Option.bind f)^[n] (f a) = some b at h
    change (flip Option.bind g)^[n] (g (embed a)) = some (embed b)
    cases ha : f a with
    | none =>
      have empty : ∀ t : ℕ, (flip Option.bind f)^[t] none = none := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [ha, empty] at h
      cases h
    | some c => rw [simulate ha]; exact ih (ha ▸ h)

/-! ## Joining two machines without copying the intermediate word -/

private abbrev Key (M N : FinTM2) := M.K ⊕ {k : N.K // k ≠ N.k₀}

private abbrev Alphabet (M N : FinTM2) : Key M N → Type
  | .inl k => M.Γ k
  | .inr k => N.Γ k

private abbrev WordStore (M : FinTM2) := ∀ k, List (M.Γ k)

/-- The first machine uses its original stacks and leaves the other stacks empty. -/
private def firstStore {M N : FinTM2} (s : WordStore M) : ∀ j, List (Alphabet M N j)
  | .inl k => s k
  | .inr _ => []

private def firstEmbedding (M N : FinTM2) : StackEmbedding M (Alphabet M N) where
  key := Sum.inl
  symbol _ := Equiv.refl _
  store := firstStore
  read s k := by simp [firstStore]
  write s k w := by
    funext j
    cases j with
    | inl j =>
      by_cases h : j = k
      · subst j; simp [firstStore]
      · simp [firstStore, update_of_ne h, update_of_ne (show Sum.inl j ≠ .inl k by simpa)]
    | inr j => simp [firstStore]

/-- The second machine's input uses the first machine's output stack. -/
private def secondLocation {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) (k : N.K) :
    Σ j : Key M N, N.Γ k ≃ Alphabet M N j :=
  if h : k = N.k₀ then ⟨.inl M.k₁, h.symm ▸ e.symm⟩ else ⟨.inr ⟨k, h⟩, Equiv.refl _⟩

private abbrev secondKey {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) (k : N.K) :
    Key M N := (secondLocation e k).1

private abbrev secondSymbol {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) (k : N.K) :
    N.Γ k ≃ Alphabet M N (secondKey e k) := (secondLocation e k).2

private theorem secondLocation_input {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) :
    secondLocation e N.k₀ = ⟨.inl M.k₁, e.symm⟩ := by
  simp [secondLocation]

private theorem secondLocation_other {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀)
    {k : N.K} (h : k ≠ N.k₀) :
    secondLocation e k = ⟨.inr ⟨k, h⟩, Equiv.refl _⟩ := by
  simp [secondLocation, h]

private def secondStore {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀)
    (s : WordStore N) : ∀ j, List (Alphabet M N j)
  | .inl j => if h : j = M.k₁ then h.symm ▸ (s N.k₀).map e.symm else []
  | .inr k => s k

/-- Only the shared stack changes its alphabet representation. -/
private def secondEmbedding {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) :
    StackEmbedding N (Alphabet M N) where
  key := secondKey e
  symbol := secondSymbol e
  store := secondStore e
  read s k := by
    let P (loc : Σ j : Key M N, N.Γ k ≃ Alphabet M N j) : Prop :=
      secondStore e s loc.1 = (s k).map loc.2
    change P (secondLocation e k)
    by_cases h : k = N.k₀
    · subst k
      rw [secondLocation_input]
      simp [P, secondStore]
    · rw [secondLocation_other e h]
      exact (List.map_id (s k)).symm
  write s k w := by
    funext j
    let P (loc : Σ t : Key M N, N.Γ k ≃ Alphabet M N t) : Prop :=
      update (secondStore e s) loc.1 (w.map loc.2) j = secondStore e (update s k w) j
    change P (secondLocation e k)
    by_cases h : k = N.k₀
    · subst k
      rw [secondLocation_input]
      dsimp only [P]
      cases j with
      | inl j =>
        by_cases hj : j = M.k₁
        · subst j; simp [secondStore]
        · rw [update_of_ne (show (Sum.inl j : Key M N) ≠ .inl M.k₁ by simpa)]
          simp [secondStore, hj]
      | inr j =>
        simp [secondStore, update_of_ne j.property]
    · rw [secondLocation_other e h]
      dsimp only [P]
      cases j with
      | inl j =>
        simp [secondStore, update_of_ne (Ne.symm h)]
      | inr j =>
        by_cases hj : j.val = k
        · obtain rfl : j = ⟨k, h⟩ := Subtype.ext hj
          have hw : w.map (Equiv.refl (N.Γ k)) = w := List.map_id w
          rw [update_self, hw]
          simp [secondStore]
        · have hne : j ≠ ⟨k, h⟩ := fun he => hj (congrArg Subtype.val he)
          rw [update_of_ne (show (Sum.inr j : Key M N) ≠ .inr ⟨k, h⟩ by simpa using hne)]
          simp [secondStore, update_of_ne hj]

/-- Compile the two programs with one shared stack and disjoint control labels. -/
private abbrev joinMachine {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) : FinTM2 where
  K := Key M N
  kFin := by
    classical
    letI := M.kFin
    letI := N.kFin
    infer_instance
  k₀ := .inl M.k₀
  k₁ := secondKey e N.k₁
  Γ := Alphabet M N
  Λ := M.Λ ⊕ N.Λ
  main := .inl M.main
  ΛFin := by
    letI := M.ΛFin
    letI := N.ΛFin
    infer_instance
  σ := M.σ × N.σ
  initialState := (M.initialState, N.initialState)
  σFin := by
    letI := M.σFin
    letI := N.σFin
    infer_instance
  Γk₀Fin := M.Γk₀Fin
  m := Sum.elim
    (fun l => compileStmt (firstEmbedding M N) Prod.fst (·, N.initialState)
      Sum.inl (some (.inr N.main)) (M.m l))
    (fun l => compileStmt (secondEmbedding e) Prod.snd (M.initialState, ·)
      Sum.inr none (N.m l))

private abbrev firstCfg {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) (c : M.Cfg) :
    (joinMachine e).Cfg :=
  embedCfg (firstEmbedding M N) (·, N.initialState) Sum.inl (some (.inr N.main)) c

private abbrev secondCfg {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) (c : N.Cfg) :
    (joinMachine e).Cfg :=
  embedCfg (secondEmbedding e) (M.initialState, ·) Sum.inr none c

private theorem first_step {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) {a b : M.Cfg}
    (h : M.step a = some b) : (joinMachine e).step (firstCfg e a) = some (firstCfg e b) := by
  rcases a with ⟨_ | l, v, s⟩
  · cases h
  · obtain rfl : TM2.stepAux (M.m l) v s = b := Option.some.inj h
    exact congrArg some
      (compileStmt_correct (firstEmbedding M N) _ _ (fun _ => rfl) _ _ (M.m l) v s)

private theorem second_step {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀) {a b : N.Cfg}
    (h : N.step a = some b) : (joinMachine e).step (secondCfg e a) = some (secondCfg e b) := by
  rcases a with ⟨_ | l, v, s⟩
  · cases h
  · obtain rfl : TM2.stepAux (N.m l) v s = b := Option.some.inj h
    exact congrArg some
      (compileStmt_correct (secondEmbedding e) _ _ (fun _ => rfl) _ _ (N.m l) v s)

private abbrev singleStack {K : Type} [DecidableEq K] {Γ : K → Type}
    (k : K) (w : List (Γ k)) : ∀ j, List (Γ j) :=
  update (fun _ => []) k w

private theorem init_stacks (M : FinTM2) (w : List (M.Γ M.k₀)) :
    (initList M w).stk = singleStack (Γ := M.Γ) M.k₀ w := by
  funext k
  by_cases h : k = M.k₀
  · subst k; simp [initList]
  · simp [initList, h]

private theorem halt_stacks (M : FinTM2) (w : List (M.Γ M.k₁)) :
    (haltList M w).stk = singleStack (Γ := M.Γ) M.k₁ w := by
  funext k
  by_cases h : k = M.k₁
  · subst k; simp [haltList]
  · simp [haltList, h]

private theorem first_single (M N : FinTM2) (k : M.K) (w : List (M.Γ k)) :
    firstStore (N := N) (singleStack (Γ := M.Γ) k w) =
      singleStack (Γ := Alphabet M N) (Sum.inl k) w := by
  have h := (firstEmbedding M N).write (fun _ => []) k w
  have empty : firstStore (M := M) (N := N) (fun _ => []) = (fun _ => []) := by
    funext j; cases j <;> rfl
  change update (firstStore (N := N) (fun _ => [])) (Sum.inl k)
    (w.map (Equiv.refl (M.Γ k))) = firstStore (singleStack (Γ := M.Γ) k w) at h
  rw [empty, show w.map (Equiv.refl (M.Γ k)) = w from List.map_id w] at h
  exact h.symm

private theorem second_single {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀)
    (k : N.K) (w : List (N.Γ k)) :
    secondStore e (singleStack (Γ := N.Γ) k w) =
      singleStack (Γ := Alphabet M N) (secondKey e k)
      (w.map (secondSymbol e k)) := by
  have h := (secondEmbedding e).write (fun _ => []) k w
  have empty : secondStore e (fun _ => []) = (fun _ => []) := by
    funext j
    cases j with
    | inl j =>
      by_cases hj : j = M.k₁
      · subst j; simp [secondStore]
      · simp [secondStore, hj]
    | inr j => rfl
  change update (secondStore e (fun _ => [])) (secondKey e k) (w.map (secondSymbol e k)) =
    secondStore e (singleStack (Γ := N.Γ) k w) at h
  rw [empty] at h
  exact h.symm

/-- The first phase begins in the composite machine's actual initial configuration. -/
private theorem first_init {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀)
    (w : List (M.Γ M.k₀)) :
    firstCfg e (initList M w) = initList (joinMachine e) w := by
  have hs := first_single M N M.k₀ w
  rw [← init_stacks (joinMachine e) w, ← init_stacks M w] at hs
  exact congrArg (TM2.Cfg.mk _ _) hs

/-- The first phase's clean halt and the second phase's start are the same configuration. -/
private theorem phase_boundary {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀)
    (w : List (M.Γ M.k₁)) :
    firstCfg e (haltList M w) = secondCfg e (initList N (w.map e)) := by
  have hs : firstStore (N := N) (haltList M w).stk =
      secondStore e (initList N (w.map e)).stk := by
    rw [halt_stacks, init_stacks, first_single, second_single]
    let P (loc : Σ j : Key M N, N.Γ N.k₀ ≃ Alphabet M N j) : Prop :=
      singleStack (Γ := Alphabet M N) (.inl M.k₁) w =
        singleStack (Γ := Alphabet M N) loc.1 ((w.map e).map loc.2)
    change P (secondLocation e N.k₀)
    rw [secondLocation_input]
    simp [P, List.map_map, Function.comp_def]
  exact congrArg (TM2.Cfg.mk _ _) hs

/-- The second phase's clean halt is the composite machine's actual final configuration. -/
private theorem second_halt {M N : FinTM2} (e : M.Γ M.k₁ ≃ N.Γ N.k₀)
    (w : List (N.Γ N.k₁)) :
    secondCfg e (haltList N w) =
      haltList (joinMachine e) (w.map (secondSymbol e N.k₁)) := by
  have hs := second_single e N.k₁ w
  rw [← halt_stacks (joinMachine e), ← halt_stacks N w] at hs
  exact congrArg (TM2.Cfg.mk _ _) hs

/-! ## Output length and polynomial time -/

/-- A statement can add at most this many symbols to any one stack. -/
private def pushCount {M : FinTM2} : M.Stmt → ℕ
  | .push _ _ q => pushCount q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => pushCount q
  | .branch _ p q => max (pushCount p) (pushCount q)
  | .goto _ | .halt => 0

/-- The uniform per-transition growth bound, taken over the finite program. -/
def maxPushes (M : FinTM2) : ℕ :=
  letI := M.ΛFin
  Finset.univ.sup fun l => pushCount (M.m l)

private theorem statement_growth {M : FinTM2} (q : M.Stmt) (v : M.σ)
    (s : WordStore M) (k : M.K) :
    ((TM2.stepAux q v s).stk k).length ≤ (s k).length + pushCount q := by
  change TM2.Stmt M.Γ M.Λ M.σ at q
  induction q generalizing v s with
  | push j f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h := ih v (update s j (f v :: s j))
    by_cases hj : k = j
    · subst k; simp only [update_self, List.length_cons] at h; omega
    · rw [update_of_ne hj] at h; omega
  | peek j f q ih => exact ih _ _
  | pop j f q ih =>
    simp only [TM2.stepAux, pushCount]
    have h := ih (f v (s j).head?) (update s j (s j).tail)
    by_cases hj : k = j
    · subst k; simp only [update_self, List.length_tail] at h; omega
    · rwa [update_of_ne hj] at h
  | load f q ih => exact ih _ _
  | branch f p q ihp ihq =>
    simp only [TM2.stepAux, pushCount]
    cases hf : f v
    · exact (ihq v s).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ihp v s).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto | halt => simp [pushCount]

private theorem transition_growth {M : FinTM2} {a b : M.Cfg} (k : M.K)
    (h : M.step a = some b) : (b.stk k).length ≤ (a.stk k).length + maxPushes M := by
  rcases a with ⟨_ | l, v, s⟩
  · cases h
  · obtain rfl : TM2.stepAux (M.m l) v s = b := Option.some.inj h
    let := M.ΛFin
    exact (statement_growth (M.m l) v s k).trans
      (Nat.add_le_add_left (Finset.le_sup (f := fun l => pushCount (M.m l))
        (Finset.mem_univ l)) _)

private theorem run_growth {M : FinTM2} {a b : M.Cfg} (k : M.K) (n : ℕ)
    (h : (flip Option.bind M.step)^[n] (some a) = some b) :
    (b.stk k).length ≤ (a.stk k).length + maxPushes M * n := by
  induction n generalizing b with
  | zero => have hab : a = b := Option.some.inj h; subst b; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    cases hc : (flip Option.bind M.step)^[n] (some a) with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      have hstep := transition_growth k (show M.step c = some b from h)
      have hrun := ih hc
      rw [Nat.mul_succ]
      omega

/-- A machine's encoded output is at most input length plus its push bound times its time. -/
theorem encoded_output_length_le {α β A B : Type} {ea : α → List A} {eb : β → List B}
    {f : α → β} (F : TM2ComputableInPolyTime ea eb f) (x : α) :
    (eb (f x)).length ≤ (ea x).length + maxPushes F.tm * F.time.eval (ea x).length := by
  let run : EvalsToInTime F.tm.step (initList F.tm ((ea x).map F.inputAlphabet.symm))
      (some (haltList F.tm ((eb (f x)).map F.outputAlphabet.symm)))
      (F.time.eval (ea x).length) := F.outputsFun x
  have hg := run_growth F.tm.k₁ run.steps run.evals_in_steps
  rw [halt_stacks, init_stacks] at hg
  simp only [singleStack, update_self, List.length_map] at hg
  let s := singleStack (Γ := F.tm.Γ) F.tm.k₀ ((ea x).map F.inputAlphabet.symm)
  have hi : (s F.tm.k₁).length ≤ (ea x).length := by
    by_cases h : F.tm.k₁ = F.tm.k₀
    · rw [congrArg (fun k => (s k).length) h]
      simp [s, singleStack]
    · simp [s, singleStack, update_of_ne h]
  exact hg.trans (Nat.add_le_add hi (Nat.mul_le_mul_left _ run.steps_le_m))

private theorem nat_eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b hab
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp hab) (hq hab)
  | monomial n c =>
    intro a b hab
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab n)

/-- The intermediate length polynomial for a computation with this machine and time. -/
def outputBound (M : FinTM2) (p : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C (maxPushes M) * p

/-- The sequential time bound uses the second polynomial at the intermediate length bound. -/
def compositionBound (M : FinTM2) (p q : Polynomial ℕ) : Polynomial ℕ :=
  p + q.comp (outputBound M p)

/-- Compose two certified machines that agree on the intermediate word encoding. -/
def compose {α β γ A B C : Type} {ea : α → List A} {eb : β → List B} {ec : γ → List C}
    {f : α → β} {g : β → γ}
    (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) where
  tm := joinMachine (F.outputAlphabet.trans G.inputAlphabet.symm)
  inputAlphabet := F.inputAlphabet
  outputAlphabet := (secondSymbol (F.outputAlphabet.trans G.inputAlphabet.symm) G.tm.k₁).symm.trans
    G.outputAlphabet
  time := compositionBound F.tm F.time G.time
  outputsFun x := by
    let e := F.outputAlphabet.trans G.inputAlphabet.symm
    let u := F.outputsFun x
    let v := G.outputsFun (f x)
    let a := (ea x).map F.inputAlphabet.symm
    let b := (eb (f x)).map F.outputAlphabet.symm
    let c := (ec (g (f x))).map G.outputAlphabet.symm
    have hm : b.map e = (eb (f x)).map G.inputAlphabet.symm := by
      simp [b, e, List.map_map, Function.comp_def]
    have hu := iterate_simulation (firstCfg e) (first_step e) u.steps u.evals_in_steps
    have hv := iterate_simulation (secondCfg e) (second_step e) v.steps v.evals_in_steps
    change (flip Option.bind (joinMachine e).step)^[u.steps] (some (firstCfg e (initList F.tm a))) =
      some (firstCfg e (haltList F.tm b)) at hu
    rw [first_init, phase_boundary, hm] at hu
    change (flip Option.bind (joinMachine e).step)^[v.steps]
      (some (secondCfg e (initList G.tm ((eb (f x)).map G.inputAlphabet.symm)))) =
      some (secondCfg e (haltList G.tm c)) at hv
    rw [second_halt] at hv
    refine ⟨⟨v.steps + u.steps, ?_⟩, ?_⟩
    · change (flip Option.bind (joinMachine e).step)^[v.steps + u.steps]
        (some (initList (joinMachine e) a)) = some (haltList (joinMachine e)
          ((ec (g (f x))).map fun z => secondSymbol e G.tm.k₁ (G.outputAlphabet.symm z)))
      rw [Function.iterate_add_apply, hu]
      simpa only [c, List.map_map, Function.comp_def] using hv
    · have hq := nat_eval_monotone G.time (encoded_output_length_le F x)
      simp only [compositionBound, outputBound, Polynomial.eval_add, Polynomial.eval_comp,
        Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      exact Nat.add_comm v.steps u.steps ▸
        Nat.add_le_add u.steps_le_m (v.steps_le_m.trans hq)

/-- The two certified runs account for every transition of the composite run. -/
theorem compose_steps {α β γ A B C : Type} {ea : α → List A} {eb : β → List B}
    {ec : γ → List C} {f : α → β} {g : β → γ}
    (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime eb ec g) (x : α) :
    ((compose F G).outputsFun x).steps =
      (G.outputsFun (f x)).steps + (F.outputsFun x).steps := rfl

/-! ## Languages in the canonical Left to Solve model -/

/-- A bitstring transformation preserving the answer and certified in polynomial TM2 time. -/
def PolyTimeManyOne (L K : List Bool → Bool) : Prop :=
  ∃ f : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime id id f) ∧
    ∀ x, L x = K (f x)

/-- The identity bitstring transformation is a polynomial-time reduction. -/
theorem PolyTimeManyOne.refl (L : List Bool → Bool) : PolyTimeManyOne L L :=
  ⟨id, ⟨idComputableInPolyTime id⟩, fun _ => rfl⟩

/-- Polynomial-time many-one reductions compose. -/
theorem PolyTimeManyOne.trans {L K H : List Bool → Bool}
    (h₁ : PolyTimeManyOne L K) (h₂ : PolyTimeManyOne K H) : PolyTimeManyOne L H := by
  obtain ⟨f, ⟨F⟩, hf⟩ := h₁
  obtain ⟨g, ⟨G⟩, hg⟩ := h₂
  exact ⟨g ∘ f, ⟨compose F G⟩, fun x => (hf x).trans (hg (f x))⟩

/-- The canonical P class is closed under polynomial-time many-one preimages. -/
theorem PolyTimeManyOne.mem_PClass {L K : List Bool → Bool}
    (h : PolyTimeManyOne L K) (hK : K ∈ PClass) : L ∈ PClass := by
  obtain ⟨f, ⟨F⟩, hf⟩ := h
  obtain ⟨G⟩ : IsPolyTimeDecision K := hK
  have hL : K ∘ f = L := funext fun x => (hf x).symm
  exact ⟨hL ▸ compose F G⟩

#print axioms encoded_output_length_le
#print axioms compose
#print axioms compose_steps
#print axioms PolyTimeManyOne.refl
#print axioms PolyTimeManyOne.trans
#print axioms PolyTimeManyOne.mem_PClass

end

end OMA.S_opg_p_vs_np
