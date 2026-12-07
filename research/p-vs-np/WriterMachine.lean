import TableauRows

/-!
# Finite-control blocks for the unary tableau writer

AI agents by Baris Ari

Compile sequential blocks, stack reads and back edges to actual TM2 labels. A block proof
counts TM2 label applications, including loop tests and the final halt.
-/

namespace OMA.S_opg_p_vs_np.TM2Tableau.RowWriter

open Computability Function StateTransition Turing

abbrev Stacks (K : Type) := K → List Bool

/-- Structured notation for push instructions and jumps within a finite TM2 program. -/
inductive Code (K : Type) where
  | put (bits : List (K × Bool))
  | seq (a b : Code K)
  | read (k : K) (onEnd onFalse onTrue : Code K)
  | loop (k : K) (stopOnFalse : Bool) (onFalse onTrue : Code K)

namespace Code

variable {K : Type} [DecidableEq K]

/-- The stack state after executing a sequence of pushes in one TM2 statement. -/
def pushes : List (K × Bool) → Stacks K → Stacks K
  | [], s => s
  | (k, b) :: xs, s => pushes xs (update s k (b :: s k))

/-- Costed block executions. A loop always tests and pops its stack before its body. -/
inductive Runs : Code K → Stacks K → Stacks K → ℕ → Prop
  | put : Runs (.put bs) s (pushes bs s) 1
  | seq : Runs a s t m → Runs b t u n → Runs (.seq a b) s u (m + n)
  | readEnd : s k = [] → Runs e s t n → Runs (.read k e f a) s t (n + 1)
  | readFalse : s k = false :: xs → Runs f (update s k xs) t n →
      Runs (.read k e f a) s t (n + 1)
  | readTrue : s k = true :: xs → Runs a (update s k xs) t n →
      Runs (.read k e f a) s t (n + 1)
  | loopEnd : s k = [] → Runs (.loop k p f a) s s 1
  | loopStop : s k = false :: xs → Runs (.loop k true f a) s (update s k xs) 1
  | loopFalse : s k = false :: xs → Runs f (update s k xs) t m →
      Runs (.loop k false f a) t u n → Runs (.loop k false f a) s u (m + n + 1)
  | loopTrue : s k = true :: xs → Runs a (update s k xs) t m →
      Runs (.loop k p f a) t u n → Runs (.loop k p f a) s u (m + n + 1)
  | weaken : Runs c s t m → m ≤ n → Runs c s t n

/-- The labels contributed by each piece of structured code. -/
@[reducible] def Loc : Code K → Type
  | .put _ => Unit
  | .seq a b => Loc a ⊕ Loc b
  | .read _ e f t => Unit ⊕ Loc e ⊕ Loc f ⊕ Loc t
  | .loop _ _ f t => Unit ⊕ Loc f ⊕ Loc t

noncomputable instance (c : Code K) : Fintype c.Loc := by
  induction c with
  | put => exact inferInstanceAs (Fintype Unit)
  | seq a b _ _ => exact inferInstanceAs (Fintype (a.Loc ⊕ b.Loc))
  | read _ e f t _ _ _ => exact inferInstanceAs (Fintype (Unit ⊕ e.Loc ⊕ f.Loc ⊕ t.Loc))
  | loop _ _ f t _ _ => exact inferInstanceAs (Fintype (Unit ⊕ f.Loc ⊕ t.Loc))

/-- Entry point of a block. -/
def entry : (c : Code K) → c.Loc
  | .put _ => ()
  | .seq a _ => .inl a.entry
  | .read .. | .loop .. => .inl ()

variable {Λ : Type}

abbrev Stmt (K Λ : Type) := TM2.Stmt (fun _ : K => Bool) Λ (Option Bool)

private def jump (l : Λ) : Stmt K Λ := .load (fun _ => none) (.goto (fun _ => l))

private def pushStmt (exit : Λ) : List (K × Bool) → Stmt K Λ
  | [] => jump exit
  | (k, b) :: bs => .push k (fun _ => b) (pushStmt exit bs)

private def popStmt (k : K) (e f t : Λ) : Stmt K Λ :=
  .pop k (fun _ b => b)
    (.branch Option.isSome (.branch (fun b => b.getD false) (jump t) (jump f)) (jump e))

/-- Resolve each local label to a TM2 statement with one explicit continuation. -/
def compile : (c : Code K) → (c.Loc → Λ) → Λ → c.Loc → Stmt K Λ
  | .put bs, _, exit, _ => pushStmt exit bs
  | .seq _ b, atLoc, _, .inl l =>
    compile _ (atLoc ∘ Sum.inl) (atLoc (.inr b.entry)) l
  | .seq _ _, atLoc, exit, .inr l => compile _ (atLoc ∘ Sum.inr) exit l
  | .read k e f t, atLoc, _, .inl _ =>
    popStmt k (atLoc (.inr (.inl e.entry))) (atLoc (.inr (.inr (.inl f.entry))))
      (atLoc (.inr (.inr (.inr t.entry))))
  | .read .., atLoc, exit, .inr (.inl l) => compile _ (atLoc ∘ Sum.inr ∘ Sum.inl) exit l
  | .read .., atLoc, exit, .inr (.inr (.inl l)) =>
    compile _ (atLoc ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) exit l
  | .read .., atLoc, exit, .inr (.inr (.inr l)) =>
    compile _ (atLoc ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) exit l
  | .loop k p f t, atLoc, exit, .inl _ =>
    popStmt k exit (if p then exit else atLoc (.inr (.inl f.entry)))
      (atLoc (.inr (.inr t.entry)))
  | .loop .., atLoc, _, .inr (.inl l) =>
    compile _ (atLoc ∘ Sum.inr ∘ Sum.inl) (atLoc (.inl ())) l
  | .loop .., atLoc, _, .inr (.inr l) =>
    compile _ (atLoc ∘ Sum.inr ∘ Sum.inr) (atLoc (.inl ())) l

private abbrev Cfg (K Λ : Type) := TM2.Cfg (fun _ : K => Bool) Λ (Option Bool)

private def cfg (q : Λ) (s : Stacks K) : Cfg K Λ := ⟨some q, none, s⟩

variable (m : Λ → Stmt K Λ)

private abbrev Time (a b : Cfg K Λ) (n : ℕ) :=
  EvalsToInTime (TM2.step m) a (some b) n

private theorem prepend {a b c : Cfg K Λ} {n : ℕ} (h : TM2.step m a = some b)
    (r : Nonempty (Time m b c n)) : Nonempty (Time m a c (n + 1)) := by
  obtain ⟨r⟩ := r
  exact ⟨⟨⟨r.steps + 1, by rw [iterate_succ_apply]; exact (congrArg _ h).trans r.evals_in_steps⟩,
    Nat.succ_le_succ r.steps_le_m⟩⟩

private theorem followedBy {a b c : Cfg K Λ} {p q : ℕ}
    (r : Nonempty (Time m a b p)) (s : Nonempty (Time m b c q)) :
    Nonempty (Time m a c (p + q)) := by
  obtain ⟨r⟩ := r
  obtain ⟨s⟩ := s
  exact ⟨(Nat.add_comm q p) ▸ EvalsToInTime.trans _ _ _ _ _ _ r s⟩

private theorem one {a b : Cfg K Λ} (h : TM2.step m a = some b) :
    Nonempty (Time m a b 1) :=
  prepend m h ⟨EvalsToInTime.refl _ _⟩

private theorem exec_push (bs : List (K × Bool)) (s : Stacks K) (q : Λ) :
    TM2.stepAux (pushStmt q bs) none s = cfg q (pushes bs s) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => obtain ⟨k, b⟩ := b; exact ih _

private theorem exec_empty {s : Stacks K} {k : K} (h : s k = []) (e f t : Λ) :
    TM2.stepAux (popStmt k e f t) none s = cfg e s := by
  simp [popStmt, TM2.stepAux, jump, cfg, h]

private theorem exec_bit {s : Stacks K} {k : K} {xs : List Bool} {b : Bool}
    (h : s k = b :: xs) (e f t : Λ) :
    TM2.stepAux (popStmt k e f t) none s = cfg (if b then t else f) (update s k xs) := by
  cases b <;> simp [popStmt, TM2.stepAux, jump, cfg, h]

/-- The cost derivation gives an actual run of the compiled TM2. -/
theorem Runs.realises {c : Code K} {s t : Stacks K} {n : ℕ} (h : Runs c s t n)
    (atLoc : c.Loc → Λ) (exit : Λ) (agree : ∀ l, m (atLoc l) = c.compile atLoc exit l) :
    Nonempty (Time m (cfg (atLoc c.entry) s) (cfg exit t) n) := by
  induction h generalizing exit with
  | put =>
    apply one m
    change some (TM2.stepAux (m (atLoc ())) none _) = _
    rw [agree, compile, exec_push]
  | seq _ _ ih₁ ih₂ =>
    exact followedBy m (ih₁ (atLoc ∘ Sum.inl) _ (fun l => agree (.inl l)))
      (ih₂ (atLoc ∘ Sum.inr) exit (fun l => agree (.inr l)))
  | readEnd he _ ih =>
    refine prepend m ?_ (ih (atLoc ∘ Sum.inr ∘ Sum.inl) exit (fun l => agree (.inr (.inl l))))
    change some (TM2.stepAux (m (atLoc (.inl ()))) none _) = _
    rw [agree, compile, exec_empty he]
    rfl
  | readFalse he _ ih =>
    refine prepend m ?_
      (ih (atLoc ∘ Sum.inr ∘ Sum.inr ∘ Sum.inl) exit (fun l => agree (.inr (.inr (.inl l)))))
    change some (TM2.stepAux (m (atLoc (.inl ()))) none _) = _
    rw [agree, compile, exec_bit he]
    rfl
  | readTrue he _ ih =>
    refine prepend m ?_
      (ih (atLoc ∘ Sum.inr ∘ Sum.inr ∘ Sum.inr) exit (fun l => agree (.inr (.inr (.inr l)))))
    change some (TM2.stepAux (m (atLoc (.inl ()))) none _) = _
    rw [agree, compile, exec_bit he]
    rfl
  | loopEnd he =>
    apply one m
    change some (TM2.stepAux (m (atLoc (.inl ()))) none _) = _
    rw [agree, compile, exec_empty he]
  | loopStop he =>
    apply one m
    change some (TM2.stepAux (m (atLoc (.inl ()))) none _) = _
    rw [agree, compile, exec_bit he]
    rfl
  | loopFalse he _ _ ih₁ ih₂ =>
    refine prepend m ?_ (followedBy m
      (ih₁ (atLoc ∘ Sum.inr ∘ Sum.inl) _ (fun l => agree (.inr (.inl l)))) (ih₂ atLoc exit agree))
    change some (TM2.stepAux (m (atLoc (.inl ()))) none _) = _
    rw [agree, compile, exec_bit he]
    rfl
  | loopTrue he _ _ ih₁ ih₂ =>
    refine prepend m ?_ (followedBy m
      (ih₁ (atLoc ∘ Sum.inr ∘ Sum.inr) _ (fun l => agree (.inr (.inr l)))) (ih₂ atLoc exit agree))
    change some (TM2.stepAux (m (atLoc (.inl ()))) none _) = _
    rw [agree, compile, exec_bit he]
    rfl
  | weaken _ hle ih =>
    obtain ⟨r⟩ := ih atLoc exit agree
    exact ⟨⟨r.toEvalsTo, r.steps_le_m.trans hle⟩⟩

variable [Fintype K]

/-- Run a finite block with one extra halt label and one shared input/output stack. -/
noncomputable def machine (c : Code K) (raw : K) : FinTM2 where
  K := K
  k₀ := raw
  k₁ := raw
  Γ _ := Bool
  Λ := c.Loc ⊕ Unit
  main := .inl c.entry
  σ := Option Bool
  initialState := none
  m := Sum.elim (c.compile Sum.inl (.inr ())) (fun _ => .halt)

/-- Standard TM2 input or output stack contents with all other stacks empty. -/
def io (raw : K) (x : List Bool) : Stacks K := update (fun _ => []) raw x

/-- A closed costed block yields a run from the canonical initial to final configuration. -/
theorem Runs.outputs {c : Code K} {raw : K} {x y : List Bool} {n : ℕ}
    (h : Runs c (io raw x) (io raw y) n) :
    Nonempty (TM2OutputsInTime (machine c raw) x (some y) (n + 1)) := by
  change Nonempty (Time (machine c raw).m (initList (machine c raw) x)
    (haltList (machine c raw) y) (n + 1))
  have hi : initList (machine c raw) x = cfg (.inl c.entry) (io raw x) := by
    unfold initList machine cfg io
    congr 1
    funext k
    by_cases h : k = raw <;> simp [h]
  have hh : haltList (machine c raw) y = ⟨none, none, io raw y⟩ := by
    unfold haltList machine io
    congr 1
    funext k
    by_cases h : k = raw <;> simp [h]
  rw [hi]
  have hr := h.realises (machine c raw).m Sum.inl (.inr ()) (fun _ => rfl)
  have hs : (machine c raw).step (cfg (.inr ()) (io raw y)) =
      some (haltList (machine c raw) y) := by rw [hh]; rfl
  exact followedBy _ hr (one _ hs)

end Code
end OMA.S_opg_p_vs_np.TM2Tableau.RowWriter
