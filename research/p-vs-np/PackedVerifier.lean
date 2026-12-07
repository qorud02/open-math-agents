import LengthGate
import PairVerifier

/-!
# Running two verifiers on independently packed witnesses

AI agents by Baris Ari

The parser reads the instance and splits its witness with the canonical pair
delimiter. It loads a complete canonical input onto each verifier's input stack.
The verifiers run in disjoint stack banks. Their clean halts permit a final
transition that reads both output bits and leaves only the combined answer.
-/

namespace OMA.S_opg_p_vs_np.PackedVerifier

open Computability Function StateTransition Turing
open LengthGate.Code (prepend widen)

noncomputable section

/-- Unpack the canonical witness pair, rejecting a missing delimiter or data bit. -/
def unpack : List Bool → Option (List Bool × List Bool)
  | false :: zs => some ([], zs)
  | true :: b :: zs => (unpack zs).map fun (u, v) => (b :: u, v)
  | _ => none

/-- Every pair packed in the canonical encoding is recovered exactly. -/
@[simp] theorem unpack_pack (u v : List Bool) :
    unpack (encodeBitPair (u, v)) = some (u, v) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    change (unpack (encodeBitPair (u, v))).map _ = _
    rw [ih]
    rfl

private inductive Scratch
  | raw | instanceRev | witnessRev
  deriving DecidableEq

private instance : Fintype Scratch where
  elems := {.raw, .instanceRev, .witnessRev}
  complete k := by cases k <;> simp

private inductive Phase
  | instanceBits | witnessBits | firstInput | secondRev | secondInput | prefix
  | rejectInstance | rejectWitness | next | finish
  deriving DecidableEq

private instance : Fintype Phase where
  elems := {.instanceBits, .witnessBits, .firstInput, .secondRev, .secondInput, .prefix,
    .rejectInstance, .rejectWitness, .next, .finish}
  complete p := by cases p <;> simp

variable (M : Bool → FinTM2)

private abbrev Key := Scratch ⊕ (Σ i : Bool, (M i).K)
private abbrev Label := Phase ⊕ (Σ i : Bool, (M i).Λ)
private abbrev Local := Option Bool × (∀ i, (M i).σ)

private abbrev Alphabet : Key M → Type
  | .inl _ => Bool
  | .inr ⟨i, k⟩ => (M i).Γ k

private abbrev Stmt := TM2.Stmt (Alphabet M) (Label M) (Local M)
private abbrev Bank (i : Bool) := ∀ k, List ((M i).Γ k)
private abbrev Banks := ∀ i, Bank M i
private abbrev Store := ∀ k, List (Alphabet M k)

private abbrev temp (k : Scratch) : Key M := .inl k
private abbrev bankKey (i : Bool) (k : (M i).K) : Key M := .inr ⟨i, k⟩

private abbrev initial : Local M := (none, fun i => (M i).initialState)
private abbrev state (i : Bool) (v : (M i).σ) : Local M :=
  (none, update (initial M).2 i v)

private def store (raw xrev wrev : List Bool) (s : Banks M) : Store M
  | .inl .raw => raw
  | .inl .instanceRev => xrev
  | .inl .witnessRev => wrev
  | .inr ⟨i, k⟩ => s i k

private abbrev empty : Banks M := fun _ _ => []

@[simp] private theorem update_raw (a b c z : List Bool) (s : Banks M) :
    update (store M a b c s) (temp M .raw) z = store M z b c s := by
  funext k
  rcases k with (_ | _ | _) | ⟨i, k⟩ <;> simp [store, update]

@[simp] private theorem update_instanceRev (a b c z : List Bool) (s : Banks M) :
    update (store M a b c s) (temp M .instanceRev) z = store M a z c s := by
  funext k
  rcases k with (_ | _ | _) | ⟨i, k⟩ <;> simp [store, update]

@[simp] private theorem update_witnessRev (a b c z : List Bool) (s : Banks M) :
    update (store M a b c s) (temp M .witnessRev) z = store M a b z s := by
  funext k
  rcases k with (_ | _ | _) | ⟨i, k⟩ <;> simp [store, update]

/-- Reading or writing in an embedded bank commutes with taking its store. -/
@[simp] private theorem update_bank (a b c : List Bool) (s : Banks M) (i : Bool)
    (k : (M i).K) (z : List ((M i).Γ k)) :
    update (store M a b c s) (bankKey M i k) z =
      store M a b c (update s i (update (s i) k z)) := by
  funext j
  rcases j with (_ | _ | _) | ⟨j, l⟩
  · rfl
  · rfl
  · rfl
  · by_cases h : j = i
    · subst j
      by_cases h : l = k
      · subst l; simp [store]
      · simp [store, update_of_ne h, update_of_ne (show bankKey M i l ≠ bankKey M i k by
          simpa using h)]
    · simp [store, update_of_ne h, update_of_ne (show bankKey M j l ≠ bankKey M i k by
        intro he
        exact h (congrArg (fun a : Key M => a.elim (fun _ => false) Sigma.fst) he))]

private abbrev inputKey (i : Bool) : Key M := bankKey M i (M i).k₀
private abbrev outputKey (i : Bool) : Key M := bankKey M i (M i).k₁
private abbrev Input := ∀ i, Bool → (M i).Γ (M i).k₀
private abbrev Output := ∀ i, (M i).Γ (M i).k₁ → Bool

private def only (i : Bool) (k : (M i).K) (xs : List ((M i).Γ k)) : Bank M i :=
  update (fun _ => []) k xs

private def inputs (a : List ((M false).Γ (M false).k₀))
    (b : List ((M true).Γ (M true).k₀)) : Banks M
  | false => only M false (M false).k₀ a
  | true => only M true (M true).k₀ b

private def leftFinished (a : List ((M false).Γ (M false).k₁))
    (b : Bank M true) : Banks M
  | false => only M false (M false).k₁ a
  | true => b

private theorem init_store (i : Bool) (xs : List ((M i).Γ (M i).k₀)) :
    (initList (M i) xs).stk = only M i (M i).k₀ xs := by
  funext k
  by_cases h : k = (M i).k₀
  · subst k; simp [initList, only]
  · simp [initList, only, h]

private theorem halt_store (i : Bool) (xs : List ((M i).Γ (M i).k₁)) :
    (haltList (M i) xs).stk = only M i (M i).k₁ xs := by
  funext k
  by_cases h : k = (M i).k₁
  · subst k; simp [haltList, only]
  · simp [haltList, only, h]

private abbrev start (i : Bool) : Label M := .inr ⟨i, (M i).main⟩
private abbrev after : Bool → Label M
  | false => .inl .next
  | true => .inl .finish

/-- Run the original instructions in one bank and redirect its halt to the wrapper. -/
private def liftStmt (i : Bool) : (M i).Stmt → Stmt M
  | .push k f q => .push (bankKey M i k) (fun s => f (s.2 i)) (liftStmt i q)
  | .peek k f q => .peek (bankKey M i k) (fun s b => state M i (f (s.2 i) b)) (liftStmt i q)
  | .pop k f q => .pop (bankKey M i k) (fun s b => state M i (f (s.2 i) b)) (liftStmt i q)
  | .load f q => .load (fun s => state M i (f (s.2 i))) (liftStmt i q)
  | .branch f p q => .branch (fun s => f (s.2 i)) (liftStmt i p) (liftStmt i q)
  | .goto f => .goto (fun s => .inr ⟨i, f (s.2 i)⟩)
  | .halt => .goto (fun _ => after M i)

private abbrev jump (l : Label M) : Stmt M := .goto (fun _ => l)
private abbrev go (p : Phase) : Stmt M := jump M (.inl p)

private abbrev clear (q : Stmt M) : Stmt M := .load (fun _ => initial M) q

private abbrev popBit (k : Scratch) (q : Stmt M) : Stmt M :=
  .pop (temp M k) (fun _ b => (b, (initial M).2)) q

private abbrev bit {M : Bool → FinTM2} (s : Local M) : Bool := s.1.getD false
private abbrev present {M : Bool → FinTM2} (s : Local M) : Bool := s.1.isSome

private abbrev pushInput (enc : Input M) (i : Bool) (b : Local M → Bool) (q : Stmt M) :
    Stmt M := .push (inputKey M i) (fun s => enc i (b s)) q

/-- The parser maintains two reversal stacks and prepares both complete inputs. -/
private def wrapper (enc : Input M) (dec : Output M) (combine : Bool → Bool → Bool) :
    Phase → Stmt M
  | .instanceBits => popBit M .raw (.branch bit
      (popBit M .raw (.push (temp M .instanceRev) bit (clear M (go M .instanceBits))))
      (clear M (go M .witnessBits)))
  | .witnessBits => popBit M .raw (.branch present
      (.branch bit (popBit M .raw (.branch present
        (.push (temp M .witnessRev) bit (clear M (go M .witnessBits)))
        (clear M (go M .rejectInstance)))) (clear M (go M .firstInput)))
      (clear M (go M .rejectInstance)))
  | .firstInput => popBit M .witnessRev (.branch present
      (pushInput M enc false bit (clear M (go M .firstInput))) (go M .secondRev))
  | .secondRev => popBit M .raw (.branch present
      (.push (temp M .witnessRev) bit (clear M (go M .secondRev))) (go M .secondInput))
  | .secondInput => popBit M .witnessRev (.branch present
      (pushInput M enc true bit (clear M (go M .secondInput)))
      (pushInput M enc false (fun _ => false)
        (pushInput M enc true (fun _ => false) (go M .prefix))))
  | .prefix => popBit M .instanceRev (.branch present
      (pushInput M enc false bit (pushInput M enc false (fun _ => true)
        (pushInput M enc true bit (pushInput M enc true (fun _ => true)
          (clear M (go M .prefix))))))
      (jump M (start M false)))
  | .rejectInstance => popBit M .instanceRev (.branch present
      (clear M (go M .rejectInstance)) (go M .rejectWitness))
  | .rejectWitness => popBit M .witnessRev (.branch present
      (clear M (go M .rejectWitness)) (.push (temp M .raw) (fun _ => false) .halt))
  | .next => jump M (start M true)
  | .finish =>
    .pop (outputKey M false) (fun _ b => (b.map (dec false), (initial M).2))
      (.pop (outputKey M true) (fun s b =>
        (some (combine (bit s) ((b.map (dec true)).getD false)), (initial M).2))
        (.push (temp M .raw) bit (clear M .halt)))

private abbrev machine (enc : Input M) (dec : Output M) (combine : Bool → Bool → Bool) :
    FinTM2 where
  K := Key M
  kDecidableEq := by
    letI (i : Bool) := (M i).kDecidableEq
    exact inferInstanceAs (DecidableEq (Key M))
  kFin := by
    letI (i : Bool) := (M i).kFin
    exact inferInstanceAs (Fintype (Key M))
  k₀ := temp M .raw
  k₁ := temp M .raw
  Γ := Alphabet M
  Λ := Label M
  main := .inl .instanceBits
  ΛFin := by
    letI (i : Bool) := (M i).ΛFin
    exact inferInstanceAs (Fintype (Label M))
  σ := Local M
  initialState := initial M
  σFin := by
    letI (i : Bool) := (M i).σFin
    exact inferInstanceAs (Fintype (Local M))
  m := Sum.elim (wrapper M enc dec combine) (fun ⟨i, l⟩ => liftStmt M i ((M i).m l))

variable {M} {enc : Input M} {dec : Output M} {combine : Bool → Bool → Bool}

private abbrev pass (p : Phase) (a b c : List Bool) (s : Banks M) :
    (machine M enc dec combine).Cfg := ⟨some (.inl p), initial M, store M a b c s⟩

private abbrev run (a b : (machine M enc dec combine).Cfg) (n : ℕ) :=
  EvalsToInTime (machine M enc dec combine).step a (some b) n

private def liftCfg (i : Bool) (frame : Banks M) (c : (M i).Cfg) :
    (machine M enc dec combine).Cfg :=
  ⟨some (c.l.elim (after M i) (fun l => .inr ⟨i, l⟩)), state M i c.var,
    store M [] [] [] (update frame i c.stk)⟩

/-- An embedded transition touches only its own bank. -/
private theorem lift_correct (i : Bool) (frame : Banks M)
    (q : (M i).Stmt) (v : (M i).σ) (s : Bank M i) :
    TM2.stepAux (liftStmt M i q) (state M i v) (store M [] [] [] (update frame i s)) =
      liftCfg (enc := enc) (dec := dec) (combine := combine) i frame (TM2.stepAux q v s) := by
  change TM2.Stmt (M i).Γ (M i).Λ (M i).σ at q
  have read (k : (M i).K) (s : Bank M i) :
      store M [] [] [] (update frame i s) (bankKey M i k) = s k := by simp [store]
  induction q generalizing v s with
  | push k f q ih =>
    simpa only [liftStmt, TM2.stepAux, read, update_self, update_bank, update_idem] using ih _ _
  | peek k f q ih =>
    simpa only [liftStmt, TM2.stepAux, read, update_self] using ih _ _
  | pop k f q ih =>
    simpa only [liftStmt, TM2.stepAux, read, update_self, update_bank, update_idem] using ih _ _
  | load f q ih => simpa only [liftStmt, TM2.stepAux, update_self] using ih _ _
  | branch f p q ihp ihq =>
    cases h : f v <;> simp [liftStmt, h, ihp, ihq] <;> rfl
  | goto f => simp [liftStmt, liftCfg]
  | halt => rfl

/-- Lift a successful source step, including the transition to its clean halt. -/
private theorem lift_step (i : Bool) (frame : Banks M) {a b : (M i).Cfg}
    (h : (M i).step a = some b) :
    (machine M enc dec combine).step (liftCfg i frame a) = some (liftCfg i frame b) := by
  rcases a with ⟨_ | l, v, s⟩
  · cases h
  · obtain rfl : TM2.stepAux ((M i).m l) v s = b := Option.some.inj h
    exact congrArg some (lift_correct i frame ((M i).m l) v s)

/-- Every bounded run is simulated with the same step count and the other bank intact. -/
private def liftRun (i : Bool) (frame : Banks M) {a b : (M i).Cfg} {n : ℕ}
    (r : EvalsToInTime (M i).step a (some b) n) :
    run (enc := enc) (dec := dec) (combine := combine) (liftCfg i frame a)
      (liftCfg i frame b) n := by
  refine ⟨⟨r.steps, ?_⟩, r.steps_le_m⟩
  have simulate (t : ℕ) {b : (M i).Cfg}
      (h : (flip bind (M i).step)^[t] (some a) = some b) :
      (flip bind (machine M enc dec combine).step)^[t] (some (liftCfg i frame a)) =
        some (liftCfg i frame b) := by
    induction t generalizing b with
    | zero => simpa using congrArg (Option.map (liftCfg i frame)) h
    | succ t ih =>
      rw [iterate_succ_apply'] at h ⊢
      cases hc : (flip bind (M i).step)^[t] (some a) with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [ih hc]
        exact lift_step i frame (by rw [hc] at h; exact h)
  exact simulate r.steps r.evals_in_steps

/-- The raw stack is the only populated stack on entry. -/
private theorem boot (a : List Bool) :
    initList (machine M enc dec combine) a = pass .instanceBits a [] [] (empty M) := by
  unfold initList
  congr 1
  funext k
  rcases k with (_ | _ | _) | ⟨i, k⟩ <;> rfl

/-- At halt, the sole populated stack contains one Boolean. -/
private theorem done (b : Bool) :
    haltList (machine M enc dec combine) [b] =
      ⟨none, initial M, store M [b] [] [] (empty M)⟩ := by
  unfold haltList
  congr 1
  funext k
  rcases k with (_ | _ | _) | ⟨i, k⟩ <;> rfl

@[simp] private theorem read_raw (a b c : List Bool) (s : Banks M) :
    store M a b c s (temp M .raw) = a := rfl

@[simp] private theorem read_instanceRev (a b c : List Bool) (s : Banks M) :
    store M a b c s (temp M .instanceRev) = b := rfl

@[simp] private theorem read_witnessRev (a b c : List Bool) (s : Banks M) :
    store M a b c s (temp M .witnessRev) = c := rfl

@[simp] private theorem read_bank (a b c : List Bool) (s : Banks M) (i : Bool) (k : (M i).K) :
    store M a b c s (bankKey M i k) = s i k := rfl

@[simp] private theorem read_only (i : Bool) (k : (M i).K) (xs : List ((M i).Γ k)) :
    only M i k xs k = xs := by simp [only]

@[simp] private theorem write_only (i : Bool) (k : (M i).K) (xs ys : List ((M i).Γ k)) :
    update (only M i k xs) k ys = only M i k ys := by simp [only]

@[simp] private theorem only_nil (i : Bool) (k : (M i).K) :
    only M i k [] = (fun _ => []) := update_eq_self k _

@[simp] private theorem inputs_nil : inputs M [] [] = empty M := by
  funext i
  cases i <;> simp [inputs]

@[simp] private theorem input_left (a b) : inputs M a b false = only M false (M false).k₀ a :=
  rfl

@[simp] private theorem input_right (a b) : inputs M a b true = only M true (M true).k₀ b :=
  rfl

@[simp] private theorem write_left (a b v) :
    update (inputs M a b) false (only M false (M false).k₀ v) = inputs M v b := by
  funext i
  cases i <;> simp

@[simp] private theorem write_right (a b v) :
    update (inputs M a b) true (only M true (M true).k₀ v) = inputs M a v := by
  funext i
  cases i <;> simp

/-- Every prefix that unpacks successfully is exactly the canonical encoding of its pair. -/
theorem pack_of_unpack {z u v : List Bool} (h : unpack z = some (u, v)) :
    encodeBitPair (u, v) = z := by
  induction z using unpack.induct generalizing u v with
  | case1 zs => cases h; rfl
  | case2 b zs ih =>
    cases hz : unpack zs with
    | none => simp [unpack, hz] at h
    | some a =>
      obtain ⟨p, q⟩ := a
      have he : encodeBitPair (p, q) = zs := ih hz
      simp only [unpack, hz, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      change true :: b :: encodeBitPair (p, q) = _
      rw [he]
  | case3 z h₁ h₂ =>
    cases z with
    | nil => cases h
    | cons b zs =>
      cases b with
      | false => exact (h₁ zs rfl).elim
      | true =>
        cases zs with
        | nil => cases h
        | cons c zs => exact (h₂ c zs rfl).elim

/-- Save the instance in reverse order and leave the packed witness on the raw stack. -/
private def readInstance (x z rev : List Bool) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .instanceBits (encodeBitPair (x, z)) rev [] (empty M))
      (pass .witnessBits z (x.reverse ++ rev) [] (empty M)) (x.length + 1) := by
  induction x generalizing rev with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapper, encodeBitPair, encodeBitsWithEnd]
    rfl
  | cons b x ih =>
    have step : (machine M enc dec combine).step
        (pass .instanceBits (encodeBitPair (b :: x, z)) rev [] (empty M)) =
        some (pass .instanceBits (encodeBitPair (x, z)) (b :: rev) [] (empty M)) := by
      simp [wrapper, encodeBitPair, encodeBitsWithEnd]
      rfl
    simpa [run, List.reverse_cons, List.append_assoc] using prepend step (ih (b :: rev))

/-- Split the packed witness, saving only the reversed first component. -/
private def readWitness (u v xrev wrev : List Bool) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .witnessBits (encodeBitPair (u, v)) xrev wrev (empty M))
      (pass .firstInput v xrev (u.reverse ++ wrev) (empty M)) (u.length + 1) := by
  induction u generalizing wrev with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapper, encodeBitPair, encodeBitsWithEnd]
    rfl
  | cons b u ih =>
    have step : (machine M enc dec combine).step
        (pass .witnessBits (encodeBitPair (b :: u, v)) xrev wrev (empty M)) =
        some (pass .witnessBits (encodeBitPair (u, v)) xrev (b :: wrev) (empty M)) := by
      simp [wrapper, encodeBitPair, encodeBitsWithEnd]
      rfl
    simpa [run, List.reverse_cons, List.append_assoc] using prepend step (ih (b :: wrev))

/-- Empty the reversed first witness into the first verifier's input. -/
private def restoreFirst (raw xrev wrev : List Bool) (a b) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .firstInput raw xrev wrev (inputs M a b))
      (pass .secondRev raw xrev [] (inputs M (wrev.reverse.map (enc false) ++ a) b))
      (wrev.length + 1) := by
  induction wrev generalizing a with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapper]
    rfl
  | cons w ws ih =>
    have step : (machine M enc dec combine).step (pass .firstInput raw xrev (w :: ws)
        (inputs M a b)) = some (pass .firstInput raw xrev ws (inputs M (enc false w :: a) b)) := by
      simp [wrapper]
      rfl
    simpa [run, List.reverse_cons, List.append_assoc] using prepend step (ih (enc false w :: a))

/-- Reverse the raw second witness to the now-empty scratch stack. -/
private def reverseSecond (raw xrev wrev : List Bool) (s : Banks M) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .secondRev raw xrev wrev s)
      (pass .secondInput [] xrev (raw.reverse ++ wrev) s) (raw.length + 1) := by
  induction raw generalizing wrev with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapper]
    rfl
  | cons w ws ih =>
    have step : (machine M enc dec combine).step (pass .secondRev (w :: ws) xrev wrev s) =
        some (pass .secondRev ws xrev (w :: wrev) s) := by
      simp [wrapper]
      rfl
    simpa [run, List.reverse_cons, List.append_assoc] using prepend step (ih (w :: wrev))

/-- Restore the second witness and push each input's instance delimiter. -/
private def restoreSecond (xrev wrev : List Bool) (a b) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .secondInput [] xrev wrev (inputs M a b))
      (pass .prefix [] xrev [] (inputs M (enc false false :: a)
        (enc true false :: (wrev.reverse.map (enc true) ++ b)))) (wrev.length + 1) := by
  induction wrev generalizing b with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapper]
    rfl
  | cons w ws ih =>
    have step : (machine M enc dec combine).step (pass .secondInput [] xrev (w :: ws)
        (inputs M a b)) = some (pass .secondInput [] xrev ws (inputs M a (enc true w :: b))) := by
      simp [wrapper]
      rfl
    simpa [run, List.reverse_cons, List.append_assoc] using prepend step (ih (enc true w :: b))

private def marks : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: marks xs

/-- Marking each bit commutes with concatenation. -/
private theorem marks_append (xs ys : List Bool) :
    marks (xs ++ ys) = marks xs ++ marks ys := by
  induction xs <;> simp [marks, *]

/-- The marked bits and terminating false give the canonical instance prefix. -/
private theorem marks_end (xs w : List Bool) :
    marks xs ++ false :: w = encodeBitPair (xs, w) := by
  induction xs <;> simp [marks, encodeBitPair, encodeBitsWithEnd, *]

private theorem state_initial (i : Bool) :
    state M i (M i).initialState = initial M := by
  simp [update_eq_self]

private theorem state_at_init (i : Bool) (xs : List ((M i).Γ (M i).k₀)) :
    state M i (initList (M i) xs).var = initial M := state_initial i

private theorem state_at_halt (i : Bool) (xs : List ((M i).Γ (M i).k₁)) :
    state M i (haltList (M i) xs).var = initial M := state_initial i

private abbrev firstStart (a : List ((M false).Γ (M false).k₀))
    (b : List ((M true).Γ (M true).k₀)) : (machine M enc dec combine).Cfg :=
  ⟨some (start M false), initial M, store M [] [] [] (inputs M a b)⟩

/-- Prepend the marked instance to both inputs and start the first verifier. -/
private def restorePrefix (xrev : List Bool) (a b) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .prefix [] xrev [] (inputs M a b))
      (firstStart ((marks xrev.reverse).map (enc false) ++ a)
        ((marks xrev.reverse).map (enc true) ++ b)) (xrev.length + 1) := by
  induction xrev generalizing a b with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [wrapper, marks]
    rfl
  | cons x xs ih =>
    let a' := enc false true :: enc false x :: a
    let b' := enc true true :: enc true x :: b
    have step : (machine M enc dec combine).step (pass .prefix [] (x :: xs) [] (inputs M a b)) =
        some (pass .prefix [] xs [] (inputs M a' b')) := by
      simp [wrapper, a', b']
      rfl
    simpa [run, List.reverse_cons, marks_append, marks, List.append_assoc, a', b']
      using prepend step (ih a' b')



/-- Bounded runs compose when their boundary configurations agree. -/
private def chain {a b c : (machine M enc dec combine).Cfg} {n m : ℕ}
    (r : run a b n) (s : run b c m) : run a c (n + m) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ r s

/-- Clear the reversed witness before returning false. -/
private def rejectWitness (wrev : List Bool) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .rejectWitness [] [] wrev (empty M))
      (haltList (machine M enc dec combine) [false]) (wrev.length + 1) := by
  induction wrev with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    rw [done (enc := enc) (dec := dec) (combine := combine)]
    simp [wrapper, present]
    rfl
  | cons b wrev ih =>
    have step : (machine M enc dec combine).step (pass .rejectWitness [] [] (b :: wrev) (empty M)) =
        some (pass .rejectWitness [] [] wrev (empty M)) := by
      simp [wrapper]
      rfl
    exact prepend step ih

/-- On malformed input, clear both reversal stacks before halting. -/
private def reject (xrev wrev : List Bool) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .rejectInstance [] xrev wrev (empty M))
      (haltList (machine M enc dec combine) [false]) (xrev.length + wrev.length + 2) := by
  induction xrev with
  | nil =>
    have step : (machine M enc dec combine).step (pass .rejectInstance [] [] wrev (empty M)) =
        some (pass .rejectWitness [] [] wrev (empty M)) := by
      simp [wrapper]
      rfl
    simpa [run] using prepend step
      (rejectWitness (enc := enc) (dec := dec) (combine := combine) wrev)
  | cons b xrev ih =>
    have step : (machine M enc dec combine).step (pass .rejectInstance [] (b :: xrev) wrev
        (empty M)) = some (pass .rejectInstance [] xrev wrev (empty M)) := by
      simp [wrapper]
      rfl
    exact widen (prepend step ih) (by simp only [List.length_cons]; omega)

/-- Each malformed prefix has a bounded run to a clean false halt. -/
private def readMalformed (z xrev wrev : List Bool) (h : unpack z = none) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .witnessBits z xrev wrev (empty M))
      (haltList (machine M enc dec combine) [false])
      (z.length + xrev.length + wrev.length + 3) := by
  have last (raw : List Bool) (step : (machine M enc dec combine).step
      (pass .witnessBits raw xrev wrev (empty M)) =
      some (pass .rejectInstance [] xrev wrev (empty M))) :=
    widen (prepend step (reject (enc := enc) (dec := dec) (combine := combine) xrev wrev))
      (show _ ≤ raw.length + xrev.length + wrev.length + 3 by omega)
  match z with
  | [] =>
    apply last []
    simp [wrapper, present]
    rfl
  | false :: zs => cases h
  | [true] =>
    apply last [true]
    simp [wrapper, present, bit]
    rfl
  | true :: b :: zs =>
    have hz : unpack zs = none := by simpa [unpack] using h
    have step : (machine M enc dec combine).step
        (pass .witnessBits (true :: b :: zs) xrev wrev (empty M)) =
        some (pass .witnessBits zs xrev (b :: wrev) (empty M)) := by
      simp [wrapper]
      rfl
    have rest := readMalformed zs xrev (b :: wrev) hz
    exact widen (prepend step rest) (by simp only [List.length_cons]; omega)
termination_by z.length
decreasing_by simp_wf

private theorem write_leftFinished (a b c) :
    update (leftFinished M a b) true c = leftFinished M a c := by
  funext i
  cases i <;> simp [leftFinished]

private theorem replace_leftInput (a b c) :
    update (inputs M a b) false (only M false (M false).k₁ c) =
      leftFinished M c (only M true (M true).k₀ b) := by
  funext i
  cases i <;> simp [leftFinished]

/-- The first simulation ends with the second input unchanged. -/
private def runFirst {a b c n}
    (r : EvalsToInTime (M false).step (initList (M false) a)
      (some (haltList (M false) c)) n) :
    run (enc := enc) (dec := dec) (combine := combine) (firstStart a b)
      (pass .next [] [] [] (leftFinished M c (only M true (M true).k₀ b))) n := by
  have lifted := liftRun (enc := enc) (dec := dec) (combine := combine) false (inputs M a b) r
  have source : liftCfg (enc := enc) (dec := dec) (combine := combine)
      false (inputs M a b) (initList (M false) a) = firstStart a b := by
    unfold liftCfg
    rw [init_store, write_left, state_at_init]
    rfl
  have target : liftCfg (enc := enc) (dec := dec) (combine := combine)
      false (inputs M a b) (haltList (M false) c) =
      pass .next [] [] [] (leftFinished M c (only M true (M true).k₀ b)) := by
    unfold liftCfg
    rw [halt_store, replace_leftInput, state_at_halt]
    rfl
  rw [source, target] at lifted
  exact lifted

/-- The second simulation keeps the first result on its original output stack. -/
private def runSecond {a b c n}
    (r : EvalsToInTime (M true).step (initList (M true) b)
      (some (haltList (M true) c)) n) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .next [] [] [] (leftFinished M a (only M true (M true).k₀ b)))
      (pass .finish [] [] [] (leftFinished M a (only M true (M true).k₁ c))) (n + 1) := by
  let frame := leftFinished M a (only M true (M true).k₀ b)
  have step : (machine M enc dec combine).step (pass .next [] [] [] frame) =
      some (liftCfg (enc := enc) (dec := dec) (combine := combine)
        true frame (initList (M true) b)) := by
    unfold liftCfg
    rw [init_store, write_leftFinished, state_at_init]
    rfl
  have lifted := liftRun (enc := enc) (dec := dec) (combine := combine) true frame r
  have target : liftCfg (enc := enc) (dec := dec) (combine := combine)
      true frame (haltList (M true) c) =
      pass .finish [] [] [] (leftFinished M a (only M true (M true).k₁ c)) := by
    unfold liftCfg
    rw [halt_store, write_leftFinished, state_at_halt]
    rfl
  rw [target] at lifted
  exact prepend step lifted

private theorem emptyOutputs (l r) :
    update (update (leftFinished M [l] (only M true (M true).k₁ [r])) false (fun _ => []))
      true (fun _ => []) = empty M := by
  funext i
  cases i <;> simp

/-- Read both clean outputs, leaving only the resulting bit on the raw stack. -/
private def finish (l : (M false).Γ (M false).k₁) (r : (M true).Γ (M true).k₁) :
    run (enc := enc) (dec := dec) (combine := combine)
      (pass .finish [] [] [] (leftFinished M [l] (only M true (M true).k₁ [r])))
      (haltList (machine M enc dec combine) [combine (dec false l) (dec true r)]) 1 := by
  apply prepend _ (EvalsToInTime.refl _ _)
  rw [done (enc := enc) (dec := dec) (combine := combine)]
  simp [wrapper, bit, leftFinished, emptyOutputs]
  rfl

/-- Parse two witnesses and apply the selected Boolean operation to the verifier results. -/
def relation (R S : List Bool × List Bool → Bool) (combine : Bool → Bool → Bool)
    (a : List Bool × List Bool) : Bool :=
  ((unpack a.2).map fun (u, v) => combine (R (a.1, u)) (S (a.1, v))).getD false

/-- The runtime is the two original polynomials plus linear parsing and dispatch. -/
def timeBound (p q : Polynomial ℕ) : Polynomial ℕ := 2 * Polynomial.X + p + q + 4

private abbrev Verifier (R : List Bool × List Bool → Bool) :=
  TM2ComputableInPolyTime encodeBitPair encodeBool R

private def certify {R : Bool → List Bool × List Bool → Bool}
    (V : ∀ i, Verifier (R i)) (combine : Bool → Bool → Bool) :
    Verifier (relation (R false) (R true) combine) where
  tm := machine (fun i => (V i).tm) (fun i => (V i).inputAlphabet.symm)
    (fun i => (V i).outputAlphabet) combine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timeBound (V false).time (V true).time
  outputsFun := by
    rintro ⟨x, z⟩
    simp only [Equiv.refl, List.map_id]
    let M (i) := (V i).tm
    let enc : Input M := fun i => (V i).inputAlphabet.symm
    let dec : Output M := fun i => (V i).outputAlphabet
    let n := (encodeBitPair (x, z)).length
    let tm := machine M enc dec combine
    have hn : n = 2 * x.length + 1 + z.length := encodeBitPair_length x z
    change run (enc := enc) (dec := dec) (combine := combine) (initList tm (encodeBitPair (x, z)))
      (haltList tm [relation (R false) (R true) combine (x, z)])
      ((timeBound (V false).time (V true).time).eval n)
    have read := readInstance (enc := enc) (dec := dec) (combine := combine) x z []
    rw [List.append_nil] at read
    rw [boot]
    cases hz : unpack z with
    | none =>
      have failed := readMalformed (enc := enc) (dec := dec) (combine := combine)
        z x.reverse [] hz
      simp only [relation, hz, Option.map_none, Option.getD_none]
      refine widen (chain read failed) ?_
      simp [timeBound, List.length_reverse]
      omega
    | some pair =>
      obtain ⟨u, v⟩ := pair
      have hp := pack_of_unpack hz
      have hlen : z.length = 2 * u.length + 1 + v.length := hp ▸ encodeBitPair_length u v
      have split := readWitness (enc := enc) (dec := dec) (combine := combine) u v x.reverse []
      rw [hp, List.append_nil] at split
      have left := restoreFirst (enc := enc) (dec := dec) (combine := combine)
        v x.reverse u.reverse [] []
      rw [inputs_nil, List.reverse_reverse, List.append_nil, List.length_reverse] at left
      have rev := reverseSecond (enc := enc) (dec := dec) (combine := combine)
        v x.reverse [] (inputs M (u.map (enc false)) [])
      rw [List.append_nil] at rev
      have right := restoreSecond (enc := enc) (dec := dec) (combine := combine)
        x.reverse v.reverse (u.map (enc false)) []
      rw [List.reverse_reverse, List.append_nil, List.length_reverse] at right
      have emitPrefix := restorePrefix (enc := enc) (dec := dec) (combine := combine)
        x.reverse (enc false false :: u.map (enc false)) (enc true false :: v.map (enc true))
      rw [List.reverse_reverse, List.length_reverse, ← List.map_cons, ← List.map_cons,
        ← List.map_append, ← List.map_append, marks_end, marks_end] at emitPrefix
      let l := (V false).outputAlphabet.symm (R false (x, u))
      let r := (V true).outputAlphabet.symm (R true (x, v))
      have first := runFirst (enc := enc) (dec := dec) (combine := combine)
        (b := (encodeBitPair (x, v)).map (enc true)) (V false |>.outputsFun (x, u))
      have second := runSecond (enc := enc) (dec := dec) (combine := combine)
        (a := [l]) (V true |>.outputsFun (x, v))
      have output := finish (enc := enc) (dec := dec) (combine := combine) l r
      have hl : dec false l = R false (x, u) := (V false).outputAlphabet.apply_symm_apply _
      have hr : dec true r = R true (x, v) := (V true).outputAlphabet.apply_symm_apply _
      rw [hl, hr] at output
      simp only [relation, hz, Option.map_some, Option.getD_some]
      refine widen (chain read (chain split (chain left (chain rev (chain right
        (chain emitPrefix (chain first (chain second output)))))))) ?_
      have leftLength := encodeBitPair_length x u
      have rightLength := encodeBitPair_length x v
      have hleft := LengthGate.evalMono (V false).time (show (encodeBitPair (x, u)).length ≤ n
        by omega)
      have hright := LengthGate.evalMono (V true).time (show (encodeBitPair (x, v)).length ≤ n
        by omega)
      simp [timeBound]
      omega

/-- Construct a polynomial-time TM2 verifier for the packed relation. -/
def computes {R S : List Bool × List Bool → Bool} (V : Verifier R) (W : Verifier S)
    (combine : Bool → Bool → Bool) : Verifier (relation R S combine) :=
  certify (R := fun i => Bool.rec R S i) (fun i => Bool.rec V W i) combine

/-- The constructed verifier has the stated runtime polynomial. -/
theorem computes_time {R S : List Bool × List Bool → Bool} (V : Verifier R) (W : Verifier S)
    (combine : Bool → Bool → Bool) :
    (computes V W combine).time = timeBound V.time W.time := rfl

end
end OMA.S_opg_p_vs_np.PackedVerifier

#print axioms OMA.S_opg_p_vs_np.PackedVerifier.unpack_pack
#print axioms OMA.S_opg_p_vs_np.PackedVerifier.pack_of_unpack
#print axioms OMA.S_opg_p_vs_np.PackedVerifier.computes
#print axioms OMA.S_opg_p_vs_np.PackedVerifier.computes_time
