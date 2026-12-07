import Transducer
import ManyOneReductions
import PairVerifier

/-!
# Unary-index 3-SAT in the Left to Solve model

AI agents by Baris Ari

A finite scan counts literal markers within each clause and skips the polarity and
unary index. A two-stack TM2 reads the framed instance and either restores it or replaces
it with one empty clause. The witness stays in place. Compose this pass with the checked
CNF verifier to obtain a verifier for the exact raw language `satThree`.
-/

namespace OMA.S_opg_p_vs_np.CnfSat.To3Cnf

open Computability Function StateTransition Turing

private inductive WidthMode
  | marker (count : Fin 4)
  | polarity (count : Fin 4)
  | index (count : Fin 4)
  deriving DecidableEq

private instance : Fintype WidthMode where
  elems := Finset.univ.image WidthMode.marker ∪ Finset.univ.image WidthMode.polarity ∪
    Finset.univ.image WidthMode.index
  complete m := by cases m <;> simp

private abbrev start : Option WidthMode := some (.marker 0)

/-- Count complete literal tokens by their markers. A fourth marker enters a dead state. -/
private def advance : Option WidthMode → Bool → Option WidthMode
  | none, _ => none
  | some (.marker _), false => start
  | some (.marker n), true =>
    if h : n.val + 1 < 4 then some (.polarity ⟨n.val + 1, h⟩) else none
  | some (.polarity n), _ => some (.index n)
  | some (.index n), false => some (.marker n)
  | some (.index n), true => some (.index n)

/-- The scan must finish between clauses without having passed a fourth marker. -/
def widthCheck (x : Bits) : Bool := decide (x.foldl advance start = start)

/-- An overflow state persists through all remaining bits. -/
private theorem fold_dead (x : Bits) : x.foldl advance none = none := by
  induction x with
  | nil => rfl
  | cons b x ih => exact ih

/-- The unary index changes the mode only at its terminating zero. -/
private theorem fold_index (n : Fin 4) (i : ℕ) (tail : Bits) :
    (encodeIndex i ++ tail).foldl advance (some (.index n)) =
      tail.foldl advance (some (.marker n)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show encodeIndex (i + 1) = true :: encodeIndex i by
      simp [encodeIndex, List.replicate_succ]]
    exact ih

/-- Reading a complete clause resets the count exactly when its width fits. -/
private theorem fold_clause (n : Fin 4) (c : List Literal) (tail : Bits) :
    (c.flatMap encodeLiteral ++ false :: tail).foldl advance (some (.marker n)) =
      if n.val + c.length ≤ 3 then tail.foldl advance start else none := by
  induction c generalizing n with
  | nil =>
    have hn : n.val ≤ 3 := by have := n.isLt; omega
    simp [advance, hn]
  | cons l c ih =>
    simp only [List.flatMap_cons, List.append_assoc, encodeLiteral, List.cons_append,
      List.foldl_cons, List.length_cons]
    rw [show advance (some (.marker n)) true =
      (if h : n.val + 1 < 4 then some (.polarity ⟨n.val + 1, h⟩) else none) from rfl]
    by_cases h : n.val + 1 < 4
    · rw [dif_pos h]
      rw [show advance (some (.polarity ⟨n.val + 1, h⟩)) l.polarity =
        some (.index ⟨n.val + 1, h⟩) by cases l.polarity <;> rfl, fold_index, ih]
      have he : n.val + 1 + c.length ≤ 3 ↔ n.val + (c.length + 1) ≤ 3 := by omega
      simp only [he]
    · rw [dif_neg h, show advance none l.polarity = none by rfl, fold_dead, if_neg (by omega)]

/-- On any formula encoding the width scan tests exactly the per-clause bound. -/
theorem widthCheck_encoded (f : Formula) : widthCheck (encodeFormula f) ↔ WidthThree f := by
  induction f with
  | nil => simp [encodeFormula, widthCheck, WidthThree]
  | cons c f ih =>
    rw [widthCheck, decide_eq_true_eq, encodeFormula, fold_clause]
    simp only [Fin.val_zero, Nat.zero_add]
    have ht : ((encodeFormula f).foldl advance start = start) ↔ WidthThree f := by
      simpa only [widthCheck, decide_eq_true_eq] using ih
    by_cases hc : c.length ≤ 3 <;> simp [hc, ht, WidthThree]

/-- Replace a rejected instance with the encoding of one empty clause. -/
def gateWidth (a : Bits × Bits) : Bits × Bits :=
  (if widthCheck a.1 then a.1 else [false], a.2)

/-- The original verifier checks the filtered pair. -/
def verifyThree (a : Bits × Bits) : Bool := verify (gateWidth a)

/-- An empty clause is rejected for every witness. -/
private theorem verify_empty_clause (w : Bits) : verify ([false], w) = false := rfl

/-- The gate and CNF verifier both have to accept the original input. -/
theorem verifyThree_eq (x w : Bits) : verifyThree (x, w) = (widthCheck x && verify (x, w)) := by
  cases h : widthCheck x <;> simp [verifyThree, gateWidth, h, verify_empty_clause]

private inductive Stack | raw | saved deriving DecidableEq

private instance : Fintype Stack where
  elems := {.raw, .saved}
  complete k := by cases k <;> simp

private inductive Label
  | scan (mode : Option WidthMode)
  | drain (accept : Bool)
  deriving DecidableEq

private instance : Fintype Label where
  elems := Finset.univ.image Label.scan ∪ Finset.univ.image Label.drain
  complete l := by cases l <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Label (Option Bool)

private def read (k : Stack) (onEmpty : Stmt) (onBit : Bool → Stmt) : Stmt :=
  .pop k (fun _ b => b)
    (.branch Option.isSome (.branch (fun s => s.getD false) (onBit true) (onBit false)) onEmpty)

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

private def put (k : Stack) (b : Bool) (next : Stmt) : Stmt := .push k (fun _ => b) next

private def stop : Stmt := .load (fun _ => none) .halt

/-- The scan saves the instance backwards. The drain restores or discards the saved bits. -/
private def program : Label → Stmt
  | .scan m =>
    read .raw stop fun marker =>
      if marker then
        read .raw stop fun b => put .saved b (jump (.scan (advance m b)))
      else if m = start then put .raw false (jump (.drain true)) else jump (.drain false)
  | .drain accept =>
    if accept then read .saved stop fun b => put .raw b (put .raw true (jump (.drain true)))
    else read .saved (put .raw false (put .raw false (put .raw true stop)))
      fun _ => jump (.drain false)

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .raw
  k₁ := .raw
  Γ _ := Bool
  Λ := Label
  main := .scan start
  σ := Option Bool
  initialState := none
  m := program

private def contents (r s : Bits) : Stack → Bits
  | .raw => r
  | .saved => s

private def cfg (l : Label) (r s : Bits) : machine.Cfg := ⟨some l, none, contents r s⟩

/-- Updating the raw stack leaves saved bits intact. -/
@[simp] private theorem update_raw (r s x : Bits) :
    update (contents r s) .raw x = contents x s := by funext k; cases k <;> rfl

/-- Updating the saved stack leaves the raw input intact. -/
@[simp] private theorem update_saved (r s x : Bits) :
    update (contents r s) .saved x = contents r x := by funext k; cases k <;> rfl

/-- The first list represents the raw stack. -/
@[simp] private theorem stacks_raw (r s : Bits) : contents r s .raw = r := rfl

/-- The second list represents the saved stack. -/
@[simp] private theorem stacks_saved (r s : Bits) : contents r s .saved = s := rfl

/-- The scan starts between clauses with no saved bits. -/
private theorem init_eq (x : Bits) : initList machine x = cfg (.scan start) x [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

/-- Only the raw stack contains data at halt. -/
private theorem halt_eq (x : Bits) : haltList machine x = ⟨none, none, contents x []⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

private abbrev Run (a b : machine.Cfg) (n : ℕ) := EvalsToInTime machine.step a (some b) n

private def prepend {a b c : machine.Cfg} {n : ℕ} (h : machine.step a = some b)
    (run : Run b c n) : Run a c (n + 1) :=
  ⟨⟨run.steps + 1, by rw [iterate_succ_apply]; exact (congrArg _ h).trans run.evals_in_steps⟩,
    Nat.succ_le_succ run.steps_le_m⟩

private def relax {a b : machine.Cfg} {m n : ℕ} (run : Run a b m) (h : m ≤ n) :
    Run a b n := ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

attribute [local simp] program cfg read put jump stop

/-- Read the framed formula, leaving the witness and delimiter in place for final dispatch. -/
private def readPair (f w s : Bits) (m : Option WidthMode) :
    Run (cfg (.scan m) (encodeBitPair (f, w)) s)
      (cfg (.scan (f.foldl advance m)) (false :: w) (f.reverse ++ s)) f.length := by
  induction f generalizing m s with
  | nil => exact EvalsToInTime.refl _ _
  | cons b f ih =>
    have h : machine.step (cfg (.scan m) (encodeBitPair (b :: f, w)) s) =
        some (cfg (.scan (advance m b)) (encodeBitPair (f, w)) (b :: s)) := by
      cases b <;> simp [FinTM2.step, machine, encodeBitPair, encodeBitsWithEnd] <;> rfl
    simpa only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons] using prepend h (ih (b :: s) (advance m b))

/-- Restore the saved bits, using the original instance framing. -/
private def restore (f w s : Bits) :
    Run (cfg (.drain true) (encodeBitPair (f, w)) s)
      (haltList machine (encodeBitPair (s.reverse ++ f, w))) (s.length + 1) := by
  induction s generalizing f with
  | nil =>
    have h : machine.step (cfg (.drain true) (encodeBitPair (f, w)) []) =
        some (haltList machine (encodeBitPair (f, w))) := by
      simp [FinTM2.step, machine, halt_eq]; rfl
    exact prepend h (EvalsToInTime.refl _ _)
  | cons b s ih =>
    have h : machine.step (cfg (.drain true) (encodeBitPair (f, w)) (b :: s)) =
        some (cfg (.drain true) (encodeBitPair (b :: f, w)) s) := by
      cases b <;> simp [FinTM2.step, machine, encodeBitPair, encodeBitsWithEnd] <;> rfl
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons] using
      prepend h (ih (b :: f))

/-- Discard the saved bits and put the empty clause in front of the original witness. -/
private def discard (w s : Bits) :
    Run (cfg (.drain false) w s) (haltList machine (encodeBitPair ([false], w)))
      (s.length + 1) := by
  induction s with
  | nil =>
    have h : machine.step (cfg (.drain false) w []) =
        some (haltList machine (encodeBitPair ([false], w))) := by
      simp [FinTM2.step, machine, halt_eq, encodeBitPair, encodeBitsWithEnd]; rfl
    exact prepend h (EvalsToInTime.refl _ _)
  | cons b s ih =>
    have h : machine.step (cfg (.drain false) w (b :: s)) =
        some (cfg (.drain false) w s) := by
      cases b <;> simp [FinTM2.step, machine] <;> rfl
    exact prepend h ih

/-- Consume the pair delimiter, then restore or discard the saved instance. -/
private def finish (f w : Bits) :
    Run (cfg (.scan (f.foldl advance start)) (false :: w) f.reverse)
      (haltList machine (encodeBitPair (gateWidth (f, w)))) (f.length + 2) := by
  by_cases h : f.foldl advance start = start
  · have step : machine.step (cfg (.scan start) (false :: w) f.reverse) =
        some (cfg (.drain true) (encodeBitPair ([], w)) f.reverse) := by
      simp [FinTM2.step, machine, encodeBitPair, encodeBitsWithEnd]; rfl
    simpa [gateWidth, widthCheck, h] using prepend step (restore [] w f.reverse)
  · have step : machine.step (cfg (.scan (f.foldl advance start)) (false :: w) f.reverse) =
        some (cfg (.drain false) w f.reverse) := by
      simp [FinTM2.step, machine, h]; rfl
    simpa [gateWidth, widthCheck, h] using prepend step (discard w f.reverse)

/-- The two-stack width gate runs in at most the framed input length plus one step. -/
noncomputable def widthGateMachine :
    TM2ComputableInPolyTime encodeBitPair encodeBitPair gateWidth where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + 1
  outputsFun := by
    rintro ⟨f, w⟩
    change Run (initList machine (List.map id (encodeBitPair (f, w))))
      (haltList machine (List.map id (encodeBitPair (gateWidth (f, w)))))
      ((Polynomial.X + 1).eval (encodeBitPair (f, w)).length)
    rw [List.map_id, List.map_id, init_eq]
    have first := readPair f w [] start
    simp only [List.append_nil] at first
    refine relax (EvalsToInTime.trans _ _ _ _ _ _ first (finish f w)) ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, encodeBitPair_length]
    omega

/-- Run the certified CNF verifier after checking width in the framed input. -/
noncomputable def verifierThreeMachine :
    TM2ComputableInPolyTime encodeBitPair encodeBool verifyThree :=
  compose widthGateMachine verifierMachine

/-- The target requires a complete encoding of a satisfiable formula of width at most three. -/
theorem satThree_spec (x : Bits) :
    satThree x ↔ ∃ f, encodeFormula f = x ∧ WidthThree f ∧ Satisfiable f := by
  classical
  rw [satThree, decide_eq_true_eq]

/-- On every bitstring, exact 3-SAT membership is equivalent to a linear-size certificate. -/
theorem satThree_iff_verifier (x : Bits) :
    satThree x ↔ ∃ w : Bits, w.length ≤ x.length ∧ verifyThree (x, w) := by
  rw [satThree_spec]
  constructor
  · rintro ⟨f, rfl, hw, hs⟩
    obtain ⟨w, hlen, hv⟩ := (sat_iff_verifier _).1 ((sat_encode f).2 hs)
    exact ⟨w, hlen, by rw [verifyThree_eq, (widthCheck_encoded f).2 hw, hv]; rfl⟩
  · rintro ⟨w, hlen, hv⟩
    rw [verifyThree_eq, Bool.and_eq_true] at hv
    obtain ⟨f, rfl⟩ := verify_reencode hv.2
    have hs := (sat_iff_verifier _).2 ⟨w, hlen, hv.2⟩
    exact ⟨f, rfl, (widthCheck_encoded f).1 hv.1, (sat_encode f).1 hs⟩

/-- On encoded formulas, exact 3-SAT tests both clause width and satisfiability. -/
theorem satThree_encode (f : Formula) :
    satThree (encodeFormula f) ↔ WidthThree f ∧ Satisfiable f := by
  rw [satThree_iff_verifier]
  simp only [verifyThree_eq, Bool.and_eq_true, widthCheck_encoded]
  rw [← sat_encode f, sat_iff_verifier]
  tauto

/-- The canonical NP class contains the exact raw unary-index 3-SAT language. -/
theorem satThree_mem_NPClass : satThree ∈ NPClass := by
  refine ⟨Polynomial.X, verifyThree, ⟨verifierThreeMachine⟩, fun x => ?_⟩
  simpa only [Polynomial.eval_X] using satThree_iff_verifier x

/-- The existing transducer preserves the Boolean answer on every raw input. -/
theorem reduceBits_preserves_answer (x : Bits) : sat x = satThree (reduceBits x) :=
  Bool.eq_iff_iff.mpr (reduceBits_correct x)

/-- The existing transducer realises the canonical many-one reduction to exact 3-SAT. -/
theorem sat_manyOne_satThree : PolyTimeManyOne sat satThree :=
  ⟨reduceBits, ⟨reduceBitsMachine⟩, reduceBits_preserves_answer⟩

/-- NP-hardness of this CNF language would imply NP-completeness of exact 3-SAT. -/
theorem satThree_complete_of_sat_hard (hard : ∀ L ∈ NPClass, PolyTimeManyOne L sat) :
    satThree ∈ NPClass ∧ ∀ L ∈ NPClass, PolyTimeManyOne L satThree :=
  ⟨satThree_mem_NPClass, fun L h => (hard L h).trans sat_manyOne_satThree⟩

/-- Conditional on CNF NP-hardness, exact 3-SAT is in P exactly when P equals NP. -/
theorem satThree_mem_PClass_iff_eq_of_sat_hard (hard : ∀ L ∈ NPClass, PolyTimeManyOne L sat) :
    satThree ∈ PClass ↔ PClass = NPClass := by
  constructor
  · intro h
    exact Set.Subset.antisymm pClass_subset_npClass fun L hL =>
      ((satThree_complete_of_sat_hard hard).2 L hL).mem_PClass h
  · exact fun h => h.symm ▸ satThree_mem_NPClass

/-- Conditional on CNF NP-hardness, P versus NP reduces to excluding exact 3-SAT from P. -/
theorem p_ne_np_iff_satThree_not_mem_PClass_of_sat_hard
    (hard : ∀ L ∈ NPClass, PolyTimeManyOne L sat) :
    PClass ≠ NPClass ↔ satThree ∉ PClass :=
  (not_congr (satThree_mem_PClass_iff_eq_of_sat_hard hard)).symm

#print axioms widthCheck_encoded
#print axioms verifyThree_eq
#print axioms widthGateMachine
#print axioms verifierThreeMachine
#print axioms satThree_spec
#print axioms satThree_iff_verifier
#print axioms satThree_encode
#print axioms satThree_mem_NPClass
#print axioms reduceBits_preserves_answer
#print axioms sat_manyOne_satThree
#print axioms satThree_complete_of_sat_hard
#print axioms satThree_mem_PClass_iff_eq_of_sat_hard
#print axioms p_ne_np_iff_satThree_not_mem_PClass_of_sat_hard

end OMA.S_opg_p_vs_np.CnfSat.To3Cnf
