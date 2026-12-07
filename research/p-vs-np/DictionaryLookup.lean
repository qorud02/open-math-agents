import DenseRenumbering

/-!
# A TM2 dictionary search for dense CNF renumbering

AI agents by Baris Ari

The input contains a reversed query word and a list of forward dictionary words. The machine
loads the query in forward order, scans one entry at a time and restores the matched prefix
between attempts. Each missed entry contributes one unary bit. All work stacks are cleared.
-/

namespace OMA.S_opg_p_vs_np.CnfSat.DenseRenumbering

open Computability Function StateTransition Turing

/-- Frame the reversed query and then each dictionary entry using the project's binary framing. -/
def encodeLookup (a : Bits × List Bits) : Bits :=
  encodeBitsWithEnd a.1.reverse ++ a.2.flatMap encodeBitsWithEnd

private inductive Key
  | raw | query | saved | out
  deriving DecidableEq

private instance : Fintype Key where
  elems := {.raw, .query, .saved, .out}
  complete k := by cases k <;> simp

private inductive Label
  | loadQuery | start | compare | skip | restore | clearRaw | clearQuery | clearSaved
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.loadQuery, .start, .compare, .skip, .restore, .clearRaw, .clearQuery, .clearSaved}
  complete l := by cases l <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Key => Bool) Label (Option Bool)

/-- Read a bit from a stack, or take its empty branch, optionally preserving its head. -/
private def read (pop : Bool) (k : Key) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  let next := .branch Option.isSome (.branch (fun s => s.getD false) (bit true) (bit false)) empty
  if pop then .pop k (fun _ x => x) next else .peek k (fun _ x => x) next

/-- Dispatch to a label and reset the finite local state. -/
private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

/-- Push one known bit. -/
private def put (k : Key) (b : Bool) (next : Stmt) : Stmt := .push k (fun _ => b) next

/-- Scan entries and add one unary bit for each missed entry. -/
private def program : Label → Stmt
  | .loadQuery => read true .raw (jump .clearRaw) fun more =>
    if more then read true .raw (jump .clearRaw) fun b => put .query b (jump .loadQuery)
    else put .out false (jump .start)
  | .start => read false .raw (jump .clearRaw) fun _ => jump .compare
  | .compare => read true .raw (jump .clearRaw) fun more =>
    if more then read true .raw (jump .clearRaw) fun b =>
      read false .query (jump .skip) fun q =>
        if q == b then .pop .query (fun _ _ => none) (put .saved b (jump .compare))
        else jump .skip
    else read false .query (jump .clearRaw) fun _ => jump .restore
  | .skip => read true .raw (jump .clearRaw) fun more =>
    if more then read true .raw (jump .clearRaw) fun _ => jump .skip else jump .restore
  | .restore => read true .saved (put .out true (jump .start)) fun b => put .query b (jump .restore)
  | .clearRaw => read true .raw (jump .clearQuery) fun _ => jump .clearRaw
  | .clearQuery => read true .query (jump .clearSaved) fun _ => jump .clearQuery
  | .clearSaved => read true .saved (.load (fun _ => none) .halt) fun _ => jump .clearSaved

private abbrev machine : FinTM2 where
  K := Key
  k₀ := .raw
  k₁ := .out
  Γ _ := Bool
  Λ := Label
  main := .loadQuery
  σ := Option Bool
  initialState := none
  m := program

private def contents (raw query saved out : Bits) : Key → Bits
  | .raw => raw
  | .query => query
  | .saved => saved
  | .out => out

private def cfg (label : Label) (raw query saved out : Bits) : machine.Cfg :=
  ⟨some label, none, contents raw query saved out⟩

@[simp] private theorem update_raw (x) :
    update (contents r q s o) .raw x = contents x q s o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_query (x) :
    update (contents r q s o) .query x = contents r x s o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_saved (x) :
    update (contents r q s o) .saved x = contents r q x o := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_out (x) :
    update (contents r q s o) .out x = contents r q s x := by
  funext k
  cases k <;> rfl

private theorem init_eq (r) : initList machine r = cfg .loadQuery r [] [] [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (o) : haltList machine o = ⟨none, none, contents [] [] [] o⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

private abbrev Run (a b : machine.Cfg) (n : ℕ) := EvalsToInTime machine.step a (some b) n

/-- Charge one checked transition before the remainder of a run. -/
private def prepend {a b c : machine.Cfg} {n : ℕ} (h : machine.step a = some b)
    (run : Run b c n) : Run a c (n + 1) :=
  ⟨⟨run.steps + 1, by rw [iterate_succ_apply]; exact (congrArg _ h).trans run.evals_in_steps⟩,
    Nat.succ_le_succ run.steps_le_m⟩

/-- Combine runs and relax the bound to any larger proposed time. -/
private def thenRun {a b c : machine.Cfg} {m n p : ℕ}
    (first : Run a b m) (second : Run b c n) (h : m + n ≤ p) : Run a c p := by
  have run := EvalsToInTime.trans _ _ _ _ _ _ first second
  exact ⟨run.toEvalsTo, run.steps_le_m.trans (by omega)⟩

/-- Relax a run's bound. -/
private def relax {a b : machine.Cfg} {n m : ℕ} (run : Run a b n) (h : n ≤ m) : Run a b m :=
  ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

attribute [local simp] program cfg read jump put

/-- The framing uses two bits per word bit and one terminator. -/
private theorem framed_length (w : Bits) : (encodeBitsWithEnd w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [encodeBitsWithEnd, List.length_cons]; omega

/-- Load the query and initialise the unary output with its terminator. -/
private def loadRun (w raw query : Bits) :
    Run (cfg .loadQuery (encodeBitsWithEnd w ++ raw) query [] [])
      (cfg .start raw (w.reverse ++ query) [] [false]) (w.length + 1) := by
  induction w generalizing query with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [encodeBitsWithEnd, FinTM2.step, machine, contents]
    rfl
  | cons b w ih =>
    have hs : machine.step (cfg .loadQuery (encodeBitsWithEnd (b :: w) ++ raw) query [] []) =
        some (cfg .loadQuery (encodeBitsWithEnd w ++ raw) (b :: query) [] []) := by
      cases b <;> simp [encodeBitsWithEnd, FinTM2.step, machine, contents] <;> rfl
    simpa [List.reverse_cons, List.append_assoc] using prepend hs (ih (b :: query))

/-- After a mismatch, discard the remainder of the framed dictionary word. -/
private def skipRun (w raw query saved out : Bits) :
    Run (cfg .skip (encodeBitsWithEnd w ++ raw) query saved out)
      (cfg .restore raw query saved out) (w.length + 1) := by
  induction w with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [encodeBitsWithEnd, FinTM2.step, machine, contents]
    rfl
  | cons b w ih =>
    apply prepend _ ih
    cases b <;> simp [encodeBitsWithEnd, FinTM2.step, machine, contents] <;> rfl

/-- Restore the original query and add a unary one before the next attempt. -/
private def restoreRun (raw query saved out : Bits) :
    Run (cfg .restore raw query saved out)
      (cfg .start raw (saved.reverse ++ query) [] (true :: out)) (saved.length + 1) := by
  induction saved generalizing query with
  | nil =>
    apply prepend _ (EvalsToInTime.refl _ _)
    simp [FinTM2.step, machine, contents]
    rfl
  | cons b saved ih =>
    have hs : machine.step (cfg .restore raw query (b :: saved) out) =
        some (cfg .restore raw (b :: query) saved out) := by
      cases b <;> simp [FinTM2.step, machine, contents] <;> rfl
    simpa [List.reverse_cons, List.append_assoc] using prepend hs (ih (b :: query))

/-- Clear all work stacks and halt with the computed unary index. -/
private def clearRun (raw query saved out : Bits) :
    Run (cfg .clearRaw raw query saved out) (haltList machine out)
      (raw.length + query.length + saved.length + 3) := by
  have savedRun :
      Run (cfg .clearSaved [] [] saved out) (haltList machine out) (saved.length + 1) := by
    induction saved with
    | nil =>
      apply prepend _ (EvalsToInTime.refl _ _)
      simp [halt_eq, FinTM2.step, machine, contents]
      rfl
    | cons b saved ih =>
      apply prepend _ ih
      cases b <;> simp [FinTM2.step, machine, contents] <;> rfl
  have queryRun : Run (cfg .clearQuery [] query saved out) (haltList machine out)
      (query.length + saved.length + 2) := by
    induction query with
    | nil => simpa using prepend (by simp [FinTM2.step, machine, contents]; rfl) savedRun
    | cons b query ih =>
      have hs : machine.step (cfg .clearQuery [] (b :: query) saved out) =
          some (cfg .clearQuery [] query saved out) := by
        cases b <;> simp [FinTM2.step, machine, contents] <;> rfl
      simpa only [List.length_cons, Nat.add_right_comm] using prepend hs ih
  induction raw with
  | nil => simpa using prepend (by simp [FinTM2.step, machine, contents]; rfl) queryRun
  | cons b raw ih =>
    have hs : machine.step (cfg .clearRaw (b :: raw) query saved out) =
        some (cfg .clearRaw raw query saved out) := by
      cases b <;> simp [FinTM2.step, machine, contents] <;> rfl
    simpa only [List.length_cons, Nat.add_right_comm] using prepend hs ih

/-- One comparison either finds the word or restores the original query for the next entry. -/
private def compareRun (w raw query saved out : Bits) :
    Run (cfg .compare (encodeBitsWithEnd w ++ raw) query saved out)
      (if query = w then cfg .clearRaw raw [] (w.reverse ++ saved) out
       else cfg .start raw (saved.reverse ++ query) [] (true :: out))
      (2 * w.length + saved.length + 2) := by
  induction w generalizing query saved with
  | nil =>
    cases query with
    | nil =>
      simp only [List.reverse_nil, List.nil_append, ↓reduceIte]
      exact relax (prepend (by simp [encodeBitsWithEnd, FinTM2.step, machine, contents]; rfl)
        (EvalsToInTime.refl _ _)) (by simp)
    | cons a query =>
      simp only [List.cons_ne_nil, ↓reduceIte]
      exact relax (prepend (by
        cases a <;> simp [encodeBitsWithEnd, FinTM2.step, machine, contents] <;> rfl)
        (restoreRun raw (a :: query) saved out)) (by simp)
  | cons b w ih =>
    have miss (q : Bits) (hq : q.head? ≠ some b) :
        Run (cfg .compare (encodeBitsWithEnd (b :: w) ++ raw) q saved out)
          (cfg .start raw (saved.reverse ++ q) [] (true :: out))
          (2 * (b :: w).length + saved.length + 2) := by
      have hs : machine.step (cfg .compare (encodeBitsWithEnd (b :: w) ++ raw) q saved out) =
          some (cfg .skip (encodeBitsWithEnd w ++ raw) q saved out) := by
        cases q with
        | nil => cases b <;> simp [encodeBitsWithEnd, FinTM2.step, machine, contents] <;> rfl
        | cons a q =>
          cases a <;> cases b <;>
            simp_all [encodeBitsWithEnd, FinTM2.step, machine, contents] <;> rfl
      exact thenRun (prepend hs (skipRun w raw q saved out))
        (restoreRun raw q saved out) (by simp; omega)
    cases query with
    | nil => simpa using miss [] (by simp)
    | cons a query =>
      by_cases h : a = b
      · subst a
        have hs : machine.step (cfg .compare (encodeBitsWithEnd (b :: w) ++ raw)
            (b :: query) saved out) =
            some (cfg .compare (encodeBitsWithEnd w ++ raw) query (b :: saved) out) := by
          cases b <;> simp [encodeBitsWithEnd, FinTM2.step, machine, contents] <;> rfl
        have run := prepend hs (ih query (b :: saved))
        simp only [List.cons.injEq, true_and]
        by_cases he : query = w <;> simp only [he, ↓reduceIte, List.reverse_cons,
          List.append_assoc, List.singleton_append] at run ⊢ <;>
          exact relax run (by simp only [List.length_cons]; omega)
      · simpa [List.cons.injEq, h] using miss (a :: query) (by simpa using h)

/-- Adding a missed entry prepends one bit to the unary output. -/
private theorem encodeIndex_succ (n : ℕ) : encodeIndex (n + 1) = true :: encodeIndex n := by
  simp [encodeIndex, List.replicate_succ]

/-- The head of a framed entry exists even for the empty word. -/
private theorem start_step (w raw query out : Bits) :
    machine.step (cfg .start (encodeBitsWithEnd w ++ raw) query [] out) =
      some (cfg .compare (encodeBitsWithEnd w ++ raw) query [] out) := by
  cases w <;> simp [encodeBitsWithEnd, FinTM2.step, machine, contents] <;> rfl

/-- Look up the first occurrence, with dictionary length as sentinel for an absent word. -/
private def lookupRun (table : List Bits) (query : Bits) (k : ℕ) :
    Run (cfg .start (table.flatMap encodeBitsWithEnd) query [] (encodeIndex k))
      (haltList machine (encodeIndex (table.idxOf query + k)))
      (4 * (table.flatMap encodeBitsWithEnd).length + query.length + 6) := by
  induction table generalizing k with
  | nil =>
    have hs : machine.step (cfg .start [] query [] (encodeIndex k)) =
        some (cfg .clearRaw [] query [] (encodeIndex k)) := by
      simp [FinTM2.step, machine, contents]
      rfl
    simp only [List.flatMap_nil, List.idxOf_nil, Nat.zero_add]
    exact relax (prepend hs (clearRun [] query [] (encodeIndex k))) (by simp)
  | cons w table ih =>
    let raw := table.flatMap encodeBitsWithEnd
    have start := prepend (start_step w raw query (encodeIndex k))
      (compareRun w raw query [] (encodeIndex k))
    simp only [List.flatMap_cons]
    by_cases h : query = w
    · subst query
      simp only [↓reduceIte, List.append_nil] at start
      simp only [List.idxOf_cons_self, Nat.zero_add]
      exact thenRun start (clearRun raw [] w.reverse (encodeIndex k))
        (by simp only [List.length_append, framed_length, List.length_nil, List.length_reverse];
            dsimp [raw]; omega)
    · simp only [h, ↓reduceIte, List.reverse_nil, List.nil_append, ← encodeIndex_succ] at start
      rw [List.idxOf_cons_ne _ (Ne.symm h), Nat.succ_add, ← Nat.add_succ]
      exact thenRun start (ih (k + 1))
        (by simp only [List.length_append, framed_length, List.length_nil]; dsimp [raw]; omega)

/-- A dictionary search emits exactly the existing unary code in linear TM2 time. -/
noncomputable def dictionaryLookupMachine :
    TM2ComputableInPolyTime encodeLookup encodeIndex (fun a => a.2.idxOf a.1) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 4 * Polynomial.X + 7
  outputsFun := by
    rintro ⟨query, table⟩
    change Run (initList machine (List.map id (encodeLookup (query, table))))
      (haltList machine (List.map id (encodeIndex (table.idxOf query)))) _
    rw [List.map_id, List.map_id, init_eq]
    have loaded := loadRun query.reverse (table.flatMap encodeBitsWithEnd) []
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at loaded
    have found := lookupRun table query 0
    simp only [Nat.add_zero] at found
    exact thenRun loaded found
      (by simp [encodeLookup, framed_length, Nat.mul_add]; omega)

/-- Specialise the search to a prepared query and dictionary from the binary CNF bridge. -/
noncomputable def denseIndexMachine :
    TM2ComputableInPolyTime
      (fun a : BinaryFormula × Bits => encodeLookup (normalise a.2, dictionary a.1))
      encodeIndex (fun a => index a.1 a.2) where
  tm := dictionaryLookupMachine.tm
  inputAlphabet := dictionaryLookupMachine.inputAlphabet
  outputAlphabet := dictionaryLookupMachine.outputAlphabet
  time := dictionaryLookupMachine.time
  outputsFun a := dictionaryLookupMachine.outputsFun (normalise a.2, dictionary a.1)

/-- Removing high zeros never increases the length of a word. -/
private theorem normalise_length_le (w : Bits) : (normalise w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases hw : normalise w with
    | nil => cases b <;> simp [normalise, hw]
    | cons c cs => simpa [normalise, hw] using Nat.succ_le_succ ih

/-- The framed stream of normalised words fits within the original formula's bit count. -/
private theorem occurrence_frames_le (f : BinaryFormula) :
    ((occurrences f).flatMap encodeBitsWithEnd).length ≤ (encodeBinary f).length := by
  have clause (c : List BinaryLiteral) :
      ((c.map fun l => normalise l.index).flatMap encodeBitsWithEnd).length ≤
        (c.flatMap encodeBinaryLiteral).length := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      have hl := normalise_length_le l.index
      simp only [List.map_cons, List.flatMap_cons, List.length_append, encodeBinaryLiteral,
        List.length_cons, framed_length]
      omega
  induction f with
  | nil => rfl
  | cons c f ih =>
    have hc := clause c
    simp only [occurrences, List.flatMap_cons, List.flatMap_append, List.length_append,
      encodeBinary, List.length_cons] at ih ⊢
    omega

/-- The prepared dictionary and any occurring query together use at most twice the source size. -/
theorem encodeLookup_length_le {f : BinaryFormula} {c : List BinaryLiteral} {l : BinaryLiteral}
    (hc : c ∈ f) (hl : l ∈ c) :
    (encodeLookup (normalise l.index, dictionary f)).length ≤ 2 * (encodeBinary f).length := by
  have hmem : normalise l.index ∈ occurrences f :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_map_of_mem hl⟩
  have hquery := ((List.singleton_sublist.mpr hmem).flatMap encodeBitsWithEnd).length_le
  have hdict := ((List.dedup_sublist (occurrences f)).flatMap encodeBitsWithEnd).length_le
  have hinput := occurrence_frames_le f
  simp only [List.flatMap_singleton] at hquery
  simp only [encodeLookup, List.length_append, framed_length, List.length_reverse] at hquery ⊢
  change ((dictionary f).flatMap encodeBitsWithEnd).length ≤ _ at hdict
  omega

/-- Given the prepared dictionary and query, one lookup takes at most `8 * n + 7` TM2 steps,
where `n` is the input formula's original bit count. -/
theorem denseIndexMachine_steps_le {f : BinaryFormula} {c : List BinaryLiteral}
    {l : BinaryLiteral} (hc : c ∈ f) (hl : l ∈ c) :
    (denseIndexMachine.outputsFun (f, l.index)).steps ≤ 8 * (encodeBinary f).length + 7 := by
  have hs := (denseIndexMachine.outputsFun (f, l.index)).steps_le_m
  have hi := encodeLookup_length_le hc hl
  change (denseIndexMachine.outputsFun (f, l.index)).steps ≤
    (4 * Polynomial.X + 7 : Polynomial ℕ).eval
      (encodeLookup (normalise l.index, dictionary f)).length at hs
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hs
  omega

#print axioms dictionaryLookupMachine
#print axioms denseIndexMachine
#print axioms encodeLookup_length_le
#print axioms denseIndexMachine_steps_le

end OMA.S_opg_p_vs_np.CnfSat.DenseRenumbering
