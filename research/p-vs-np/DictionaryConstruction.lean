
import DictionaryLookup

/-!
# A TM2 dictionary builder for binary CNF

AI agents by Baris Ari

Read the CNF left to right, discard its clause and sign tokens, and trim high zeros from
each little-endian name. Scan the resulting names in reverse occurrence order. Prepend a
name to the output exactly when it differs from every retained name. This produces the
last-occurrence order used by the existing lookup. One status bit records parse success.
-/

namespace OMA.S_opg_p_vs_np.CnfSat.DenseRenumbering

open Computability Function StateTransition Turing

/-- Concatenate the forward frames used by the existing dense-index lookup. -/
def dictionaryFrames (words : List Bits) : Bits := words.flatMap encodeBitsWithEnd

/-- A successful output has a leading one. A malformed formula emits a single zero. -/
def encodeDictionary : Option (List Bits) → Bits
  | none => [false]
  | some words => true :: dictionaryFrames words

private inductive Key
  | raw | pending | word | saved | scanned | out
  deriving DecidableEq

private instance : Fintype Key where
  elems := {.raw, .pending, .word, .saved, .scanned, .out}
  complete k := by cases k <;> simp

private inductive Label
  | scan (inClause : Bool)
  | readWord | trim | stash | dropWord | reject
  | next | loadWord | reverseWord | search | compare | skip | restoreWord
  | restoreTable (found : Bool)
  | clearWord | reverseNew | emitNew
  deriving DecidableEq

private instance : Fintype Label where
  elems := {.scan false, .scan true, .readWord, .trim, .stash, .dropWord, .reject, .next,
    .loadWord, .reverseWord, .search, .compare, .skip, .restoreWord, .restoreTable false,
    .restoreTable true, .clearWord, .reverseNew, .emitNew}
  complete l := by cases l <;> simp

private abbrev Stmt := TM2.Stmt (fun _ : Key => Bool) Label (Option Bool)

private def read (pop : Bool) (k : Key) (empty : Stmt) (bit : Bool → Stmt) : Stmt :=
  let next := .branch Option.isSome (.branch (fun s => s.getD false) (bit true) (bit false)) empty
  if pop then .pop k (fun _ x => x) next else .peek k (fun _ x => x) next

private def jump (l : Label) : Stmt := .load (fun _ => none) (.goto (fun _ => l))

private def put (k : Key) (b : Bool) (next : Stmt) : Stmt := .push k (fun _ => b) next

private def stop : Stmt := .load (fun _ => none) .halt

private def putFrameBit (k : Key) (b : Bool) (next : Stmt) : Stmt :=
  put k b (put k true next)

private def saveFrameBit (b : Bool) (next : Stmt) : Stmt :=
  put .scanned true (put .scanned b next)

/-- Extract canonical records, then compact them in reverse occurrence order. -/
private def program : Label → Stmt
  | .scan inClause =>
    read true .raw (jump (if inClause then .dropWord else .next)) fun marker =>
      if marker then read true .raw (jump .dropWord) fun _ => jump .readWord
      else jump (.scan false)
  | .readWord => read true .raw (jump .dropWord) fun marker =>
    if marker then read true .raw (jump .dropWord) fun b => put .word b (jump .readWord)
    else jump .trim
  | .trim => read false .word (put .pending false (jump .stash)) fun b =>
    if b then put .pending false (jump .stash)
    else .pop .word (fun _ _ => none) (jump .trim)
  | .stash => read true .word (jump (.scan true)) fun b => putFrameBit .pending b (jump .stash)
  | .dropWord => read true .word (jump .reject) fun _ => jump .dropWord
  | .reject => read true .pending (put .out false stop) fun _ => jump .reject
  | .next => read false .pending (put .out true stop) fun _ => jump .loadWord
  | .loadWord => read true .pending (jump .reverseWord) fun marker =>
    if marker then read true .pending (jump .reverseWord) fun b =>
      put .saved b (jump .loadWord)
    else jump .reverseWord
  | .reverseWord => read true .saved (jump .search) fun b => put .word b (jump .reverseWord)
  | .search => read false .out (jump (.restoreTable false)) fun _ => jump .compare
  | .compare => read true .out (jump (.restoreTable false)) fun marker =>
    if marker then read true .out (jump (.restoreTable false)) fun b =>
      saveFrameBit b (read false .word (jump .skip) fun q =>
        if q == b then .pop .word (fun _ _ => none) (put .saved b (jump .compare))
        else jump .skip)
    else put .scanned false
      (read false .word (jump (.restoreTable true)) fun _ => jump .restoreWord)
  | .skip => read true .out (jump (.restoreTable false)) fun marker =>
    if marker then read true .out (jump (.restoreTable false)) fun b =>
      saveFrameBit b (jump .skip)
    else put .scanned false (jump .restoreWord)
  | .restoreWord => read true .saved (jump .search) fun b => put .word b (jump .restoreWord)
  | .restoreTable found =>
    read true .scanned (jump (if found then .clearWord else .reverseNew)) fun b =>
      put .out b (jump (.restoreTable found))
  | .clearWord => read true .saved (jump .next) fun _ => jump .clearWord
  | .reverseNew => read true .word (put .out false (jump .emitNew)) fun b =>
    put .saved b (jump .reverseNew)
  | .emitNew => read true .saved (jump .next) fun b => putFrameBit .out b (jump .emitNew)

private abbrev machine : FinTM2 where
  K := Key
  k₀ := .raw
  k₁ := .out
  Γ _ := Bool
  Λ := Label
  main := .scan false
  σ := Option Bool
  initialState := none
  m := program

private def contents (r p w s v o : Bits) : Key → Bits
  | .raw => r
  | .pending => p
  | .word => w
  | .saved => s
  | .scanned => v
  | .out => o

private def cfg (l : Label) (r p w s v o : Bits) : machine.Cfg :=
  ⟨some l, none, contents r p w s v o⟩

@[simp] private theorem update_raw (x : Bits) :
    update (contents r p w s v o) .raw x = contents x p w s v o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_pending (x : Bits) :
    update (contents r p w s v o) .pending x = contents r x w s v o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_word (x : Bits) :
    update (contents r p w s v o) .word x = contents r p x s v o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_saved (x : Bits) :
    update (contents r p w s v o) .saved x = contents r p w x v o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_scanned (x : Bits) :
    update (contents r p w s v o) .scanned x = contents r p w s x o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_out (x : Bits) :
    update (contents r p w s v o) .out x = contents r p w s v x := by
  funext k; cases k <;> rfl

private theorem init_eq (r : Bits) : initList machine r = cfg (.scan false) r [] [] [] [] [] := by
  unfold initList cfg
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (o : Bits) :
    haltList machine o = ⟨none, none, contents [] [] [] [] [] o⟩ := by
  unfold haltList
  congr 1
  funext k
  cases k <;> rfl

private abbrev Run (a b : machine.Cfg) (n : ℕ) := EvalsToInTime machine.step a (some b) n

/-- Charge one transition before the rest of a run. -/
private def prepend {a b c : machine.Cfg} {n : ℕ} (h : machine.step a = some b)
    (run : Run b c n) : Run a c (n + 1) :=
  ⟨⟨run.steps + 1, by rw [iterate_succ_apply]; exact (congrArg _ h).trans run.evals_in_steps⟩,
    Nat.succ_le_succ run.steps_le_m⟩

/-- Relax the time bound of a run. -/
private def relax {a b : machine.Cfg} {n m : ℕ} (run : Run a b n) (h : n ≤ m) : Run a b m :=
  ⟨run.toEvalsTo, run.steps_le_m.trans h⟩

/-- Join two runs and charge their combined bound. -/
private def thenRun {a b c : machine.Cfg} {m n p : ℕ}
    (first : Run a b m) (second : Run b c n) (h : m + n ≤ p) : Run a c p :=
  relax (EvalsToInTime.trans _ _ _ _ _ _ first second) (by omega)

attribute [local simp] program cfg read jump put putFrameBit saveFrameBit stop

attribute [local simp] encodeBitsWithEnd FinTM2.step machine contents halt_eq

/-- The encoding uses two bits per payload bit and one terminator. -/
private theorem frame_length (w : Bits) : (encodeBitsWithEnd w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [encodeBitsWithEnd, List.length_cons]; omega

@[simp] private theorem frames_nil : dictionaryFrames [] = [] := rfl

@[simp] private theorem frames_cons (w : Bits) (ws : List Bits) :
    dictionaryFrames (w :: ws) = encodeBitsWithEnd w ++ dictionaryFrames ws := rfl

@[simp] private theorem frames_append (ws zs : List Bits) :
    dictionaryFrames (ws ++ zs) = dictionaryFrames ws ++ dictionaryFrames zs :=
  List.flatMap_append


/-- Moving a reversed payload to the pending stack leaves a forward frame. -/
private def stashRun (w tail p suffix : Bits) :
    Run (cfg .stash tail (encodeBitsWithEnd suffix ++ p) w [] [] [])
      (cfg (.scan true) tail (encodeBitsWithEnd (w.reverse ++ suffix) ++ p) [] [] [] [])
      (w.length + 1) := by
  induction w generalizing suffix with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      prepend (by simp; rfl) (EvalsToInTime.refl _ (cfg (.scan true) tail
        (encodeBitsWithEnd suffix ++ p) [] [] [] []))
  | cons b w ih =>
    have hs : machine.step (cfg .stash tail (encodeBitsWithEnd suffix ++ p)
        (b :: w) [] [] []) =
        some (cfg .stash tail (encodeBitsWithEnd (b :: suffix) ++ p) w [] [] []) := by
      cases b <;> (simp; rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using prepend hs (ih (b :: suffix))

/-- Appending a redundant high zero preserves the canonical word. -/
private theorem normalise_snoc_zero (w : Bits) :
    normalise (w ++ [false]) = normalise w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, normalise, ih]

/-- A word ending in one is already canonical. -/
private theorem normalise_snoc_one (w : Bits) :
    normalise (w ++ [true]) = w ++ [true] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.cons_append, normalise, ih]
    cases w <;> rfl

/-- The trimmer examines the high bits first and emits exactly the canonical name. -/
private def trimRun (w tail p : Bits) :
    Run (cfg .trim tail p w [] [] [])
      (cfg (.scan true) tail (encodeBitsWithEnd (normalise w.reverse) ++ p) [] [] [] [])
      (w.length + 2) := by
  induction w with
  | nil =>
    exact prepend (by simp; rfl) (stashRun [] tail p [])
  | cons b w ih =>
    cases b
    · simpa only [List.reverse_cons, normalise_snoc_zero, List.length_cons, Nat.add_right_comm]
        using prepend (a := cfg .trim tail p (false :: w) [] [] []) (by simp; rfl) ih
    · simp only [List.reverse_cons, normalise_snoc_one]
      have run := stashRun (true :: w) tail p []
      simp only [List.append_nil, List.reverse_cons] at run
      exact prepend (by simp; rfl) run

/-- Read a complete literal payload and prepend its canonical frame to the pending stack. -/
private def readComplete (w tail p prior : Bits) :
    Run (cfg .readWord (encodeBitsWithEnd w ++ tail) p prior [] [] [])
      (cfg (.scan true) tail
        (encodeBitsWithEnd (normalise (w.reverse ++ prior).reverse) ++ p) [] [] [] [])
      (2 * w.length + prior.length + 3) := by
  induction w generalizing prior with
  | nil =>
    have h : machine.step (cfg .readWord (encodeBitsWithEnd [] ++ tail) p prior [] [] []) =
        some (cfg .trim tail p prior [] [] []) := by (simp; rfl)
    simpa using prepend h (trimRun prior tail p)
  | cons b w ih =>
    have h : machine.step (cfg .readWord (encodeBitsWithEnd (b :: w) ++ tail) p prior [] [] []) =
        some (cfg .readWord (encodeBitsWithEnd w ++ tail) p (b :: prior) [] [] []) := by
      cases b <;> (simp; rfl)
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact relax (prepend h (ih (b :: prior))) (by simp only [List.length_cons]; omega)

/-- Read one complete literal, regardless of polarity or position in its clause. -/
private def literalRun (inClause : Bool) (l : BinaryLiteral) (tail p : Bits) :
    Run (cfg (.scan inClause) (encodeBinaryLiteral l ++ tail) p [] [] [] [])
      (cfg (.scan true) tail (encodeBitsWithEnd (normalise l.index) ++ p) [] [] [] [])
      (2 * l.index.length + 4) := by
  have h : machine.step (cfg (.scan inClause) (encodeBinaryLiteral l ++ tail) p [] [] [] []) =
      some (cfg .readWord (encodeBitsWithEnd l.index ++ tail) p [] [] [] []) := by
    cases l with | mk word sign => cases sign <;> simp only [encodeBinaryLiteral] <;> (simp; rfl)
  simpa using prepend h (readComplete l.index tail p [])

/-- Read a clause and return to the clause boundary. -/
private def clauseRun (inClause : Bool) (c : List BinaryLiteral) (tail p : Bits) :
    Run (cfg (.scan inClause) (c.flatMap encodeBinaryLiteral ++ false :: tail) p [] [] [] [])
      (cfg (.scan false) tail
        (dictionaryFrames (c.map fun l => normalise l.index).reverse ++ p) [] [] [] [])
      (2 * (c.flatMap encodeBinaryLiteral).length + 1) := by
  induction c generalizing inClause p with
  | nil =>
    simpa using prepend (a := cfg (.scan inClause) (false :: tail) p [] [] [] [])
      (by simp; rfl) (EvalsToInTime.refl _ (cfg (.scan false) tail p [] [] [] []))
  | cons l c ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.map_cons, List.reverse_cons,
      frames_append, frames_cons, frames_nil, List.append_nil]
    exact thenRun (literalRun inClause l (c.flatMap encodeBinaryLiteral ++ false :: tail) p)
      (ih true (encodeBitsWithEnd (normalise l.index) ++ p)) (by
        simp only [List.length_append, encodeBinaryLiteral, List.length_cons, frame_length]
        omega)

/-- At a successful EOF, pending holds every canonical name in reverse occurrence order. -/
private def extractRun (f : BinaryFormula) (p : Bits) :
    Run (cfg (.scan false) (encodeBinary f) p [] [] [] [])
      (cfg .next [] (dictionaryFrames (occurrences f).reverse ++ p) [] [] [] [])
      (2 * (encodeBinary f).length + 1) := by
  induction f generalizing p with
  | nil =>
    simpa [encodeBinary, occurrences] using
      prepend (a := cfg (.scan false) [] p [] [] [] []) (by simp; rfl)
        (EvalsToInTime.refl _ (cfg .next [] p [] [] [] []))
  | cons c f ih =>
    simp only [encodeBinary, occurrences, List.flatMap_cons, List.reverse_append, frames_append,
      List.append_assoc]
    exact thenRun (clauseRun false c (encodeBinary f) p)
      (ih (dictionaryFrames (c.map fun l => normalise l.index).reverse ++ p)) (by
        simp only [List.length_append, List.length_cons]; omega)

/-- On malformed input, remove all previously prepared frames and return the error bit. -/
private def rejectRun (p w : Bits) :
    Run (cfg .dropWord [] p w [] [] []) (haltList machine [false]) (p.length + w.length + 2) := by
  have drain : Run (cfg .reject [] p [] [] [] []) (haltList machine [false]) (p.length + 1) := by
    induction p with
    | nil => exact prepend (by simp; rfl) (EvalsToInTime.refl _ _)
    | cons b p ih =>
      exact prepend (by cases b <;> (simp; rfl)) ih
  induction w with
  | nil => simpa using prepend (a := cfg .dropWord [] p [] [] [] []) (by simp; rfl) drain
  | cons b w ih =>
    exact relax (prepend (by cases b <;> (simp; rfl)) ih)
      (by simp only [List.length_cons]; omega)

/-- A payload either has a whole first frame or runs out of raw bits and rejects. -/
private def classifyWord (r p w : Bits) :
    (Σ u : Bits, Σ tail : Bits, PLift (r = encodeBitsWithEnd u ++ tail)) ⊕
      Run (cfg .readWord r p w [] [] []) (haltList machine [false])
        (r.length + p.length + w.length + 3) := by
  match r with
  | [] =>
    exact .inr (relax
      (prepend (a := cfg .readWord [] p w [] [] []) (by simp; rfl) (rejectRun p w))
      (by simp))
  | false :: tail => exact .inl ⟨[], tail, ⟨rfl⟩⟩
  | [true] =>
    exact .inr (relax (prepend (a := cfg .readWord [true] p w [] [] []) (by simp; rfl)
      (rejectRun p w)) (by simp))
  | true :: b :: tail =>
    match classifyWord tail p (b :: w) with
    | .inl ⟨u, rest, ⟨h⟩⟩ =>
      exact .inl ⟨b :: u, rest, ⟨by simp only [h, encodeBitsWithEnd, List.cons_append]⟩⟩
    | .inr reject =>
      exact .inr (relax (prepend (by cases b <;> (simp; rfl)) reject) (by simp; omega))


/-- A canonical word has at most as many bits as its source word. -/
private theorem normalise_length_le (w : Bits) : (normalise w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases hw : normalise w with
    | nil => cases b <;> simp [normalise, hw]
    | cons c cs => simpa [normalise, hw] using Nat.succ_le_succ ih

/-- Every raw input either encodes a formula or drives the rejection path. -/
private def classifyFormula (r p : Bits) (acc : List BinaryLiteral) :
    (Σ f : BinaryFormula, PLift (acc.flatMap encodeBinaryLiteral ++ r = encodeBinary f)) ⊕
      Run (cfg (.scan (!acc.isEmpty)) r p [] [] [] []) (haltList machine [false])
        (2 * r.length + p.length + 4) := by
  match r with
  | [] =>
    cases acc with
    | nil => exact .inl ⟨[], ⟨rfl⟩⟩
    | cons l acc =>
      exact .inr (relax
        (prepend (a := cfg (.scan true) [] p [] [] [] []) (by simp; rfl) (rejectRun p []))
        (by simp))
  | false :: tail =>
    match classifyFormula tail p [] with
    | .inl ⟨f, ⟨h⟩⟩ =>
      change tail = encodeBinary f at h
      exact .inl ⟨acc :: f, ⟨by rw [encodeBinary, ← h]⟩⟩
    | .inr reject =>
      exact .inr (relax (prepend (by simp; rfl) reject) (by simp))
  | [true] =>
    exact .inr (relax
      (prepend (a := cfg (.scan (!acc.isEmpty)) [true] p [] [] [] []) (by simp; rfl)
        (rejectRun p [])) (by simp; omega))
  | true :: sign :: rest =>
    have hs : machine.step (cfg (.scan (!acc.isEmpty)) (true :: sign :: rest) p [] [] [] []) =
        some (cfg .readWord rest p [] [] [] []) := by cases sign <;> (simp; rfl)
    match classifyWord rest p [] with
    | .inr reject =>
      exact .inr (relax (prepend hs reject) (by simp; omega))
    | .inl ⟨w, tail, ⟨h⟩⟩ =>
      let l : BinaryLiteral := ⟨w, sign⟩
      have shorter : tail.length < (true :: sign :: rest).length := by
        simp only [h, List.length_cons, List.length_append, frame_length]; omega
      match classifyFormula tail (encodeBitsWithEnd (normalise w) ++ p) (acc ++ [l]) with
      | .inl ⟨f, ⟨hf⟩⟩ =>
        exact .inl ⟨f, ⟨by simpa only [List.flatMap_append, List.flatMap_singleton,
          List.append_assoc, encodeBinaryLiteral, l, List.cons_append, ← h] using hf⟩⟩
      | .inr reject =>
        have first := literalRun (!acc.isEmpty) l tail p
        simp only [l, encodeBinaryLiteral, List.cons_append, ← h] at first
        have opened : (!(acc ++ [l]).isEmpty) = true := by simp
        rw [opened] at reject
        exact .inr (thenRun first reject (by
          have hw := normalise_length_le w
          simp only [h, List.length_cons, List.length_append, frame_length]
          omega))
termination_by r.length

/-- Each word owns at least one bit of its framed stream. -/
private theorem words_length_le (ws : List Bits) : ws.length ≤ (dictionaryFrames ws).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [frames_cons, List.length_cons, List.length_append, frame_length]
    omega

/-- Canonicalising and discarding source metadata cannot increase the total bit count. -/
private theorem occurrences_length_le (f : BinaryFormula) :
    (dictionaryFrames (occurrences f)).length ≤ (encodeBinary f).length := by
  have clause (c : List BinaryLiteral) :
      (dictionaryFrames (c.map fun l => normalise l.index)).length ≤
        (c.flatMap encodeBinaryLiteral).length := by
    induction c with
    | nil => rfl
    | cons l c ih =>
      have hl := normalise_length_le l.index
      simp only [List.map_cons, frames_cons, List.flatMap_cons, List.length_append,
        encodeBinaryLiteral, List.length_cons, frame_length]
      omega
  induction f with
  | nil => rfl
  | cons c f ih =>
    have h := clause c
    simp only [occurrences, List.flatMap_cons, frames_append, List.length_append,
      encodeBinary, List.length_cons] at ih ⊢
    omega


/-- Read a candidate frame into the saved stack in reverse payload order. -/
private def loadRun (w p s o : Bits) :
    Run (cfg .loadWord [] (encodeBitsWithEnd w ++ p) [] s [] o)
      (cfg .reverseWord [] p [] (w.reverse ++ s) [] o) (w.length + 1) := by
  induction w generalizing s with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      prepend (a := cfg .loadWord [] (encodeBitsWithEnd [] ++ p) [] s [] o) (by simp; rfl)
        (EvalsToInTime.refl _ (cfg .reverseWord [] p [] s [] o))
  | cons b w ih =>
    have hs : machine.step (cfg .loadWord [] (encodeBitsWithEnd (b :: w) ++ p) [] s [] o) =
        some (cfg .loadWord [] (encodeBitsWithEnd w ++ p) [] (b :: s) [] o) := by
      cases b <;> (simp; rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using prepend hs (ih (b :: s))

/-- Put a saved prefix back in front of the candidate and resume the dictionary scan. -/
private def restoreWordRun (loading : Bool) (p w s v o : Bits) :
    Run (cfg (if loading then .reverseWord else .restoreWord) [] p w s v o)
      (cfg .search [] p (s.reverse ++ w) [] v o) (s.length + 1) := by
  induction s generalizing w with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      prepend (a := cfg (if loading then .reverseWord else .restoreWord) [] p w [] v o)
        (by cases loading <;> (simp; rfl)) (EvalsToInTime.refl _ (cfg .search [] p w [] v o))
  | cons b s ih =>
    have hs : machine.step
        (cfg (if loading then .reverseWord else .restoreWord) [] p w (b :: s) v o) =
        some (cfg (if loading then .reverseWord else .restoreWord) [] p (b :: w) s v o) := by
      cases loading <;> cases b <;> (simp; rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using prepend hs (ih (b :: w))

/-- The scanned stack stores the reverse of the consumed frame prefix. -/
private theorem scanned_cons (b : Bool) (w v : Bits) :
    (encodeBitsWithEnd (b :: w)).reverse ++ v =
      (encodeBitsWithEnd w).reverse ++ b :: true :: v := by
  simp [encodeBitsWithEnd, List.reverse_cons, List.append_assoc]

/-- After a mismatch, consume the rest of the frame while saving every table bit. -/
private def skipRun (w p q s v o : Bits) :
    Run (cfg .skip [] p q s v (encodeBitsWithEnd w ++ o))
      (cfg .restoreWord [] p q s ((encodeBitsWithEnd w).reverse ++ v) o)
      (w.length + 1) := by
  induction w generalizing v with
  | nil =>
    exact prepend (by simp; rfl)
      (EvalsToInTime.refl _ (cfg .restoreWord [] p q s (false :: v) o))
  | cons b w ih =>
    rw [scanned_cons]
    exact prepend (by cases b <;> (simp; rfl)) (ih (b :: true :: v))

/-- Compare one table entry, restoring the candidate on a mismatch. -/
private def compareRun (w p q s v o : Bits) :
    Run (cfg .compare [] p q s v (encodeBitsWithEnd w ++ o))
      (if q = w then cfg (.restoreTable true) [] p [] (w.reverse ++ s)
          ((encodeBitsWithEnd w).reverse ++ v) o
        else cfg .search [] p (s.reverse ++ q) [] ((encodeBitsWithEnd w).reverse ++ v) o)
      (2 * w.length + s.length + 2) := by
  induction w generalizing q s v with
  | nil =>
    cases q with
    | nil =>
      simp only [↓reduceIte, List.reverse_nil, List.nil_append]
      exact relax (prepend (by simp; rfl) (EvalsToInTime.refl _ _)) (by simp)
    | cons a q =>
      simp only [List.cons_ne_nil, ↓reduceIte]
      exact relax (prepend (by cases a <;> (simp; rfl))
        (restoreWordRun false p (a :: q) s (false :: v) o)) (by simp)
  | cons b w ih =>
    have miss (q : Bits) (h : q.head? ≠ some b) :
        Run (cfg .compare [] p q s v (encodeBitsWithEnd (b :: w) ++ o))
          (cfg .search [] p (s.reverse ++ q) [] ((encodeBitsWithEnd (b :: w)).reverse ++ v) o)
          (2 * (b :: w).length + s.length + 2) := by
      have hs : machine.step (cfg .compare [] p q s v (encodeBitsWithEnd (b :: w) ++ o)) =
          some (cfg .skip [] p q s (b :: true :: v) (encodeBitsWithEnd w ++ o)) := by
        cases q with
        | nil => cases b <;> (simp; rfl)
        | cons a q =>
          cases a <;> cases b <;> simp_all <;> rfl
      rw [scanned_cons]
      exact thenRun (prepend hs (skipRun w p q s (b :: true :: v) o))
        (restoreWordRun false p q s _ o) (by simp only [List.length_cons]; omega)
    cases q with
    | nil => simpa using miss [] (by simp)
    | cons a q =>
      by_cases h : a = b
      · subst a
        have hs : machine.step (cfg .compare [] p (b :: q) s v (encodeBitsWithEnd (b :: w) ++ o)) =
            some (cfg .compare [] p q (b :: s) (b :: true :: v) (encodeBitsWithEnd w ++ o)) := by
          cases b <;> (simp; rfl)
        have run := prepend hs (ih q (b :: s) (b :: true :: v))
        simp only [List.cons.injEq, true_and, scanned_cons]
        by_cases he : q = w <;>
          simp only [he, ↓reduceIte, List.reverse_cons, List.append_assoc,
            List.singleton_append] at run ⊢ <;>
          exact relax run (by simp only [List.length_cons]; omega)
      · simpa [List.cons.injEq, h] using miss (a :: q) (by simpa using h)

/-- Put the consumed dictionary prefix back on the output stack. -/
private def restoreTableRun (found : Bool) (p q s v o : Bits) :
    Run (cfg (.restoreTable found) [] p q s v o)
      (cfg (if found then .clearWord else .reverseNew) [] p q s [] (v.reverse ++ o))
      (v.length + 1) := by
  induction v generalizing o with
  | nil =>
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      prepend (a := cfg (.restoreTable found) [] p q s [] o) (by simp; rfl)
        (EvalsToInTime.refl _ (cfg (if found then .clearWord else .reverseNew) [] p q s [] o))
  | cons b v ih =>
    have hs : machine.step (cfg (.restoreTable found) [] p q s (b :: v) o) =
        some (cfg (.restoreTable found) [] p q s v (b :: o)) := by cases b <;> (simp; rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using prepend hs (ih (b :: o))

/-- Search the remaining entries and restore the entire original dictionary. -/
private def findRun (table : List Bits) (p q v : Bits) :
    Run (cfg .search [] p q [] v (dictionaryFrames table))
      (if q ∈ table then cfg .clearWord [] p [] q.reverse [] (v.reverse ++ dictionaryFrames table)
        else cfg .reverseNew [] p q [] [] (v.reverse ++ dictionaryFrames table))
      (4 * (dictionaryFrames table).length + v.length + 2) := by
  induction table generalizing v with
  | nil =>
    simp only [frames_nil, List.not_mem_nil, ↓reduceIte, List.length_nil, Nat.mul_zero,
      Nat.zero_add]
    exact prepend (by simp; rfl) (restoreTableRun false p q [] v [])
  | cons w table ih =>
    let tail := dictionaryFrames table
    let scanned := (encodeBitsWithEnd w).reverse ++ v
    have hs : machine.step (cfg .search [] p q [] v (encodeBitsWithEnd w ++ tail)) =
        some (cfg .compare [] p q [] v (encodeBitsWithEnd w ++ tail)) := by
      cases w <;> (simp; rfl)
    have start := prepend hs (compareRun w p q [] v tail)
    have restored : scanned.reverse ++ tail = v.reverse ++ dictionaryFrames (w :: table) := by
      simp [scanned, tail, List.reverse_append, List.append_assoc]
    have size : scanned.length = (encodeBitsWithEnd w).length + v.length := by simp [scanned]
    by_cases h : q = w
    · subst q
      simp only [↓reduceIte, List.append_nil] at start
      simpa only [List.mem_cons_self, ↓reduceIte, restored, frames_cons, tail] using
        (thenRun (p := 4 * (dictionaryFrames (w :: table)).length + v.length + 2)
          start (restoreTableRun true p [] w.reverse scanned tail) (by
            simp only [size, List.length_nil, frames_cons, List.length_append, frame_length]
            dsimp [tail]
            omega))
    · simp only [h, ↓reduceIte, List.reverse_nil, List.nil_append] at start
      simp only [List.mem_cons, h, false_or]
      have rest := ih scanned
      rw [restored] at rest
      exact thenRun start rest (by
        simp only [size, List.length_nil, frames_cons, List.length_append, frame_length]
        omega)


/-- A duplicate can be dropped because its frame is already in the restored dictionary. -/
private def clearWordRun (p s o : Bits) :
    Run (cfg .clearWord [] p [] s [] o) (cfg .next [] p [] [] [] o) (s.length + 1) := by
  induction s with
  | nil => exact prepend (by simp; rfl) (EvalsToInTime.refl _ _)
  | cons b s ih => exact prepend (by cases b <;> (simp; rfl)) ih

/-- Prepend a forward frame by moving its reversed payload onto the output. -/
private def emitRun (w p o suffix : Bits) :
    Run (cfg .emitNew [] p [] w [] (encodeBitsWithEnd suffix ++ o))
      (cfg .next [] p [] [] [] (encodeBitsWithEnd (w.reverse ++ suffix) ++ o))
      (w.length + 1) := by
  induction w generalizing suffix with
  | nil =>
    have last := EvalsToInTime.refl machine.step
      (cfg .next [] p [] [] [] (encodeBitsWithEnd suffix ++ o))
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add] using
      prepend (a := cfg .emitNew [] p [] [] [] (encodeBitsWithEnd suffix ++ o))
        (by simp; rfl) last
  | cons b w ih =>
    have hs : machine.step (cfg .emitNew [] p [] (b :: w) [] (encodeBitsWithEnd suffix ++ o)) =
        some (cfg .emitNew [] p [] w [] (encodeBitsWithEnd (b :: suffix) ++ o)) := by
      cases b <;> (simp; rfl)
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      using prepend hs (ih (b :: suffix))

/-- Reverse a new candidate so that it can be pushed in front of the dictionary. -/
private def insertRun (w p s o : Bits) :
    Run (cfg .reverseNew [] p w s [] o)
      (cfg .next [] p [] [] [] (encodeBitsWithEnd (s.reverse ++ w) ++ o))
      (2 * w.length + s.length + 2) := by
  induction w generalizing s with
  | nil =>
    have h : machine.step (cfg .reverseNew [] p [] s [] o) =
        some (cfg .emitNew [] p [] s [] (encodeBitsWithEnd [] ++ o)) := by (simp; rfl)
    simpa using prepend h (emitRun s p o [])
  | cons b w ih =>
    have h : machine.step (cfg .reverseNew [] p (b :: w) s [] o) =
        some (cfg .reverseNew [] p w (b :: s) [] o) := by cases b <;> (simp; rfl)
    simp only [List.length_cons]
    have run := prepend h (ih (b :: s))
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at run
    exact relax run (by simp only [List.length_cons]; omega)

/-- Pop one pending record and retain it precisely when it is absent from the dictionary. -/
private def compactOne (w p : Bits) (table : List Bits) :
    Run (cfg .next [] (encodeBitsWithEnd w ++ p) [] [] [] (dictionaryFrames table))
      (cfg .next [] p [] [] []
        (dictionaryFrames (if w ∈ table then table else w :: table)))
      (4 * (dictionaryFrames table).length + 4 * w.length + 7) := by
  let o := dictionaryFrames table
  have hs : machine.step (cfg .next [] (encodeBitsWithEnd w ++ p) [] [] [] o) =
      some (cfg .loadWord [] (encodeBitsWithEnd w ++ p) [] [] [] o) := by cases w <;> (simp; rfl)
  have launch := restoreWordRun true p [] w.reverse [] o
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at launch
  have load := prepend hs (loadRun w p [] o)
  simp only [List.append_nil] at load
  have start := thenRun load launch (p := 2 * w.length + 3) (by omega)
  have find := findRun table p w []
  simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at find
  by_cases hm : w ∈ table
  · simp only [hm, ↓reduceIte] at find ⊢
    exact thenRun (thenRun start find (p := 4 * o.length + 2 * w.length + 5)
      (by dsimp only [o]; omega))
      (clearWordRun p w.reverse o) (by simp only [List.length_reverse]; dsimp [o]; omega)
  · simp only [hm, ↓reduceIte, frames_cons]
    simp only [hm, ↓reduceIte] at find
    have put := insertRun w p [] o
    simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at put
    exact thenRun (thenRun start find (p := 4 * o.length + 2 * w.length + 5)
      (by dsimp only [o]; omega))
      put (by dsimp [o]; omega)

/-- The retained frame stream is a sublist of the occurrence frame stream. -/
private theorem dedup_frames_length_le (ws : List Bits) :
    (dictionaryFrames ws.dedup).length ≤ (dictionaryFrames ws).length :=
  ((List.dedup_sublist ws).flatMap encodeBitsWithEnd).length_le

/-- Each compaction round removes one pending word and preserves last-occurrence order. -/
private def compactRun (ws done : List Bits) (n : ℕ)
    (budget : (dictionaryFrames (ws.reverse ++ done)).length ≤ n) :
    Run (cfg .next [] (dictionaryFrames ws) [] [] [] (dictionaryFrames done.dedup))
      (haltList machine (encodeDictionary (some (ws.reverse ++ done).dedup)))
      (ws.length * (4 * n + 7) + 1) := by
  induction ws generalizing done with
  | nil =>
    simp only [frames_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul,
      Nat.zero_add, encodeDictionary]
    exact prepend (by simp; rfl) (EvalsToInTime.refl _ _)
  | cons w ws ih =>
    have nextOrder : (w :: ws).reverse ++ done = ws.reverse ++ w :: done := by
      simp [List.reverse_cons, List.append_assoc]
    rw [nextOrder] at budget ⊢
    have hbudget : (dictionaryFrames done.dedup).length + w.length ≤ n := by
      have hdone := dedup_frames_length_le done
      simp only [frames_append, frames_cons, List.length_append, frame_length] at budget
      omega
    have hkeep : (if w ∈ done.dedup then done.dedup else w :: done.dedup) =
        (w :: done).dedup := by
      split
      · exact (List.dedup_cons_of_mem' ‹_›).symm
      · exact (List.dedup_cons_of_notMem' ‹_›).symm
    have step := compactOne w (dictionaryFrames ws) done.dedup
    rw [hkeep] at step
    simpa only [frames_cons] using
      thenRun step (ih (w :: done) budget) (p := (w :: ws).length * (4 * n + 7) + 1) (by
        simp only [List.length_cons, Nat.succ_mul]
        omega)

/-- Build the exact dense dictionary on valid input and emit the error bit otherwise. -/
private def constructionRun (r : Bits) :
    Run (initList machine r) (haltList machine (encodeDictionary ((parse r).map dictionary)))
      (4 * r.length ^ 2 + 9 * r.length + 4) := by
  rw [init_eq]
  cases h : parse r with
  | none =>
    cases classifyFormula r [] [] with
    | inl enc =>
      obtain ⟨f, ⟨he⟩⟩ := enc
      change r = encodeBinary f at he
      simp [he] at h
    | inr reject =>
      dsimp [encodeDictionary] at reject ⊢
      exact relax reject (by omega)
  | some f =>
    have he := parse_eq_some_iff.mp h
    subst r
    let n := (encodeBinary f).length
    have hf := occurrences_length_le f
    have hc : (occurrences f).reverse.length ≤ n := by
      rw [List.length_reverse]
      exact (words_length_le _).trans hf
    have start := extractRun f []
    simp only [List.append_nil] at start
    have finish := compactRun (occurrences f).reverse [] n (by simpa using hf)
    simp only [List.dedup_nil, frames_nil, List.reverse_reverse, List.append_nil] at finish
    change Run _ (haltList machine (encodeDictionary (some (occurrences f).dedup))) _
    exact thenRun start finish (by
      change 2 * n + 1 + ((occurrences f).reverse.length * (4 * n + 7) + 1) ≤
        4 * n ^ 2 + 9 * n + 4
      have hm := Nat.mul_le_mul_right (4 * n + 7) hc
      calc
        _ ≤ 2 * n + 1 + (n * (4 * n + 7) + 1) := by omega
        _ ≤ 4 * n ^ 2 + 9 * n + 4 := by
          have hsum : n * (4 * n + 7) = 4 * n ^ 2 + 7 * n := by ring
          rw [hsum]
          omega)

/-- A concrete TM2 builds the dictionary from raw binary CNF in quadratic time. -/
noncomputable def dictionaryConstructionMachine :
    TM2ComputableInPolyTime (id : Bits → Bits) encodeDictionary
      (fun r => (parse r).map dictionary) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 4 * Polynomial.X ^ 2 + 9 * Polynomial.X + 4
  outputsFun r := by
    change Run (initList machine (List.map id r))
      (haltList machine (List.map id (encodeDictionary ((parse r).map dictionary)))) _
    simpa only [List.map_id, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat] using constructionRun r

/-- The checked run uses at most this many steps for any raw bit string. -/
theorem dictionaryConstructionMachine_steps_le (r : Bits) :
    (dictionaryConstructionMachine.outputsFun r).steps ≤ 4 * r.length ^ 2 + 9 * r.length + 4 := by
  have h := (dictionaryConstructionMachine.outputsFun r).steps_le_m
  change _ ≤ (4 * Polynomial.X ^ 2 + 9 * Polynomial.X + 4 : Polynomial ℕ).eval r.length at h
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat] using h

/-- Use the completed dictionary as the suffix of the existing lookup's prepared input. -/
theorem dictionaryConstruction_lookup (f : BinaryFormula) (q : Bits) :
    encodeBitsWithEnd q.reverse ++ (encodeDictionary (some (dictionary f))).tail =
      encodeLookup (q, dictionary f) := rfl

/-- The lookup-compatible payload is no larger than the raw CNF. -/
theorem dictionaryConstruction_payload_length_le (r : Bits) :
    (encodeDictionary ((parse r).map dictionary)).tail.length ≤ r.length := by
  cases h : parse r with
  | none => simp [encodeDictionary]
  | some f =>
    rw [← parse_eq_some_iff.mp h]
    simpa only [Option.map_some, encodeDictionary, List.tail_cons, dictionary]
      using (dedup_frames_length_le (occurrences f)).trans (occurrences_length_le f)

#print axioms dictionaryConstructionMachine
#print axioms dictionaryConstructionMachine_steps_le
#print axioms dictionaryConstruction_lookup
#print axioms dictionaryConstruction_payload_length_le

end OMA.S_opg_p_vs_np.CnfSat.DenseRenumbering
