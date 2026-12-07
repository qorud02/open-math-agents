import CnfSat

/-!
# A unary-index reduction from CNF to clauses of width at most three

AI agents by Baris Ari

Split a clause with at least three literals into `[a, b, z]` and the residual
clause `¬z :: rest`. Each split consumes one fresh index and shortens the
residual clause by one. Splitting also at width three lets a streaming
implementation start a split as soon as it reads a third literal marker.
-/

namespace OMA.S_opg_p_vs_np.CnfSat.To3Cnf

/-- The number of fresh variables used to split a clause. -/
def splits (c : List Literal) : ℕ := c.length - 2

/-- The positive or negative literal for a newly allocated variable. -/
def fresh (n : ℕ) (sign : Bool) : Literal := ⟨n, sign⟩

/-- Replace a clause by an equisatisfiable chain of clauses. -/
def gadget (n : ℕ) (c : List Literal) : Formula :=
  match c with
  | a :: b :: d :: rest =>
    [a, b, fresh n true] :: gadget (n + 1) (fresh n false :: d :: rest)
  | [] | [_] | [_, _] => [c]
termination_by c.length

/-- Allocate disjoint consecutive ranges of auxiliary indices for successive clauses. -/
def reduceFrom (n : ℕ) : Formula → Formula
  | [] => []
  | c :: f => gadget n c ++ reduceFrom (n + splits c) f

/-- The input bit count is greater than every original variable index. -/
def reduce (f : Formula) : Formula := reduceFrom (encodeFormula f).length f

/-- Every clause in the formula has width at most three. -/
def WidthThree (f : Formula) : Prop := ∀ c ∈ f, c.length ≤ 3

/-- All variables in the formula lie strictly below a cutoff. -/
def Below (n : ℕ) (f : Formula) : Prop := ∀ c ∈ f, ∀ l ∈ c, l.index < n

/-- An assignment satisfies a clause if at least one literal is true. -/
def HoldsClause (v : ℕ → Bool) (c : List Literal) : Prop :=
  ∃ l ∈ c, v l.index = l.polarity

/-- An assignment satisfies the formula if it satisfies each clause. -/
def Holds (v : ℕ → Bool) (f : Formula) : Prop := ∀ c ∈ f, HoldsClause v c

@[simp] private theorem holdsClause_cons (v : ℕ → Bool) (l : Literal) (c : List Literal) :
    HoldsClause v (l :: c) ↔ v l.index = l.polarity ∨ HoldsClause v c := by
  simp [HoldsClause, or_and_right, exists_or]

@[simp] private theorem holdsClause_nil (v : ℕ → Bool) : ¬ HoldsClause v [] := by
  simp [HoldsClause]

@[simp] private theorem holds_cons (v : ℕ → Bool) (c : List Literal) (f : Formula) :
    Holds v (c :: f) ↔ HoldsClause v c ∧ Holds v f := by
  simp [Holds]

@[simp] private theorem holds_append (v : ℕ → Bool) (f g : Formula) :
    Holds v (f ++ g) ↔ Holds v f ∧ Holds v g := by
  simp [Holds, or_imp, forall_and]

/-- Two assignments agreeing below the cutoff satisfy the same bounded formulae. -/
theorem holds_congr {v w : ℕ → Bool} {f : Formula} {n : ℕ}
    (h : Below n f) (hw : ∀ i < n, w i = v i) : Holds w f ↔ Holds v f := by
  constructor
  · intro hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, (hw _ (h c hc l hl)).symm.trans hv⟩
  · intro hs c hc
    obtain ⟨l, hl, hv⟩ := hs c hc
    exact ⟨l, hl, (hw _ (h c hc l hl)).trans hv⟩

/-- A gadget increases the index cutoff by at most the number of splits. -/
theorem gadget_below (n : ℕ) (c : List Literal) (hc : Below n [c]) :
    Below (n + splits c) (gadget n c) := by
  induction n, c using gadget.induct with
  | case1 n a b d rest ih =>
    have htail : Below (n + 1) [fresh n false :: d :: rest] := by
      simp only [Below, List.mem_singleton, forall_eq, List.forall_mem_cons, fresh] at *
      exact ⟨Nat.lt_succ_self n, Nat.lt_succ_of_lt hc.2.2.1,
        fun l hl => Nat.lt_succ_of_lt (hc.2.2.2 l hl)⟩
    have heq : n + 1 + splits (fresh n false :: d :: rest) =
        n + splits (a :: b :: d :: rest) := by simp [splits]; omega
    intro cl hcl
    rw [gadget] at hcl
    rcases List.mem_cons.mp hcl with rfl | hcl
    · simp only [Below, List.mem_singleton, forall_eq, List.forall_mem_cons] at hc
      simp [fresh, splits, show a.index < n + (rest.length + 1) by omega,
        show b.index < n + (rest.length + 1) by omega]
    · rw [← heq]
      exact ih htail cl hcl
  | case2 n => simpa [gadget, splits] using hc
  | case3 n a => simpa [gadget, splits] using hc
  | case4 n a b => simpa [gadget, splits] using hc

/-- Each gadget produces only clauses of width at most three. -/
theorem gadget_width (n : ℕ) (c : List Literal) : WidthThree (gadget n c) := by
  induction n, c using gadget.induct with
  | case1 n a b d rest ih => simpa [gadget, WidthThree] using ih
  | case2 n => simp [gadget, WidthThree]
  | case3 n a => simp [gadget, WidthThree]
  | case4 n a b => simp [gadget, WidthThree]

/-- Any satisfying assignment of the gadget satisfies the original clause. -/
theorem gadget_reflect (n : ℕ) (c : List Literal) (v : ℕ → Bool)
    (hv : Holds v (gadget n c)) : HoldsClause v c := by
  induction n, c using gadget.induct with
  | case1 n a b d rest ih =>
    rw [gadget, holds_cons] at hv
    have ht := ih hv.2
    have hh := hv.1
    -- The positive and negative occurrences cannot both satisfy their clauses.
    simp only [holdsClause_cons, fresh, holdsClause_nil, or_false] at hh ht ⊢
    cases h : v n <;> simp [h] at hh ht <;> tauto
  | case2 n => exact hv [] (by simp [gadget])
  | case3 n a => exact hv [a] (by simp [gadget])
  | case4 n a b => exact hv [a, b] (by simp [gadget])

/-- A satisfying assignment extends to the gadget while preserving all lower indices. -/
theorem gadget_extend (n : ℕ) (c : List Literal) (v : ℕ → Bool)
    (hc : Below n [c]) (hv : HoldsClause v c) :
    ∃ w, (∀ i < n, w i = v i) ∧ Holds w (gadget n c) := by
  induction n, c using gadget.induct generalizing v with
  | case1 n a b d rest ih =>
    have hc' := hc (a :: b :: d :: rest) List.mem_cons_self
    have hrest : ∀ l ∈ d :: rest, l.index < n := fun l hl => hc' l (by simp [hl])
    have ha := hc' a (by simp)
    have hb := hc' b (by simp)
    let u : ℕ → Bool := Function.update v n (!(v a.index == a.polarity ||
      v b.index == b.polarity))
    have hu i (hi : i < n) : u i = v i := Function.update_of_ne hi.ne ..
    have hun : u n = !(v a.index == a.polarity || v b.index == b.polarity) :=
      Function.update_self ..
    have hbounded : Below (n + 1) [fresh n false :: d :: rest] := by
      simp only [Below, List.mem_singleton, forall_eq, List.forall_mem_cons, fresh]
      exact ⟨Nat.lt_succ_self n, Nat.lt_succ_of_lt (hrest d List.mem_cons_self),
        fun l hl => Nat.lt_succ_of_lt (hrest l (List.mem_cons_of_mem _ hl))⟩
    have huRest : HoldsClause u (d :: rest) ↔ HoldsClause v (d :: rest) := by
      simpa [Holds] using holds_congr (f := [d :: rest])
        (fun c h => List.mem_singleton.mp h ▸ hrest) hu
    have htail : HoldsClause u (fresh n false :: d :: rest) := by
      simp only [holdsClause_cons, fresh, hun, huRest, Bool.not_eq_false', Bool.or_eq_true,
        beq_iff_eq]
      simpa only [holdsClause_cons, or_assoc] using hv
    obtain ⟨w, hw, hwSat⟩ := ih u hbounded htail
    refine ⟨w, fun i hi => (hw i (by omega)).trans (hu i hi), ?_⟩
    rw [gadget, holds_cons]
    refine ⟨?_, hwSat⟩
    simp only [holdsClause_cons, fresh, holdsClause_nil, or_false]
    rw [hw _ (by omega : a.index < n + 1), hw _ (by omega : b.index < n + 1),
      hw _ (by omega : n < n + 1), hu _ ha, hu _ hb, hun]
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    tauto
  | case2 n => exact False.elim (holdsClause_nil v hv)
  | case3 n a => exact ⟨v, fun _ _ => rfl, by simpa [gadget, Holds] using hv⟩
  | case4 n a b => exact ⟨v, fun _ _ => rfl, by simpa [gadget, Holds] using hv⟩

/-- The final result has width at most three for any choice of starting index. -/
theorem reduceFrom_width (n : ℕ) (f : Formula) : WidthThree (reduceFrom n f) := by
  induction f generalizing n with
  | nil => simp [reduceFrom, WidthThree]
  | cons c f ih =>
    intro d hd
    rw [reduceFrom, List.mem_append] at hd
    exact hd.elim (gadget_width n c d) (ih (n + splits c) d)

/-- The same satisfying assignment works when read back on the input formula. -/
theorem reduceFrom_reflect (n : ℕ) (f : Formula) (v : ℕ → Bool)
    (hv : Holds v (reduceFrom n f)) : Holds v f := by
  induction f generalizing n with
  | nil => simp [Holds]
  | cons c f ih =>
    rw [reduceFrom, holds_append] at hv
    exact (holds_cons ..).2 ⟨gadget_reflect n c v hv.1, ih _ hv.2⟩

/-- Extend each clause's assignment in turn, preserving all earlier clauses. -/
theorem reduceFrom_extend (n : ℕ) (f : Formula) (v : ℕ → Bool)
    (hf : Below n f) (hv : Holds v f) :
    ∃ w, (∀ i < n, w i = v i) ∧ Holds w (reduceFrom n f) := by
  induction f generalizing n v with
  | nil => exact ⟨v, fun _ _ => rfl, by simp [reduceFrom, Holds]⟩
  | cons c f ih =>
    have hc : Below n [c] := fun d hd => hf d (by simp [List.mem_singleton.mp hd])
    obtain ⟨u, hu, huGadget⟩ := gadget_extend n c v hc ((holds_cons ..).1 hv).1
    have hf' : Below n f := fun d hd => hf d (List.mem_cons_of_mem _ hd)
    have huTail := (holds_congr hf' hu).2 ((holds_cons ..).1 hv).2
    obtain ⟨w, hw, hwSat⟩ := ih (n + splits c) u
      (fun d hd l hl => (hf' d hd l hl).trans_le (Nat.le_add_right ..)) huTail
    refine ⟨w, fun i hi => (hw i (by omega)).trans (hu i hi), ?_⟩
    rw [reduceFrom, holds_append]
    exact ⟨(holds_congr (gadget_below n c hc) hw).2 huGadget, hwSat⟩

/-- The output formula uses only clauses of width at most three. -/
theorem reduce_width (f : Formula) : WidthThree (reduce f) :=
  reduceFrom_width _ _

/-- The assignment on every original variable is unchanged by extension. -/
theorem reduce_extend (f : Formula) (v : ℕ → Bool) (hv : Holds v f) :
    ∃ w, (∀ i < (encodeFormula f).length, w i = v i) ∧ Holds w (reduce f) :=
  reduceFrom_extend _ f v (fun _ hc _ hl => index_lt_encoded_length hc hl) hv

/-- Satisfiability is preserved and reflected by the reduction. -/
theorem reduce_satisfiable (f : Formula) : Satisfiable (reduce f) ↔ Satisfiable f := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, reduceFrom_reflect _ _ v hv⟩
  · rintro ⟨v, hv⟩
    obtain ⟨w, _, hw⟩ := reduce_extend f v hv
    exact ⟨w, hw⟩

/-- The total number of fresh variables allocated by a formula. -/
def totalSplits : Formula → ℕ
  | [] => 0
  | c :: f => splits c + totalSplits f

/-- Count one token for each literal and one for each clause boundary. -/
def tokens : Formula → ℕ
  | [] => 0
  | c :: f => c.length + 1 + tokens f

@[simp] private theorem tokens_append (f g : Formula) :
    tokens (f ++ g) = tokens f + tokens g := by
  induction f with
  | nil => simp [tokens]
  | cons c f ih => simp [tokens, ih, Nat.add_assoc]

/-- Each split adds two literal tokens and one clause boundary. -/
theorem gadget_tokens (n : ℕ) (c : List Literal) :
    tokens (gadget n c) = c.length + 1 + 3 * splits c := by
  induction n, c using gadget.induct with
  | case1 n a b d rest ih =>
    rw [gadget, tokens, ih]
    simp [splits]
    omega
  | case2 n => simp [gadget, tokens, splits]
  | case3 n a => simp [gadget, tokens, splits]
  | case4 n a b => simp [gadget, tokens, splits]

/-- Fresh indices occupy a single interval starting at the initial cutoff. -/
theorem reduceFrom_below (n : ℕ) (f : Formula) (hf : Below n f) :
    Below (n + totalSplits f) (reduceFrom n f) := by
  induction f generalizing n with
  | nil => simp [reduceFrom, Below]
  | cons c f ih =>
    have hc : Below n [c] := fun d hd => hf d (by simp [List.mem_singleton.mp hd])
    have htail : Below (n + splits c) f :=
      fun d hd l hl => (hf d (List.mem_cons_of_mem _ hd) l hl).trans_le (Nat.le_add_right ..)
    intro d hd l hl
    rw [reduceFrom, List.mem_append] at hd
    rcases hd with hd | hd
    · exact (gadget_below n c hc d hd l hl).trans_le (by simp [totalSplits])
    · simpa [totalSplits, Nat.add_assoc] using ih _ htail d hd l hl

/-- All auxiliary variables in the output are below the upper end of their interval. -/
theorem reduce_below (f : Formula) :
    Below ((encodeFormula f).length + totalSplits f) (reduce f) :=
  reduceFrom_below _ f fun _ hc _ hl => index_lt_encoded_length hc hl

/-- The number of output tokens is exact, regardless of the starting index. -/
theorem reduceFrom_tokens (n : ℕ) (f : Formula) :
    tokens (reduceFrom n f) = tokens f + 3 * totalSplits f := by
  induction f generalizing n with
  | nil => simp [reduceFrom, tokens, totalSplits]
  | cons c f ih =>
    simp only [reduceFrom, tokens_append, gadget_tokens, ih, tokens, totalSplits]
    omega

/-- There are at most as many splits as input tokens. -/
theorem totalSplits_le_tokens (f : Formula) : totalSplits f ≤ tokens f := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [totalSplits, tokens, splits]; omega

/-- Each literal uses two header bits, its unary index, and one terminating bit. -/
@[simp] theorem literal_length (l : Literal) : (encodeLiteral l).length = l.index + 3 := by
  simp [encodeLiteral, encodeIndex]

/-- Every input token occupies at least one bit. -/
theorem tokens_le_encoded (f : Formula) : tokens f ≤ (encodeFormula f).length := by
  have h (c : List Literal) : c.length ≤ (c.flatMap encodeLiteral).length := by
    induction c with
    | nil => rfl
    | cons l c ih => simp; omega
  induction f with
  | nil => rfl
  | cons c f ih => simp [tokens, encodeFormula]; have := h c; omega

/-- A uniform upper bound on indices bounds the bit cost of each token. -/
theorem encoded_le_of_below (b : ℕ) (f : Formula) (hf : Below b f) :
    (encodeFormula f).length ≤ (b + 3) * tokens f := by
  have h (c : List Literal) (hc : ∀ l ∈ c, l.index < b) :
      (c.flatMap encodeLiteral).length ≤ (b + 3) * c.length := by
    induction c with
    | nil => simp
    | cons l c ih =>
      have hl := hc l List.mem_cons_self
      have ht := ih fun x hx => hc x (List.mem_cons_of_mem _ hx)
      simp only [List.flatMap_cons, List.length_append, literal_length, List.length_cons,
        Nat.mul_succ]
      omega
  induction f with
  | nil => simp [tokens, encodeFormula]
  | cons c f ih =>
    have hc := h c (hf c List.mem_cons_self)
    have ht := ih fun d hd => hf d (List.mem_cons_of_mem _ hd)
    simp only [tokens, encodeFormula, List.length_append, List.length_cons, Nat.mul_add,
      Nat.mul_one]
    omega

/-- The input length charges for each occurrence of every unary auxiliary name. -/
theorem encoded_reduce_le (f : Formula) :
    let N := (encodeFormula f).length
    (encodeFormula (reduce f)).length ≤ 8 * N ^ 2 + 12 * N := by
  dsimp only
  let N := (encodeFormula f).length
  have htok : tokens f ≤ N := tokens_le_encoded f
  have hs : totalSplits f ≤ N := (totalSplits_le_tokens f).trans htok
  have hout : tokens (reduce f) ≤ 4 * N := by
    rw [reduce, reduceFrom_tokens]
    omega
  calc
    _ ≤ (N + totalSplits f + 3) * tokens (reduce f) :=
      encoded_le_of_below _ _ (reduce_below f)
    _ ≤ (2 * N + 3) * (4 * N) := Nat.mul_le_mul (by omega) hout
    _ = 8 * N ^ 2 + 12 * N := by ring

#print axioms gadget_extend
#print axioms gadget_reflect
#print axioms reduce_width
#print axioms reduce_extend
#print axioms reduce_satisfiable
#print axioms reduce_below
#print axioms reduceFrom_tokens
#print axioms encoded_reduce_le

end OMA.S_opg_p_vs_np.CnfSat.To3Cnf
