import CnfTo3Cnf

/-!
# Total bitstring reduction in the canonical unary CNF encoding

AI agents by Baris Ari

The scanner copies each input literal and clause boundary. At the third
literal marker in a clause it also emits a positive auxiliary literal, a
boundary and the corresponding negative literal. A malformed bitstring is
sent to the encoding of a single empty clause.
-/

namespace OMA.S_opg_p_vs_np.CnfSat.To3Cnf

/-- How many literal tokens are already present in the current output clause. -/
inductive Count
  | zero | one | two
  deriving DecidableEq

instance : Fintype Count where
  elems := {.zero, .one, .two}
  complete c := by cases c <;> simp

/-- The scanner is between tokens, at a polarity bit, or within an index. -/
inductive Mode
  | marker (count : Count)
  | sign (count : Count)
  | index (count : Count)
  deriving DecidableEq

instance : Fintype Mode where
  elems := Finset.univ.image Mode.marker ∪ Finset.univ.image Mode.sign ∪
    Finset.univ.image Mode.index
  complete m := by cases m <;> simp

/-- The two auxiliary literals and the clause boundary emitted by a split. -/
def splitBits (n : ℕ) : Bits :=
  encodeLiteral (fresh n true) ++ [false] ++ encodeLiteral (fresh n false)

/-- Prepend an emitted block if the suffix scan was successful. -/
def emit (head : Bits) (rest : Option Bits) : Option Bits := rest.map (head ++ ·)

@[simp] theorem emit_emit (a b : Bits) (rest : Option Bits) :
    emit a (emit b rest) = emit (a ++ b) rest := by
  cases rest <;> simp [emit, List.append_assoc]

/-- Run the scanner using the given next unary index and token state. -/
def scan (n : ℕ) (mode : Mode) : Bits → Option Bits
  | [] =>
    match mode with
    | .marker .zero => some []
    | _ => none
  | false :: rest =>
    match mode with
    | .marker _ => emit [false] (scan n (.marker .zero) rest)
    | .sign count => emit [false] (scan n (.index count) rest)
    | .index count => emit [false] (scan n (.marker count) rest)
  | true :: rest =>
    match mode with
    | .marker .zero => emit [true] (scan n (.sign .one) rest)
    | .marker .one => emit [true] (scan n (.sign .two) rest)
    | .marker .two => emit (splitBits n ++ [true]) (scan (n + 1) (.sign .two) rest)
    | .sign count => emit [true] (scan n (.index count) rest)
    | .index count => emit [true] (scan n (.index count) rest)

/-- A complete index token is copied verbatim. -/
theorem scan_index (n : ℕ) (count : Count) (i : ℕ) (rest : Bits) :
    scan n (.index count) (encodeIndex i ++ rest) =
      emit (encodeIndex i) (scan n (.marker count) rest) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : encodeIndex (i + 1) = true :: encodeIndex i := by
      simp [encodeIndex, List.replicate_succ]
    rw [he, List.cons_append, scan, ih, emit_emit]
    rfl

/-- After the literal marker, the polarity and unary index are copied. -/
theorem scan_sign (n : ℕ) (count : Count) (l : Literal) (rest : Bits) :
    scan n (.sign count) (l.polarity :: (encodeIndex l.index ++ rest)) =
      emit (l.polarity :: encodeIndex l.index) (scan n (.marker count) rest) := by
  cases l.polarity <;> simp [scan, scan_index]

/-- A literal is copied, with a split immediately before it if the clause is full. -/
theorem scan_literal (n : ℕ) (count : Count) (l : Literal) (rest : Bits) :
    scan n (.marker count) (encodeLiteral l ++ rest) =
      match count with
      | .zero => emit (encodeLiteral l) (scan n (.marker .one) rest)
      | .one => emit (encodeLiteral l) (scan n (.marker .two) rest)
      | .two => emit (splitBits n ++ encodeLiteral l) (scan (n + 1) (.marker .two) rest) := by
  cases count <;> simp [encodeLiteral, scan, scan_sign, List.append_assoc]

/-- Encoding appends at formula boundaries. -/
theorem encode_append (f g : Formula) :
    encodeFormula (f ++ g) = encodeFormula f ++ encodeFormula g := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [encodeFormula, ih, List.append_assoc]

/-- Scanning a complete clause emits exactly the encoding of its gadget. -/
theorem scan_clause (n : ℕ) (c : List Literal) (tail : Bits) :
    scan n (.marker .zero) (c.flatMap encodeLiteral ++ false :: tail) =
      emit (encodeFormula (gadget n c)) (scan (n + splits c) (.marker .zero) tail) := by
  induction n, c using gadget.induct with
  | case1 n a b d rest ih =>
    simp only [List.flatMap_cons, List.append_assoc, scan_literal, emit_emit] at ih ⊢
    have hcount : n + 1 + splits (fresh n false :: d :: rest) =
        n + splits (a :: b :: d :: rest) := by simp [splits]; omega
    rw [hcount] at ih
    rw [gadget, encodeFormula]
    have hbits : encodeLiteral a ++ (encodeLiteral b ++
        (splitBits n ++ encodeLiteral d)) =
        (([a, b, fresh n true].flatMap encodeLiteral) ++ [false]) ++
          (encodeLiteral (fresh n false) ++ encodeLiteral d) := by
      simp [splitBits, List.append_assoc]
    rw [hbits, ← emit_emit, ih]
    simp [List.append_assoc]
  | case2 n => simp [gadget, encodeFormula, scan, splits]
  | case3 n a =>
    simp [List.flatMap_cons, scan_literal, gadget, encodeFormula, scan, splits]
  | case4 n a b =>
    simp [List.flatMap_cons, List.append_assoc, scan_literal, gadget, encodeFormula,
      scan, splits]

/-- On a valid encoding the bit scanner implements the formula reduction. -/
theorem scan_encoded (n : ℕ) (f : Formula) :
    scan n (.marker .zero) (encodeFormula f) = some (encodeFormula (reduceFrom n f)) := by
  induction f generalizing n with
  | nil => rfl
  | cons c f ih =>
    simp only [encodeFormula, scan_clause, ih, reduceFrom, encode_append, emit, Option.map_some]

/-- A successful unary scan reads a complete index followed by a successful token scan. -/
private theorem scan_index_split {x y : Bits} (n : ℕ) (count : Count)
    (h : scan n (.index count) x = some y) :
    ∃ i rest, x = encodeIndex i ++ rest ∧ ∃ out, scan n (.marker count) rest = some out := by
  induction x generalizing y with
  | nil => simp [scan] at h
  | cons b x ih =>
    cases b
    · cases hr : scan n (.marker count) x with
      | none => simp [scan, emit, hr] at h
      | some out => exact ⟨0, x, rfl, out, hr⟩
    · cases hr : scan n (.index count) x with
      | none => simp [scan, emit, hr] at h
      | some out =>
        obtain ⟨i, rest, hx, hs⟩ := ih hr
        exact ⟨i + 1, rest, by simp [encodeIndex, List.replicate_succ, hx], hs⟩

/-- A successful token scan either reads complete clauses or ends at a clause boundary. -/
private theorem scan_reencode {x y : Bits} (n : ℕ) (count : Count)
    (h : scan n (.marker count) x = some y) :
    (∃ (c : List Literal) (f : Formula),
      x = c.flatMap encodeLiteral ++ false :: encodeFormula f) ∨
    (count = .zero ∧ x = []) := by
  induction len : x.length using Nat.strong_induction_on generalizing x y n count with
  | h k ih =>
    rcases x with _ | ⟨b, x⟩
    · cases count <;> simp_all [scan]
    cases b
    · cases hx : scan n (.marker .zero) x with
      | none => simp [scan, emit, hx] at h
      | some out =>
        obtain ⟨f, rfl⟩ : ∃ f, x = encodeFormula f := by
          rcases ih x.length (by simp at len; omega) n .zero hx rfl with
            ⟨c, f, hf⟩ | ⟨_, hf⟩
          · exact ⟨c :: f, hf⟩
          · exact ⟨[], hf⟩
        exact Or.inl ⟨[], f, rfl⟩
    · rcases x with _ | ⟨pol, x⟩
      · cases count <;> simp [scan, emit] at h
      let next := if count = .two then n + 1 else n
      let pos := if count = .zero then Count.one else Count.two
      obtain ⟨out, hout⟩ : ∃ out, scan next (.index pos) x = some out := by
        cases hx : scan next (.index pos) x with
        | none =>
          cases count <;> cases pol <;> simp [next, pos] at hx <;> simp [scan, emit, hx] at h
        | some out => exact ⟨out, rfl⟩
      obtain ⟨i, rest, he, out, hn⟩ := scan_index_split next pos hout
      have hr : rest.length < k := by
        simp only [he, List.length_cons, List.length_append] at len
        omega
      rcases ih rest.length hr next pos hn rfl with ⟨c, f, hf⟩ | ⟨hp, _⟩
      · exact Or.inl ⟨⟨i, pol⟩ :: c, f,
          by simp [he, hf, encodeLiteral, List.append_assoc]⟩
      · cases count <;> simp [pos] at hp

/-- The scanner succeeds only on a valid CNF encoding. -/
theorem scan_wellformed {n : ℕ} {x y : Bits} (h : scan n (.marker .zero) x = some y) :
    ∃ f, x = encodeFormula f := by
  rcases scan_reencode n .zero h with ⟨c, f, hf⟩ | ⟨_, hx⟩
  · exact ⟨c :: f, hf⟩
  · exact ⟨[], hx⟩

/-- The total raw reduction outputs one empty clause on malformed input. -/
def reduceBits (x : Bits) : Bits := (scan x.length (.marker .zero) x).getD [false]

/-- Three-CNF satisfiability, using exactly the same encoding as CNF satisfiability. -/
noncomputable def satThree (x : Bits) : Bool :=
  @decide (∃ f, encodeFormula f = x ∧ WidthThree f ∧ Satisfiable f) (Classical.propDecidable _)

/-- On a valid input the reduction outputs the encoding of the clause gadgets. -/
theorem reduceBits_encoded (f : Formula) :
    reduceBits (encodeFormula f) = encodeFormula (reduce f) := by
  simp [reduceBits, scan_encoded, reduce]

/-- The output always encodes a formula of width at most three. -/
theorem reduceBits_width (x : Bits) :
    ∃ f, encodeFormula f = reduceBits x ∧ WidthThree f := by
  cases h : scan x.length (.marker .zero) x with
  | none => exact ⟨[[]], by simp [reduceBits, h, encodeFormula], by simp [WidthThree]⟩
  | some out =>
    obtain ⟨f, rfl⟩ := scan_wellformed h
    exact ⟨reduce f, (reduceBits_encoded f).symm, reduce_width f⟩

/-- On every raw bitstring, the total map preserves and reflects membership. -/
theorem reduceBits_correct (x : Bits) : sat x ↔ satThree (reduceBits x) := by
  classical
  cases h : scan x.length (.marker .zero) x with
  | none =>
    have hfall : reduceBits x = encodeFormula [[]] := by simp [reduceBits, h, encodeFormula]
    have hn : ¬ sat (encodeFormula [[]]) := by simp [sat_encode, Satisfiable]
    rw [hfall, satThree, decide_eq_true_eq]
    constructor
    · intro hx
      obtain ⟨f, rfl, _⟩ := (decide_eq_true_eq.mp hx :
        ∃ f, encodeFormula f = x ∧ Satisfiable f)
      simp [scan_encoded] at h
    · rintro ⟨f, hf, _, hs⟩
      exact (hn (hf ▸ (sat_encode f).2 hs)).elim
  | some out =>
    obtain ⟨f, rfl⟩ := scan_wellformed h
    rw [reduceBits_encoded, sat_encode, satThree, decide_eq_true_eq]
    constructor
    · exact fun hf => ⟨reduce f, rfl, reduce_width f, (reduce_satisfiable f).2 hf⟩
    · rintro ⟨g, hg, _, hs⟩
      exact (reduce_satisfiable f).1 ((sat_encode (reduce f)).1 (hg ▸ (sat_encode g).2 hs))

/-- Even on malformed inputs, the total map has a quadratic encoded output bound. -/
theorem reduceBits_length (x : Bits) :
    (reduceBits x).length ≤ 8 * x.length ^ 2 + 12 * x.length + 1 := by
  cases h : scan x.length (.marker .zero) x with
  | none => simp [reduceBits, h]
  | some out =>
    obtain ⟨f, rfl⟩ := scan_wellformed h
    rw [reduceBits_encoded]
    exact (encoded_reduce_le f).trans (Nat.le_succ _)

#print axioms scan_encoded
#print axioms scan_wellformed
#print axioms reduceBits_width
#print axioms reduceBits_correct
#print axioms reduceBits_length

end OMA.S_opg_p_vs_np.CnfSat.To3Cnf
