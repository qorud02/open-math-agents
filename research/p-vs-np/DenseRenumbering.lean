import CnfSat

/-!
# Dense renumbering from binary to unary CNF

AI agents by Baris Ari

Remove high zero bits from each little-endian identifier and list the distinct resulting words.
An identifier is replaced by its zero-based position in this list. Looking up that position
recovers the original variable, so assignments transfer in both directions. The target uses
`CnfSat.encodeFormula` directly, with one unary index per original literal occurrence.
-/

namespace OMA.S_opg_p_vs_np.CnfSat.DenseRenumbering

/-- Binary identifiers are little-endian and may contain redundant high zeros. -/
structure BinaryLiteral where
  index : Bits
  polarity : Bool

/-- Clauses have arbitrary width, including zero. -/
abbrev BinaryFormula := List (List BinaryLiteral)

/-- Interpret a little-endian word as a natural-number identifier. -/
def value : Bits → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (value bs)

/-- Retain the word through its highest one. Zero has the empty representative. -/
def normalise : Bits → Bits
  | [] => []
  | b :: bs =>
    match normalise bs with
    | [] => if b then [true] else []
    | c :: cs => b :: c :: cs

/-- A word's representative is the canonical little-endian expansion of its value. -/
theorem normalise_eq_bits (bs : Bits) : normalise bs = (value bs).bits := by
  induction bs with
  | nil => simp [normalise, value]
  | cons b bs ih =>
    cases h : value bs with
    | zero => cases b <;> simp [normalise, value, ih, h, Nat.bit]
    | succ n =>
      have hb : (n + 1).bits ≠ [] := by
        rw [← List.length_pos_iff, Nat.size_eq_bits_len]
        exact Nat.size_pos.mpr (Nat.succ_pos n)
      have hcons := List.exists_cons_of_ne_nil hb
      obtain ⟨c, cs, hcs⟩ := hcons
      rw [normalise, ih, h, value, h, Nat.bits_append_bit (n + 1) b (by omega), hcs]

/-- Decoding the canonical expansion recovers every natural number. -/
@[simp] theorem value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h, value, ih]

/-- Two words are the same variable exactly when their representatives agree. -/
theorem normalise_eq_iff (bs cs : Bits) : normalise bs = normalise cs ↔ value bs = value cs := by
  simp only [normalise_eq_bits]
  exact ⟨fun h => by simpa using congrArg value h, congrArg Nat.bits⟩

/-- Translate binary identifiers back to their ordinary natural-number interpretation. -/
def interpret (f : BinaryFormula) : Formula :=
  f.map (List.map fun l => ⟨value l.index, l.polarity⟩)

/-- Lift any ordinary formula to binary identifiers. -/
def ofFormula (f : Formula) : BinaryFormula :=
  f.map (List.map fun l => ⟨l.index.bits, l.polarity⟩)

/-- The binary syntax covers all ordinary CNF formulas. -/
@[simp] theorem interpret_ofFormula (f : Formula) : interpret (ofFormula f) = f := by
  simp [interpret, ofFormula, List.map_map, Function.comp_def]

/-- The list of identifiers, including one entry per literal occurrence. -/
def occurrences (f : BinaryFormula) : List Bits :=
  f.flatMap (List.map fun l => normalise l.index)

/-- The list of occurring variables, each listed once, in order of last occurrence. -/
def dictionary (f : BinaryFormula) : List Bits := (occurrences f).dedup

/-- Each variable occurs exactly once in the dictionary. -/
theorem variables_nodup (f : BinaryFormula) : (dictionary f).Nodup :=
  List.nodup_dedup _

/-- There are at most as many distinct variables as literal occurrences. -/
theorem variables_length_le (f : BinaryFormula) : (dictionary f).length ≤ (occurrences f).length :=
  (List.dedup_sublist _).length_le

/-- The dense index of a variable is its zero-based position in the dictionary. -/
def index (f : BinaryFormula) (bs : Bits) : ℕ := (dictionary f).idxOf (normalise bs)

/-- Every occurrence has a representative in the dictionary. -/
private theorem mem_variables {f : BinaryFormula} {c : List BinaryLiteral} {l : BinaryLiteral}
    (hc : c ∈ f) (hl : l ∈ c) : normalise l.index ∈ dictionary f :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨c, hc, List.mem_map_of_mem hl⟩)

/-- Every occurring variable receives an index below the number of distinct variables. -/
theorem index_lt {f : BinaryFormula} {c : List BinaryLiteral} {l : BinaryLiteral}
    (hc : c ∈ f) (hl : l ∈ c) : index f l.index < (dictionary f).length :=
  List.idxOf_lt_length_of_mem (mem_variables hc hl)

/-- Looking up the assigned position recovers the original identifier's value. -/
theorem lookup_index {f : BinaryFormula} {c : List BinaryLiteral} {l : BinaryLiteral}
    (hc : c ∈ f) (hl : l ∈ c) :
    ((dictionary f)[index f l.index]?.map value) = some (value l.index) := by
  rw [index, List.getElem?_idxOf (mem_variables hc hl), Option.map_some, normalise_eq_bits,
    value_bits]

/-- Replace identifiers by dictionary positions, preserving clause structure and polarities. -/
def renumber (f : BinaryFormula) : Formula :=
  f.map (List.map fun l => ⟨index f l.index, l.polarity⟩)

/-- The translated indices are exactly the range from zero through the dictionary length. -/
theorem mem_renumber_indices (f : BinaryFormula) (i : ℕ) :
    (∃ c ∈ renumber f, ∃ l ∈ c, l.index = i) ↔ i < (dictionary f).length := by
  constructor
  · rintro ⟨_, hc, _, hl, rfl⟩
    obtain ⟨c, hcSource, rfl⟩ := List.mem_map.mp hc
    obtain ⟨l, hlSource, rfl⟩ := List.mem_map.mp hl
    exact index_lt hcSource hlSource
  · intro hi
    have hm : (dictionary f)[i] ∈ occurrences f :=
      List.mem_dedup.mp (List.getElem_mem hi)
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp hm
    obtain ⟨l, hl, heq⟩ := List.mem_map.mp h
    refine ⟨_, List.mem_map_of_mem hc, _, List.mem_map_of_mem hl, ?_⟩
    change index f l.index = i
    rw [index, heq, (variables_nodup f).idxOf_getElem]

/-- The largest output index, when present, is strictly below the number of occurrences. -/
theorem renumber_index_lt_occurrences {f : BinaryFormula} {c : List Literal} {l : Literal}
    (hc : c ∈ renumber f) (hl : l ∈ c) : l.index < (occurrences f).length :=
  ((mem_renumber_indices f l.index).mp ⟨c, hc, l, hl, rfl⟩).trans_le (variables_length_le f)

/-- Compressing the assignment along the dictionary preserves every clause. -/
theorem renumber_complete {f : BinaryFormula} (hs : Satisfiable (interpret f)) :
    Satisfiable (renumber f) := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨fun i => a (((dictionary f)[i]?.map value).getD 0), ?_⟩
  intro _ hc
  obtain ⟨c, hcSource, rfl⟩ := List.mem_map.mp hc
  obtain ⟨_, hl, h⟩ := ha _ (List.mem_map_of_mem hcSource)
  obtain ⟨l, hlSource, rfl⟩ := List.mem_map.mp hl
  exact ⟨_, List.mem_map_of_mem hlSource, by simpa [lookup_index hcSource hlSource] using h⟩

/-- Pulling the assignment back along canonical binary indices preserves every clause. -/
theorem renumber_sound {f : BinaryFormula} (hs : Satisfiable (renumber f)) :
    Satisfiable (interpret f) := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨fun n => a ((dictionary f).idxOf n.bits), ?_⟩
  intro _ hc
  obtain ⟨c, hcSource, rfl⟩ := List.mem_map.mp hc
  obtain ⟨_, hl, h⟩ := ha _ (List.mem_map_of_mem hcSource)
  obtain ⟨l, hlSource, rfl⟩ := List.mem_map.mp hl
  exact ⟨_, List.mem_map_of_mem hlSource, by simpa [index, normalise_eq_bits] using h⟩

/-- The exact unary bitstring belongs to the existing SAT language iff the source is satisfiable. -/
theorem sat_renumber (f : BinaryFormula) :
    sat (encodeFormula (renumber f)) ↔ Satisfiable (interpret f) := by
  rw [sat_encode]
  exact ⟨renumber_sound, renumber_complete⟩

/-- Use the project's self-delimiting bit word in place of a unary variable code. -/
def encodeBinaryLiteral (l : BinaryLiteral) : Bits :=
  true :: l.polarity :: encodeBitsWithEnd l.index

/-- A zero at the start of a token ends a clause, and EOF ends the formula. -/
def encodeBinary : BinaryFormula → Bits
  | [] => []
  | c :: f => c.flatMap encodeBinaryLiteral ++ false :: encodeBinary f

/-- Three framing bits per occurrence and one per clause are mandatory in the source. -/
theorem input_overhead_le (f : BinaryFormula) :
    3 * (occurrences f).length + f.length ≤ (encodeBinary f).length := by
  have hl (c : List BinaryLiteral) : 3 * c.length ≤ (c.flatMap encodeBinaryLiteral).length := by
    induction c with
    | nil => simp
    | cons l c ih =>
      have h (bs : Bits) : 1 ≤ (encodeBitsWithEnd bs).length := by
        cases bs <;> simp [encodeBitsWithEnd]
      simp only [List.length_cons, List.flatMap_cons, List.length_append, encodeBinaryLiteral]
      have := h l.index
      omega
  induction f with
  | nil => simp [occurrences, encodeBinary]
  | cons c f ih =>
    have := hl c
    simp only [occurrences, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, encodeBinary] at ih ⊢
    omega

/-- The dense unary output has at most `m * (d + 2) + c` bits for `m` occurrences,
`d` distinct variables and `c` clauses. -/
theorem output_length_le (f : BinaryFormula) :
    (encodeFormula (renumber f)).length ≤
      (occurrences f).length * ((dictionary f).length + 2) + f.length := by
  let convert := fun l : BinaryLiteral => (⟨index f l.index, l.polarity⟩ : Literal)
  let cost := (dictionary f).length + 2
  have h (c : List BinaryLiteral) (hc : c ⊆ f.flatten) :
      ((c.map convert).flatMap encodeLiteral).length ≤ c.length * cost := by
    induction c with
    | nil => simp
    | cons l c ih =>
      obtain ⟨d, hd, hl⟩ := List.mem_flatten.mp (hc List.mem_cons_self)
      have hi := index_lt hd hl
      have ht := ih (fun _ hx => hc (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons,
        encodeLiteral, encodeIndex, List.length_replicate, List.length_nil, Nat.add_mul,
        one_mul, convert, cost] at *
      omega
  suffices ∀ g : BinaryFormula, g ⊆ f →
      (encodeFormula (g.map (List.map convert))).length ≤
        (occurrences g).length * cost + g.length from this f (List.Subset.refl f)
  intro g hg
  induction g with
  | nil => simp [encodeFormula, occurrences]
  | cons c g ih =>
    have hh := h c (fun _ hl => List.mem_flatten.mpr ⟨c, hg List.mem_cons_self, hl⟩)
    have ht := ih (fun _ hd => hg (List.mem_cons_of_mem _ hd))
    simp only [List.map_cons, encodeFormula, List.length_append, List.length_cons, occurrences,
      List.flatMap_cons, List.length_map, Nat.add_mul] at ht ⊢
    omega

/-- The output takes at most `m² + n` bits for `m` occurrences and `n` source bits. -/
theorem output_length_le_occurrences_sq_add_input (f : BinaryFormula) :
    (encodeFormula (renumber f)).length ≤ (occurrences f).length ^ 2 + (encodeBinary f).length := by
  have h := output_length_le f
  have hmul := Nat.mul_le_mul_left (occurrences f).length (variables_length_le f)
  have hin := input_overhead_le f
  rw [Nat.mul_add] at h
  rw [pow_two]
  omega

/-- The output is bounded by a quadratic in the original bit length alone. -/
theorem output_length_le_input_sq_add_input (f : BinaryFormula) :
    (encodeFormula (renumber f)).length ≤
      (encodeBinary f).length ^ 2 + (encodeBinary f).length := by
  have h := input_overhead_le f
  exact (output_length_le_occurrences_sq_add_input f).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_left (by omega) _) _)

/-- The dense indices are also strictly below the original bit length. -/
theorem renumber_index_lt_input {f : BinaryFormula} {c : List Literal} {l : Literal}
    (hc : c ∈ renumber f) (hl : l ∈ c) : l.index < (encodeBinary f).length := by
  have h := input_overhead_le f
  have hi := renumber_index_lt_occurrences hc hl
  omega

/-- Read one self-delimiting binary identifier, leaving the rest of the input untouched. -/
private def readIndex : Bits → Option (Bits × Bits)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (readIndex rest).map fun (bs, tail) => (b :: bs, tail)
  | _ => none

/-- The decoder consumes exactly a complete identifier. -/
@[simp] private theorem readIndex_encode (bs rest : Bits) :
    readIndex (encodeBitsWithEnd bs ++ rest) = some (bs, rest) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [encodeBitsWithEnd, readIndex, ih]

/-- A successful identifier read determines the exact consumed prefix. -/
private theorem readIndex_sound {xs bs rest : Bits} (h : readIndex xs = some (bs, rest)) :
    xs = encodeBitsWithEnd bs ++ rest := by
  fun_induction readIndex xs generalizing bs rest with
  | case1 tail =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  | case2 b tail ih =>
    cases he : readIndex tail with
    | none => simp [he] at h
    | some out =>
      obtain ⟨word, remaining⟩ := out
      simp [he] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [ih he]
      rfl
  | case3 xs h₁ h₂ => contradiction

/-- Read the remaining clauses, with the current clause stored in reverse. -/
private def parseFrom : ℕ → Bits → List BinaryLiteral → Option BinaryFormula
  | 0, _, _ => none
  | _ + 1, [], acc => if acc.isEmpty then some [] else none
  | fuel + 1, false :: rest, acc => (parseFrom fuel rest []).map (acc.reverse :: ·)
  | fuel + 1, true :: sign :: rest, acc =>
    match readIndex rest with
    | none => none
    | some (word, tail) => parseFrom fuel tail (⟨word, sign⟩ :: acc)
  | _ + 1, [true], _ => none

/-- Read an entire binary CNF instance. -/
def parse (xs : Bits) : Option BinaryFormula := parseFrom (xs.length + 1) xs []

/-- Reading a complete encoded clause leaves the next clause at its first token. -/
private theorem parseFrom_clause (c acc : List BinaryLiteral) (rest : Bits) (fuel : ℕ)
    (h : (c.flatMap encodeBinaryLiteral ++ false :: rest).length < fuel) :
    parseFrom fuel (c.flatMap encodeBinaryLiteral ++ false :: rest) acc =
      (parseFrom (fuel - c.length - 1) rest []).map ((acc.reverse ++ c) :: ·) := by
  induction c generalizing fuel acc with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [parseFrom]
  | cons l c ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ht : (c.flatMap encodeBinaryLiteral ++ false :: rest).length < fuel := by
        simp only [List.flatMap_cons, List.append_assoc, List.length_append,
          encodeBinaryLiteral, List.length_cons] at h ⊢
        omega
      simp only [List.flatMap_cons, List.append_assoc, encodeBinaryLiteral, List.cons_append,
        parseFrom, readIndex_encode]
      rw [ih _ fuel ht]
      simp [List.reverse_cons, List.append_assoc, Nat.succ_sub_succ_eq_sub]

/-- With sufficient fuel, parsing an encoding returns the original formula. -/
private theorem parseFrom_encode (f : BinaryFormula) (fuel : ℕ)
    (h : (encodeBinary f).length < fuel) : parseFrom fuel (encodeBinary f) [] = some f := by
  induction f generalizing fuel with
  | nil => cases fuel <;> simp_all [encodeBinary, parseFrom]
  | cons c f ih =>
    rw [encodeBinary, parseFrom_clause c [] _ _ h, ih]
    · rfl
    have hc : c.length ≤ (c.flatMap encodeBinaryLiteral).length := by
      have := input_overhead_le [c]
      simp only [encodeBinary, occurrences, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, List.length_map, List.length_cons,
        List.length_nil] at this
      omega
    simp only [encodeBinary, List.length_append, List.length_cons] at h
    omega

/-- The binary encoding round-trips through the parser. -/
@[simp] theorem parse_encode (f : BinaryFormula) : parse (encodeBinary f) = some f :=
  parseFrom_encode f _ (Nat.lt_succ_self _)

/-- Any successful parse accounts for every input bit. -/
private theorem parseFrom_sound {fuel : ℕ} {xs : Bits} {acc : List BinaryLiteral}
    {f : BinaryFormula} (h : parseFrom fuel xs acc = some f) :
    encodeBinary f = acc.reverse.flatMap encodeBinaryLiteral ++ xs := by
  induction fuel generalizing xs acc f with
  | zero => simp [parseFrom] at h
  | succ fuel ih =>
    rcases xs with _ | ⟨bit, xs⟩
    · cases acc <;> simp_all [parseFrom, encodeBinary]
    cases bit
    · cases hr : parseFrom fuel xs [] with
      | none => simp [parseFrom, hr] at h
      | some tail =>
        simp [parseFrom, hr] at h
        subst f
        have he : encodeBinary tail = xs := by simpa using ih hr
        simp [encodeBinary, he]
    · rcases xs with _ | ⟨sign, xs⟩
      · simp [parseFrom] at h
      cases hr : readIndex xs with
      | none => simp [parseFrom, hr] at h
      | some out =>
        obtain ⟨word, tail⟩ := out
        simp only [parseFrom, hr] at h
        simpa [List.reverse_cons, List.flatMap_append, List.append_assoc,
          encodeBinaryLiteral, readIndex_sound hr] using ih h

/-- A raw input parses to a given formula exactly when it is its encoding. -/
theorem parse_eq_some_iff {xs : Bits} {f : BinaryFormula} :
    parse xs = some f ↔ encodeBinary f = xs :=
  ⟨fun h => by simpa using parseFrom_sound h, fun h => h ▸ parse_encode f⟩

/-- The source language accepts encodings of satisfiable binary-index formulas. -/
def binarySat (xs : Bits) : Prop := ∃ f, encodeBinary f = xs ∧ Satisfiable (interpret f)

/-- Send malformed inputs to the unary encoding of a formula with one empty clause. -/
def translate (xs : Bits) : Bits :=
  ((parse xs).map fun f => encodeFormula (renumber f)).getD [false]

/-- On a valid encoding, the raw translation produces the exact unary encoding. -/
@[simp] theorem translate_encode (f : BinaryFormula) :
    translate (encodeBinary f) = encodeFormula (renumber f) := by
  simp [translate]

/-- The total bitstring translation preserves membership in both directions. -/
theorem sat_translate (xs : Bits) : sat (translate xs) ↔ binarySat xs := by
  cases h : parse xs with
  | none =>
    have hn : ¬binarySat xs := by
      rintro ⟨f, hf, _⟩
      simp [parse_eq_some_iff.mpr hf] at h
    simp [translate, h, hn, sat_iff_verifier, verify, check]
  | some f =>
    simp only [translate, h, Option.map_some, Option.getD_some, sat_renumber, binarySat]
    constructor
    · exact fun hf => ⟨f, parse_eq_some_iff.mp h, hf⟩
    · rintro ⟨g, hg, hs⟩
      have he := h.symm.trans (parse_eq_some_iff.mpr hg)
      rwa [Option.some.inj he]

/-- The quadratic size bound holds for all input bitstrings. -/
theorem translate_length_le (xs : Bits) : (translate xs).length ≤ xs.length ^ 2 + xs.length := by
  cases h : parse xs with
  | none =>
    cases xs with
    | nil => contradiction
    | cons b xs => simp [translate, h]; omega
  | some f =>
    have he := parse_eq_some_iff.mp h
    simpa [translate, h, he] using output_length_le_input_sq_add_input f

#print axioms normalise_eq_iff
#print axioms interpret_ofFormula
#print axioms mem_renumber_indices
#print axioms renumber_index_lt_occurrences
#print axioms renumber_index_lt_input
#print axioms sat_renumber
#print axioms output_length_le
#print axioms output_length_le_input_sq_add_input
#print axioms parse_eq_some_iff
#print axioms translate_encode
#print axioms sat_translate
#print axioms translate_length_le

end OMA.S_opg_p_vs_np.CnfSat.DenseRenumbering
