import TM2Multistack

/-!
# Exact Cook–Levin dimensions for the canonical verifier

AI agents by Baris Ari

The verifier input contains a self-delimiting instance followed by the witness verbatim.
The instance terminator also ensures that the input cap already covers the one-bit
accepting output in the multi-stack width formula.
-/

namespace OMA.S_opg_p_vs_np.CookLevinParameters

open Computability Turing TM2Multistack
open Polynomial (C X)

noncomputable section

/-- The exact length of the canonical instance prefix. -/
theorem prefix_length (x : List Bool) : (encodeBitsWithEnd x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [encodeBitsWithEnd, ih]; omega

/-- A common upper bound on the encoded verifier inputs for all allowed witnesses. -/
def inputCap (b : Polynomial ℕ) : Polynomial ℕ := 2 * X + 1 + b

/-- A single time cap for every witness of length at most `b.eval x.length`. -/
def stepLimit (p b : Polynomial ℕ) : Polynomial ℕ := p.comp (inputCap b)

/-- The tableau includes the initial row and one row for each transition. -/
def rowCount (p b : Polynomial ℕ) : Polynomial ℕ := stepLimit p b + 1

/-- The uniform stack width, with `B` the fixed per-transition push budget. -/
def stackWidth (p b : Polynomial ℕ) (B : ℕ) : Polynomial ℕ := inputCap b + stepLimit p b * C B

/-- Evaluation gives the time cap used in the bounded verifier tableau. -/
theorem stepLimit_eval (p b : Polynomial ℕ) (x : List Bool) :
    (stepLimit p b).eval x.length = p.eval (2 * x.length + 1 + b.eval x.length) := by
  simp [stepLimit, inputCap]

/-- Every allowed witness fits the common input cap, including the empty witness. -/
theorem verifier_input_le (b : Polynomial ℕ) (x u : List Bool) (hu : u.length ≤ b.eval x.length) :
    (encodeBitPair (x, u)).length ≤ (inputCap b).eval x.length := by
  simpa [encodeBitPair, inputCap, prefix_length] using
    Nat.add_le_add_left hu (2 * x.length + 1)

variable {R : List Bool × List Bool → Bool}
  (M : TM2ComputableInPolyTime encodeBitPair encodeBool R)

/-- The single time cap bounds the verifier's clock on every allowed witness. -/
theorem verifier_time_le (b : Polynomial ℕ) (x u : List Bool) (hu : u.length ≤ b.eval x.length) :
    M.time.eval (encodeBitPair (x, u)).length ≤ (stepLimit M.time b).eval x.length := by
  have mono : Monotone M.time.eval := by
    intro a b hab
    simp only [Polynomial.eval_eq_sum, Polynomial.sum]
    exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
  simpa only [stepLimit, Polynomial.eval_comp] using mono (verifier_input_le b x u hu)

/-- The width polynomial evaluates to the exact width used by the multi-stack tableau. -/
theorem stackWidth_eq (b : Polynomial ℕ) (x : List Bool) :
    (stackWidth M.time b (machineBudget M.tm)).eval x.length =
      tableauWidth M.tm ((stepLimit M.time b).eval x.length) (b.eval x.length)
        ((encodeBitsWithEnd x).map M.inputAlphabet.symm)
        ((encodeBool true).map M.outputAlphabet.symm) := by
  have room : 1 ≤ 2 * x.length + 1 + b.eval x.length := by omega
  rw [tableauWidth, List.length_map, List.length_map, prefix_length]
  change _ = max (2 * x.length + 1 + b.eval x.length +
    (stepLimit M.time b).eval x.length * machineBudget M.tm) 1
  rw [max_eq_left (room.trans (Nat.le_add_right ..))]
  simp [stackWidth, inputCap]

/-- The exact tableau predicate indexed by the emitted row count, width and witness cap. -/
def ParameterTableau (b : Polynomial ℕ) (x : List Bool) : Prop :=
  let n := (rowCount M.time b).eval x.length - 1
  let w := (stackWidth M.time b (machineBudget M.tm)).eval x.length
  let yes := (encodeBool true).map M.outputAlphabet.symm
  ∃ u : List Bool, u.length ≤ b.eval x.length ∧
    Tableau M.tm n w ((encodeBitsWithEnd x ++ u).map M.inputAlphabet.symm) yes

/-- With the emitted parameters, the exact tableau recognises bounded witnesses. -/
theorem parameterTableau_iff (b : Polynomial ℕ) (x : List Bool) :
    ParameterTableau M b x ↔ ∃ u : List Bool, u.length ≤ b.eval x.length ∧ R (x, u) = true := by
  simpa [ParameterTableau, stackWidth_eq, rowCount, stepLimit_eval, prefix_length, List.map_append,
    VerifierTableau] using verifierTableau_iff M x (b.eval x.length)

/-- Every language in the canonical NP class has a tableau with the emitted parameters. -/
theorem npClass_iff_parameterTableau {L : List Bool → Bool} :
    L ∈ NPClass ↔ ∃ (b : Polynomial ℕ) (R : List Bool × List Bool → Bool)
      (M : TM2ComputableInPolyTime encodeBitPair encodeBool R),
        ∀ x, L x ↔ ParameterTableau M b x := by
  constructor
  · rintro ⟨b, R, ⟨M⟩, h⟩
    exact ⟨b, R, M, fun x => (h x).trans (parameterTableau_iff M b x).symm⟩
  · rintro ⟨b, R, M, h⟩
    exact ⟨b, R, ⟨M⟩, fun x => (h x).trans (parameterTableau_iff M b x)⟩

/-- The instance prefix is followed by unary rows, width and witness cap, in that order. -/
def encodeDimensions (x : List Bool) (rows width witness : ℕ) : List Bool :=
  encodeBitsWithEnd x ++ List.replicate rows true ++ [false] ++
    List.replicate width true ++ [false] ++ List.replicate witness true

/-- The three delimiters and unary fields account for every output bit. -/
theorem encodeDimensions_length (x : List Bool) (rows width witness : ℕ) :
    (encodeDimensions x rows width witness).length = 2 * x.length + 3 + rows + width + witness := by
  simp [encodeDimensions, prefix_length]; omega

/-- The parameter word for the verifier polynomials and the fixed push budget. -/
def parameterWord (p b : Polynomial ℕ) (B : ℕ) (x : List Bool) : List Bool :=
  encodeDimensions x ((rowCount p b).eval x.length) ((stackWidth p b B).eval x.length)
    (b.eval x.length)

/-- The exact output size is itself a natural-coefficient polynomial in the raw input length. -/
def outputSize (p b : Polynomial ℕ) (B : ℕ) : Polynomial ℕ :=
  2 * X + 3 + rowCount p b + stackWidth p b B + b

/-- Three delimiters plus the raw instance bits, their markers and the unary fields. -/
theorem parameterWord_length (p b : Polynomial ℕ) (B : ℕ) (x : List Bool) :
    (parameterWord p b B x).length = (outputSize p b B).eval x.length := by
  simp [parameterWord, encodeDimensions_length, outputSize]

/-- An empty instance still contributes its canonical terminator and both field separators. -/
theorem parameterWord_nil (p b : Polynomial ℕ) (B : ℕ) :
    parameterWord p b B [] = false ::
      (List.replicate (p.eval (1 + b.eval 0) + 1) true ++ [false] ++
        List.replicate (1 + b.eval 0 + p.eval (1 + b.eval 0) * B) true ++ [false] ++
        List.replicate (b.eval 0) true) := by
  simp [parameterWord, encodeDimensions, rowCount, stackWidth, stepLimit, inputCap,
    encodeBitsWithEnd, List.append_assoc]

/-- With both polynomials zero, the single initial row still has room for the framed instance. -/
theorem parameterWord_zero (B : ℕ) (x : List Bool) :
    parameterWord 0 0 B x = encodeBitsWithEnd x ++ [true, false] ++
      List.replicate (2 * x.length + 1) true ++ [false] := by
  simp [parameterWord, encodeDimensions, rowCount, stackWidth, stepLimit, inputCap,
    List.append_assoc]

#print axioms verifier_time_le
#print axioms stackWidth_eq
#print axioms parameterTableau_iff
#print axioms npClass_iff_parameterTableau
#print axioms encodeDimensions_length
#print axioms parameterWord_length
#print axioms parameterWord_nil
#print axioms parameterWord_zero

end
end OMA.S_opg_p_vs_np.CookLevinParameters
