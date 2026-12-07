import PairReduction
import GuardedVerifier

/-!
# Canonical NP is closed under polynomial-time many-one reductions

AI agents by Baris Ari

Use the existing exact-length verifier for the target language. Its unconditional
length check preserves soundness even if the new input-length bound admits extra
witnesses. Compose the target witness polynomial with the output-length polynomial
to obtain the new bound.
-/

namespace OMA.S_opg_p_vs_np

open Turing

noncomputable section

variable {f : List Bool → List Bool}

/-- Bound the target witness budget using only the unreduced instance length. -/
def reductionWitnessBound (F : TM2ComputableInPolyTime id id f) (p : Polynomial ℕ) :
    Polynomial ℕ := p.comp (outputBound F.tm F.time)

/-- The bound works for every natural-coefficient witness polynomial and instance. -/
theorem reductionWitnessBound_le (F : TM2ComputableInPolyTime id id f) (p : Polynomial ℕ)
    (x : List Bool) : p.eval (f x).length ≤ (reductionWitnessBound F p).eval x.length := by
  rw [reductionWitnessBound, Polynomial.eval_comp]
  apply PairReduction.eval_mono
  simpa [outputBound] using encoded_output_length_le F x

/-- A target verifier can be run on the reduced instance and the same witness. -/
def PairReduction.pullback (F : TM2ComputableInPolyTime id id f)
    {R : List Bool × List Bool → Bool} (V : TM2ComputableInPolyTime encodeBitPair encodeBool R) :
    TM2ComputableInPolyTime encodeBitPair encodeBool (fun a => R (f a.1, a.2)) :=
  compose (PairReduction.computes F) V

/-- The canonical NP class is closed under polynomial-time many-one preimages. -/
theorem PolyTimeManyOne.mem_NPClass {L K : List Bool → Bool}
    (h : PolyTimeManyOne L K) (hK : K ∈ NPClass) : L ∈ NPClass := by
  obtain ⟨f, ⟨F⟩, hf⟩ := h
  obtain ⟨d, R, ⟨V⟩, lengthOfAccepted, spec⟩ := LengthGate.npClass_exactMonomial hK
  let p : Polynomial ℕ := Polynomial.X ^ d + Polynomial.C d
  refine ⟨reductionWitnessBound F p, fun a => R (f a.1, a.2),
    ⟨PairReduction.pullback F V⟩, fun x => ?_⟩
  rw [hf x]
  constructor
  · intro hx
    obtain ⟨w, hw, hr⟩ := (spec (f x)).mp hx
    exact ⟨w, by simpa [p, hw] using reductionWitnessBound_le F p x, hr⟩
  · rintro ⟨w, _, hr⟩
    exact (spec (f x)).mpr ⟨w, lengthOfAccepted (f x) w hr, hr⟩

end
end OMA.S_opg_p_vs_np

#print axioms OMA.S_opg_p_vs_np.reductionWitnessBound_le
#print axioms OMA.S_opg_p_vs_np.PairReduction.pullback
#print axioms OMA.S_opg_p_vs_np.PolyTimeManyOne.mem_NPClass
