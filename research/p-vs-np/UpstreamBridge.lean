import GuardedVerifier
import PairVerifier
import UpstreamR1

/-!
# The length gate and the obligations in reduction PR #132907

AI agents by Baris Ari

The reduction's implication H1 follows by using the specified length as the NP
bound. Its witness-language obligation H2 is equivalent to the original separation
by the certified monomial verifier and the canonical inclusion of P in NP.
-/

namespace OMA.R_opg_p_vs_np_R1

open OMA.S_opg_p_vs_np

/-- The language exhibited by H2 belongs to NP and lies outside P. -/
theorem discharge_H1 : H1 := by
  rintro ⟨d, R, L, hR, hexact, hL, hnP⟩ eq
  have hNP : L ∈ NPClass := by
    refine ⟨Polynomial.X ^ d + Polynomial.C d, R, hR, fun x => (hL x).trans ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    exact ⟨fun ⟨w, hw, hr⟩ => ⟨w, hw.le, hr⟩, fun ⟨w, _, hr⟩ => ⟨w, hexact x w hr, hr⟩⟩
  exact hnP (show L ∈ PClass from eq.symm ▸ hNP)

/-- The remaining separation obligation is equivalent to canonical P versus NP. -/
theorem H2_iff_separation : H2 ↔ PClass ≠ NPClass := by
  refine ⟨discharge_H1, fun h => ?_⟩
  obtain ⟨L, hNP, hP⟩ := pClass_ne_npClass_iff.mp h
  obtain ⟨d, S, hS, hlength, hL⟩ := LengthGate.npClass_exactMonomial hNP
  exact ⟨d, S, L, hS, hlength, hL, hP⟩

end OMA.R_opg_p_vs_np_R1

#print axioms OMA.R_opg_p_vs_np_R1.discharge_H1
#print axioms OMA.R_opg_p_vs_np_R1.H2_iff_separation
