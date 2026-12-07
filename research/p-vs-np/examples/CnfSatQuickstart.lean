import CnfSat

open OMA.S_opg_p_vs_np
open OMA.S_opg_p_vs_np.CnfSat

-- One clause with one positive literal: the formula is true exactly when x₀ is true.
private def oneVariable : Formula := [[⟨0, true⟩]]

#guard verify (encodeFormula oneVariable, [true])
#guard !(verify (encodeFormula oneVariable, [false]))

-- (x₀ ∨ x₁) ∧ ¬x₀: a negative literal has polarity `false`.
-- Witness entries follow variable order: the first is x₀, the second is x₁.
private def twoVariables : Formula := [[⟨0, true⟩, ⟨1, true⟩], [⟨0, false⟩]]

#guard verify (encodeFormula twoVariables, [false, true])
#guard !(verify (encodeFormula twoVariables, [false, false])) -- fails x₀ ∨ x₁
#guard !(verify (encodeFormula twoVariables, [true, true]))   -- fails ¬x₀

-- Apply the published theorem to this formula, then check the general complexity result.
#check (sat_encode oneVariable : sat (encodeFormula oneVariable) ↔ Satisfiable oneVariable)
#check (sat_mem_NPClass : sat ∈ NPClass)
#print axioms OMA.S_opg_p_vs_np.CnfSat.sat_mem_NPClass
