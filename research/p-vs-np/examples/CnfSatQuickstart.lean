import CnfSat

open OMA.S_opg_p_vs_np
open OMA.S_opg_p_vs_np.CnfSat

-- One clause with one positive literal: the formula is true exactly when x₀ is true.
private def oneVariable : Formula := [[⟨0, true⟩]]

#guard verify (encodeFormula oneVariable, [true])
#guard !(verify (encodeFormula oneVariable, [false]))

-- Apply the published theorem to this formula, then check the general complexity result.
#check (sat_encode oneVariable : sat (encodeFormula oneVariable) ↔ Satisfiable oneVariable)
#check (sat_mem_NPClass : sat ∈ NPClass)
#print axioms OMA.S_opg_p_vs_np.CnfSat.sat_mem_NPClass
