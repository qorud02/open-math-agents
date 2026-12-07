import OMAStatements.S_opg_p_vs_np

-- Reduction opg-p-vs-np.R1 of opg-p-vs-np
-- Credit: @Oceanswave

/-!
# Fixed-Length Monomial Verifier Reduction of P vs. NP

Reduces the complexity-class set inequality `PClass ≠ NPClass` to exhibiting a single
polynomial-time verifier `R` accepting witnesses of exact monomial length `x.length ^ d + d`
whose induced decision language `L` lies outside `PClass`, eliminating both arbitrary
`Polynomial ℕ` bounds and set-level inequality in favor of a concrete witness-length degree `d`.
-/

namespace OMA.R_opg_p_vs_np_R1

open OMA.S_opg_p_vs_np

def H1 : Prop :=
  (∃ (d : ℕ) (R : List Bool × List Bool → Bool) (L : List Bool → Bool),
    IsPolyTimeVerifier R ∧
    (∀ x w : List Bool, R (x, w) = true → w.length = x.length ^ d + d) ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x, w) = true) ∧
    ¬ IsPolyTimeDecision L) →
  (PClass ≠ NPClass)

def H2 : Prop :=
  ∃ (d : ℕ) (R : List Bool × List Bool → Bool) (L : List Bool → Bool),
    IsPolyTimeVerifier R ∧
    (∀ x w : List Bool, R (x, w) = true → w.length = x.length ^ d + d) ∧
    (∀ x : List Bool, L x = true ↔
      ∃ w : List Bool, w.length = x.length ^ d + d ∧ R (x, w) = true) ∧
    ¬ IsPolyTimeDecision L

theorem main : H1 → H2 → (PClass ≠ NPClass) :=
  fun h1 h2 => h1 h2

end OMA.R_opg_p_vs_np_R1
