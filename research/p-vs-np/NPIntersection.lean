import GuardedVerifier
import PackedVerifier

/-!
# Canonical NP is closed under binary intersection and union

AI agents by Baris Ari

Each packed witness carries two independently bounded certificates. The existing
length gate enforces the original bound for each certificate it accepts. The
combined verifier rejects malformed pairs and applies conjunction or disjunction
to the two guarded results. For union, an empty certificate suffices on the
unused side.
-/

namespace OMA.S_opg_p_vs_np

open PackedVerifier

/-- Each exact-length bound contributes its share to the canonical packed witness. -/
noncomputable def packedWitnessBound (d e : ℕ) : Polynomial ℕ :=
  2 * (Polynomial.X ^ d + Polynomial.C d) + 1 + (Polynomial.X ^ e + Polynomial.C e)

/-- Pairing two witnesses within their own budgets stays within the packed budget. -/
theorem packedWitnessBound_le (d e : ℕ) (x u v : List Bool)
    (hu : u.length ≤ x.length ^ d + d) (hv : v.length ≤ x.length ^ e + e) :
    (encodeBitPair (u, v)).length ≤ (packedWitnessBound d e).eval x.length := by
  simp [packedWitnessBound, encodeBitPair_length]
  omega

/-- An accepting result on a packed witness comes from a successful canonical split. -/
private theorem packed_accept {R S : List Bool × List Bool → Bool}
    {combine : Bool → Bool → Bool} {x z : List Bool}
    (h : relation R S combine (x, z) = true) :
    ∃ u v, combine (R (x, u)) (S (x, v)) = true := by
  cases hz : unpack z with
  | none => simp [relation, hz] at h
  | some a =>
    obtain ⟨u, v⟩ := a
    exact ⟨u, v, by simpa [relation, hz] using h⟩

/-- Canonical NP is closed under pointwise intersection of Boolean languages. -/
theorem mem_NPClass_inter {L K : List Bool → Bool}
    (hL : L ∈ NPClass) (hK : K ∈ NPClass) :
    (fun x => L x && K x) ∈ NPClass := by
  obtain ⟨d, R, ⟨V⟩, lenL, specL⟩ := LengthGate.npClass_exactMonomial hL
  obtain ⟨e, S, ⟨W⟩, lenK, specK⟩ := LengthGate.npClass_exactMonomial hK
  refine ⟨packedWitnessBound d e, relation R S Bool.and, ⟨computes V W Bool.and⟩, fun x => ?_⟩
  change (L x && K x) = true ↔
    ∃ z, z.length ≤ (packedWitnessBound d e).eval x.length ∧ relation R S Bool.and (x, z) = true
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨hl, hk⟩
    obtain ⟨u, hu, hr⟩ := (specL x).mp hl
    obtain ⟨v, hv, hs⟩ := (specK x).mp hk
    exact ⟨encodeBitPair (u, v), packedWitnessBound_le d e x u v hu.le hv.le,
      by simp [relation, hr, hs]⟩
  · rintro ⟨z, _, hz⟩
    obtain ⟨u, v, h⟩ := packed_accept hz
    simp only [Bool.and_eq_true] at h
    obtain ⟨hr, hs⟩ := h
    exact ⟨(specL x).mpr ⟨u, lenL x u hr, hr⟩, (specK x).mpr ⟨v, lenK x v hs, hs⟩⟩

/-- Canonical NP is closed under pointwise union of Boolean languages. -/
theorem mem_NPClass_union {L K : List Bool → Bool}
    (hL : L ∈ NPClass) (hK : K ∈ NPClass) :
    (fun x => L x || K x) ∈ NPClass := by
  obtain ⟨d, R, ⟨V⟩, lenL, specL⟩ := LengthGate.npClass_exactMonomial hL
  obtain ⟨e, S, ⟨W⟩, lenK, specK⟩ := LengthGate.npClass_exactMonomial hK
  refine ⟨packedWitnessBound d e, relation R S Bool.or, ⟨computes V W Bool.or⟩, fun x => ?_⟩
  change (L x || K x) = true ↔
    ∃ z, z.length ≤ (packedWitnessBound d e).eval x.length ∧ relation R S Bool.or (x, z) = true
  rw [Bool.or_eq_true]
  constructor
  · rintro (hl | hk)
    · obtain ⟨u, hu, hr⟩ := (specL x).mp hl
      exact ⟨encodeBitPair (u, []), packedWitnessBound_le d e x u [] hu.le (Nat.zero_le _),
        by simp [relation, hr]⟩
    · obtain ⟨v, hv, hs⟩ := (specK x).mp hk
      exact ⟨encodeBitPair ([], v), packedWitnessBound_le d e x [] v (Nat.zero_le _) hv.le,
        by simp [relation, hs]⟩
  · rintro ⟨z, _, hz⟩
    obtain ⟨u, v, h⟩ := packed_accept hz
    simp only [Bool.or_eq_true] at h
    exact h.imp (fun hr => (specL x).mpr ⟨u, lenL x u hr, hr⟩)
      (fun hs => (specK x).mpr ⟨v, lenK x v hs, hs⟩)

end OMA.S_opg_p_vs_np

#print axioms OMA.S_opg_p_vs_np.packedWitnessBound_le
#print axioms OMA.S_opg_p_vs_np.mem_NPClass_inter
#print axioms OMA.S_opg_p_vs_np.mem_NPClass_union

