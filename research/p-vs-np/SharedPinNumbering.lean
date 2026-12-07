import FinalPinNumbering

/-!
# Shared initial and final pin numbering

AI agents by Baris Ari

Extend the accepting-row prefix with the three Boolean input values at each row-zero
input cell. An overlapping atom keeps its final ID. Completing this prefix gives an
executable index and inverse lookup over the whole typed tableau.
-/

namespace OMA.S_opg_p_vs_np.FinalEmitter

open Function TM2Tableau TM2MultistackCnf

variable {K Λ σ : Type} {Γ : K → Type} {n w : ℕ}
variable (A : Alphabet Γ Λ σ) (r : Row Γ Λ σ w) (k : K) (c : Fin 3 → Option (Γ k))

/-- The row-zero input atom for one cell and value code. -/
def initialAtom (i : Fin w) (s : Fin 3) : Atom Γ Λ σ n w := rowVars 0 (.cell k i) (c s)

/-- The input atoms in cell-major, value-minor order. -/
def initialAtoms : List (Atom Γ Λ σ n w) :=
  List.ofFn fun j : Fin (w * 3) => initialAtom k c j.divNat j.modNat

private theorem initialAtoms_nodup (hc : Injective c) :
    (initialAtoms (Λ := Λ) (σ := σ) (n := n) (w := w) k c).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j e
  apply finProdFinEquiv.symm.injective
  change (i.divNat, i.modNat) = (j.divNat, j.modNat)
  have hs := congrArg Prod.snd e
  have hcell := Slot.cell.inj (congrArg Sigma.fst hs) |>.2
  exact Prod.ext hcell (hc (eq_of_heq (Sigma.mk.inj hs).2))

private theorem initialAtoms_address (i : Fin w) (s : Fin 3) :
    (initialAtoms (Λ := Λ) (σ := σ) (n := n) k c)[3 * i.val + s.val]'(by
      simp [initialAtoms]
      omega) = initialAtom k c i s := by
  simp only [initialAtoms, List.getElem_ofFn]
  apply congrArg₂ (initialAtom k c)
  · exact Fin.ext (show (3 * i.val + s.val) / 3 = i.val by omega)
  · exact Fin.ext (show (3 * i.val + s.val) % 3 = s.val by omega)

/-- Row zero is disjoint from the final row when the tableau has a transition. -/
theorem initialAtoms_disjoint (hn : 0 < n) :
    List.Disjoint (pinAtoms A (n := n) r) (initialAtoms (w := w) k c) := by
  intro a ha hb
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, h⟩ := List.mem_ofFn.mp hb
  exact (Nat.ne_of_gt hn) (congrArg (fun a => a.1.val) h).symm

/-- At time zero exactly the accepting value in an input cell can coincide with its final pin. -/
theorem initialAtom_mem_final_zero (i : Fin w) (s : Fin 3) :
    initialAtom (n := 0) k c i s ∈ pinAtoms A r ↔ c s = r.stack k i := by
  constructor
  · intro hp
    obtain ⟨slot, _, e⟩ := List.mem_map.mp hp
    have he : slot = .cell k i := congrArg (fun a => a.2.1) e
    subst slot
    exact (eq_of_heq (Sigma.mk.inj (congrArg Prod.snd e)).2).symm
  · intro hv
    exact List.mem_map.mpr ⟨.cell k i, mem_slots A _, by
      simp only [pinAtom, initialAtom, rowVars, value, hv]
      rfl⟩

variable [DecidableEq K] [DecidableEq Λ] [DecidableEq σ] [∀ j, DecidableEq (Γ j)]

/-- Start with the final pins, then append the initial atoms absent from those pins. -/
def sharedPrefix : List (Atom Γ Λ σ n w) :=
  let p := pinAtoms A r
  p ++ (initialAtoms k c).filter (fun a => decide (a ∉ p))

private theorem sharedPrefix_nodup (h : A.keys.Nodup) (hc : Injective c) :
    (sharedPrefix A (n := n) r k c).Nodup := by
  refine List.nodup_append'.mpr ⟨pinAtoms_nodup A h r,
    (initialAtoms_nodup k c hc).filter _, ?_⟩
  intro a ha hb
  exact (of_decide_eq_true (List.mem_filter.mp hb).2) ha

/-- Enumerate all typed atoms, with final pins followed by the remaining initial priorities. -/
def sharedEnumeration : List (Atom Γ Λ σ n w) := completeEnumeration A (sharedPrefix A r k c)

/-- The shared enumeration contains every typed atom. -/
theorem mem_sharedEnumeration (a : Atom Γ Λ σ n w) :
    a ∈ sharedEnumeration A r k c := mem_completeEnumeration A _ a

/-- Unique stack keys and Boolean codes make the shared list duplicate-free. -/
theorem sharedEnumeration_nodup (h : A.keys.Nodup) (hc : Injective c) :
    (sharedEnumeration A (n := n) r k c).Nodup :=
  completeEnumeration_nodup A (sharedPrefix_nodup A r k c h hc)

/-- Compute the shared dense identifier of any typed atom. -/
def sharedIndex (a : Atom Γ Λ σ n w) : ℕ := (sharedEnumeration A r k c).idxOf a

/-- Searching for an atom and looking up an in-range ID are inverse computations. -/
def sharedEquiv (h : A.keys.Nodup) (hc : Injective c) :
    Atom Γ Λ σ n w ≃ Fin (sharedEnumeration A (n := n) r k c).length :=
  completeEquiv A (sharedPrefix_nodup A r k c h hc)

/-- If an initial atom is also a final pin, its final ID takes precedence. -/
theorem sharedIndex_of_mem_final {a : Atom Γ Λ σ n w} (ha : a ∈ pinAtoms A r) :
    sharedIndex A r k c a = index A r a := by
  have hp : a ∈ sharedPrefix A r k c := List.mem_append_left _ ha
  rw [sharedIndex, sharedEnumeration, idxOf_completeEnumeration_of_mem A hp, sharedPrefix,
    List.idxOf_append_of_mem ha, index, enumeration, idxOf_completeEnumeration_of_mem A ha]

/-- The final units have exactly the existing emitter's IDs and order. -/
theorem number_shared_pinRow (h : A.keys.Nodup) :
    number (sharedIndex A r k c) (pinRow A (rowVars (Fin.last n)) r) =
      units 0 (2 + A.keys.length * w) := by
  apply number_pinRow_of_index A r
  intro i
  rw [sharedIndex_of_mem_final A r k c (List.getElem_mem i.isLt), index_get_pin A h r]

/-- Disjoint priority lists give the old input ID plus the length of the final prefix. -/
theorem sharedIndex_initial (hn : 0 < n) (hc : Injective c) (i : Fin w) (s : Fin 3) :
    sharedIndex A r k c (initialAtom (n := n) k c i s) =
      (2 + A.keys.length * w) + (3 * i.val + s.val) := by
  have disj := initialAtoms_disjoint (w := w) A r k c hn
  have hf : (initialAtoms (n := n) (w := w) k c).filter
      (fun a => decide (a ∉ pinAtoms A r)) = initialAtoms k c :=
    List.filter_eq_self.mpr fun _ ha => decide_eq_true (fun hp => disj hp ha)
  have hi := initialAtoms_address (Λ := Λ) (σ := σ) (n := n) k c i s
  have ha : initialAtom (n := n) k c i s ∈ initialAtoms k c := hi ▸ List.getElem_mem _
  rw [sharedIndex, sharedEnumeration, completeEnumeration, sharedPrefix, hf,
    List.idxOf_append_of_mem (List.mem_append_right _ ha), List.idxOf_append,
    if_neg (fun hz => disj hz ha), ← hi, (initialAtoms_nodup k c hc).idxOf_getElem,
    pinAtoms_length, Nat.add_comm]

end OMA.S_opg_p_vs_np.FinalEmitter
