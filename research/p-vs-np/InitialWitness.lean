import TM2FiniteAlphabet
import TM2Control

/-!
# Initial witness clauses for the finite multi-stack tableau

AI agents by Baris Ari

The input stack is one-hot over the two input bits and the empty marker. The existing
bounded-suffix block fixes the framed instance and makes empty markers propagate to the
right. Unit clauses give the remaining row-zero atoms their exact initial values.
-/

namespace OMA.S_opg_p_vs_np.InitialWitness

open Turing Computability TM2Tableau TM2FiniteAlphabet
open Function (update)

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

variable {R : List Bool × List Bool → Bool}
variable (M : TM2ComputableInPolyTime encodeBitPair encodeBool R)
variable {n w : ℕ}

abbrev VerifierAtom (n w : ℕ) := Atom (verifierAlphabet M) n w
abbrev VerifierRow (w : ℕ) := FiniteRow (verifierAlphabet M) w

/-- The verifier's two input symbols belong to the supported input alphabet. -/
def bitSymbol (b : Bool) : ↥(verifierAlphabet M M.tm.k₀) :=
  ⟨M.inputAlphabet.symm b, verifier_init_supported M [b] M.tm.k₀ _ (by simp [initList])⟩

/-- Encode a Boolean input cell, preserving the empty marker. -/
def bitCell (v : Option Bool) : Cell (verifierAlphabet M M.tm.k₀) :=
  v.map (bitSymbol M)

/-- Every supported input cell is either empty or the image of a unique Boolean. -/
def inputCellEquiv : Option Bool ≃ Cell (verifierAlphabet M M.tm.k₀) where
  toFun := bitCell M
  invFun := Option.map (fun v => M.inputAlphabet v.val)
  left_inv v := by cases v <;> simp [bitCell, bitSymbol]
  right_inv v := by cases v <;> simp [bitCell, bitSymbol]

/-- Atom denoting a particular value in a particular stack cell. -/
def cellAtom (t : Fin (n + 1)) (k : M.tm.K) (i : Fin w) (c : Cell (verifierAlphabet M k)) :
    VerifierAtom M n w :=
  (t, .inr (.inr ⟨k, i, c⟩))

/-- Row-zero atom family for the Boolean input stack. -/
def inputAtom (n w : ℕ) (i : Fin w) (v : Option Bool) : VerifierAtom M n w :=
  cellAtom M 0 M.tm.k₀ i (bitCell M v)

/-- An assignment realises one finite row at a given tableau time. -/
def Realises (a : VerifierAtom M n w → Bool) (t : Fin (n + 1)) (r : VerifierRow M w) : Prop :=
  (∀ q, a (t, .inl q) = true ↔ r.1 = q) ∧
  (∀ v, a (t, .inr (.inl v)) = true ↔ r.2.1 = v) ∧
  ∀ k i c, a (cellAtom M t k i c) = true ↔ r.2.2 k i = c

/-- The padded initial configuration associated with a complete Boolean input word. -/
noncomputable def initialRow (w : ℕ) (bits : List Bool) : VerifierRow M w :=
  letI := M.tm.kDecidableEq
  ⟨some M.tm.main, M.tm.initialState,
    update (fun _ _ => none) M.tm.k₀ (fun i => bitCell M bits[i.val]?)⟩

/-- The designated stack contains the encoded input and its padding. -/
private theorem initialRow_input (bits : List Bool) (i : Fin w) :
    (initialRow M w bits).2.2 M.tm.k₀ i = bitCell M bits[i.val]? := by
  simp [initialRow]

/-- Every other stack is empty in the initial row. -/
private theorem initialRow_aux (bits : List Bool) {k : M.tm.K} (hk : k ≠ M.tm.k₀)
    (i : Fin w) : (initialRow M w bits).2.2 k i = none := by
  simp [initialRow, Function.update_of_ne hk]

/-- The finite initial row has precisely the existing tableau's packed representation. -/
theorem erase_initialRow (w : ℕ) (bits : List Bool) :
    erase (initialRow M w bits) = pack w (initList M.tm (bits.map M.inputAlphabet.symm)) := by
  change (⟨some M.tm.main, M.tm.initialState,
    fun k i => ((initialRow M w bits).2.2 k i).map Subtype.val⟩ : Row _ _ _ _) =
      ⟨some M.tm.main, M.tm.initialState,
        fun k => window w ((initList M.tm (bits.map M.inputAlphabet.symm)).stk k)⟩
  congr 1
  funext k i
  by_cases hk : k = M.tm.k₀
  · subst k
    have hs : (initList M.tm (bits.map M.inputAlphabet.symm)).stk M.tm.k₀ =
        bits.map M.inputAlphabet.symm := by simp [initList]
    rw [initialRow_input, hs]
    simp only [window, List.getElem?_map, bitCell, Option.map_map]
    rfl
  · simp [initialRow_aux M bits hk, window, initList, hk]

/-- Force the truth value of each fixed atom; input-stack atoms are handled separately. -/
noncomputable def fixedValue : RowAtom (verifierAlphabet M) w → Option Bool := by
  classical
  exact fun
    | .inl q => some (decide (some M.tm.main = q))
    | .inr (.inl v) => some (decide (M.tm.initialState = v))
    | .inr (.inr ⟨k, _, c⟩) => if k = M.tm.k₀ then none else some (decide (none = c))

/-- Unit clauses for the start label, initial register and empty auxiliary stacks. -/
noncomputable def fixedClauses (n w : ℕ) : Clauses (VerifierAtom M n w) :=
  (Finset.univ : Finset (RowAtom (verifierAlphabet M) w)).toList.filterMap fun z =>
    (fixedValue M z).map fun v => [((0, z), v)]

/-- The fixed block imposes exactly the specified units. -/
private theorem holds_fixedClauses (a : VerifierAtom M n w → Bool) :
    Holds a (fixedClauses M n w) ↔ ∀ z v, fixedValue M z = some v → a (0, z) = v := by
  have mem (c : List (VerifierAtom M n w × Bool)) :
      c ∈ fixedClauses M n w ↔
        ∃ z v, fixedValue M z = some v ∧ [((0, z), v)] = c := by
    simp only [fixedClauses, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
      Option.map_eq_some_iff]
  constructor
  · intro h z v hz
    exact (holds_unit a ((0, z), v)).mp fun _ hc =>
      h _ (mem _ |>.mpr ⟨z, v, hz, (List.mem_singleton.mp hc).symm⟩)
  · intro h c hc
    obtain ⟨z, v, hz, rfl⟩ := (mem _).mp hc
    exact ⟨((0, z), v), by simp, h z v hz⟩

private def inputValues : List (Option Bool) := [none, some false, some true]

/-- The three input values cover the optional Boolean type. -/
private theorem mem_inputValues (v : Option Bool) : v ∈ inputValues := by
  cases v with
  | none => simp [inputValues]
  | some b => cases b <;> simp [inputValues]

/-- One-hot input cells with the canonical framed prefix and a bounded free suffix. -/
noncomputable def inputClauses (n w : ℕ) (x : List Bool) (b : ℕ) :
    Clauses (VerifierAtom M n w) :=
  windowClauses inputValues (inputAtom M n w) ++
    TM2Control.initialClauses (inputAtom M n w) (encodeBitsWithEnd x) b

/-- The input block yields exactly a framed instance and a bounded witness window. -/
private theorem holds_inputClauses (a : VerifierAtom M n w → Bool) (x : List Bool) (b : ℕ)
    (hw : (encodeBitsWithEnd x).length + b ≤ w) :
    Holds a (inputClauses M n w x b) ↔
      ∃ u : List Bool, u.length ≤ b ∧
        TM2Tableau.Realises a (inputAtom M n w) (window w (encodeBitPair (x, u))) := by
  rw [inputClauses, holds_append, holds_windowClauses _ _ _ mem_inputValues]
  constructor
  · rintro ⟨⟨r, hr⟩, h⟩
    obtain ⟨u, hu, _, rfl⟩ :=
      (TM2Control.holds_initialClauses hr (by omega) b).mp h
    exact ⟨u, hu, hr⟩
  · rintro ⟨u, hu, hr⟩
    refine ⟨⟨_, hr⟩, (TM2Control.holds_initialClauses hr (by omega) b).mpr ?_⟩
    exact ⟨u, hu, by simp only [List.length_append]; omega, rfl⟩

/-- The complete row-zero block over the existing tableau atoms. -/
noncomputable def initialClauses (n w : ℕ) (x : List Bool) (b : ℕ) :
    Clauses (VerifierAtom M n w) :=
  fixedClauses M n w ++ inputClauses M n w x b

/-- Pinning a Boolean to a decision is equivalent to specifying when it is true. -/
private theorem eq_decide_iff (a : Bool) (p : Prop) [Decidable p] :
    a = decide p ↔ (a = true ↔ p) := by
  cases a <;> simp

/-- Every model realises exactly a padded canonical input for some bounded Boolean witness. -/
theorem holds_initialClauses (a : VerifierAtom M n w → Bool) (x : List Bool) (b : ℕ)
    (hw : (encodeBitsWithEnd x).length + b ≤ w) :
    Holds a (initialClauses M n w x b) ↔
      ∃ u : List Bool, u.length ≤ b ∧ Realises M a 0 (initialRow M w (encodeBitPair (x, u))) := by
  classical
  rw [initialClauses, holds_append, holds_fixedClauses, holds_inputClauses M a x b hw]
  constructor
  · rintro ⟨hf, u, hu, hi⟩
    refine ⟨u, hu, ?_, ?_, ?_⟩
    · intro q
      exact (eq_decide_iff ..).mp (hf (.inl q) _ rfl)
    · intro v
      exact (eq_decide_iff ..).mp (hf (.inr (.inl v)) _ rfl)
    · intro k i c
      by_cases hk : k = M.tm.k₀
      · subst k
        obtain ⟨v, rfl⟩ := (inputCellEquiv M).surjective c
        rw [initialRow_input]
        change a (inputAtom M n w i v) = true ↔ bitCell M _ = bitCell M v
        exact (hi i v).trans (inputCellEquiv M).injective.eq_iff.symm
      · rw [initialRow_aux M _ hk]
        exact (eq_decide_iff ..).mp (hf (.inr (.inr ⟨k, i, c⟩)) _
          (by simp [fixedValue, hk]))
  · rintro ⟨u, hu, hq, hs, hc⟩
    refine ⟨?_, u, hu, fun i v => ?_⟩
    · intro z v hv
      cases z with
      | inl q =>
        simp only [fixedValue, Option.some.injEq] at hv
        exact ((eq_decide_iff ..).mpr (hq q)).trans hv
      | inr z =>
        cases z with
        | inl s =>
          simp only [fixedValue, Option.some.injEq] at hv
          exact ((eq_decide_iff ..).mpr (hs s)).trans hv
        | inr z =>
          obtain ⟨k, i, c⟩ := z
          by_cases hk : k = M.tm.k₀
          · simp [fixedValue, hk] at hv
          · simp only [fixedValue, if_neg hk, Option.some.injEq] at hv
            have hcell := hc k i c
            rw [initialRow_aux M _ hk] at hcell
            exact ((eq_decide_iff ..).mpr hcell).trans hv
    · have hcell := hc M.tm.k₀ i (bitCell M v)
      rw [initialRow_input] at hcell
      exact hcell.trans (inputCellEquiv M).injective.eq_iff

/-- Forgetting alphabet membership certificates preserves and reflects finite row equality. -/
theorem erase_injective : Function.Injective (erase (A := verifierAlphabet M) (w := w)) := by
  rintro ⟨q, v, s⟩ ⟨q', v', s'⟩ h
  have hq : q = q' := congrArg Row.label h
  have hv : v = v' := congrArg Row.state h
  have hs : s = s' := by
    funext k i
    exact Option.map_injective Subtype.val_injective (congrArg (fun r => r.stack k i) h)
  subst q' v' s'
  rfl

/-- Initial-row models match the packed endpoints used by the finite tableau checker. -/
theorem holds_initialClauses_packed (a : VerifierAtom M n w → Bool) (x : List Bool) (b : ℕ)
    (hw : (encodeBitsWithEnd x).length + b ≤ w) :
    Holds a (initialClauses M n w x b) ↔
      ∃ u : List Bool, u.length ≤ b ∧ ∃ r : VerifierRow M w,
        Realises M a 0 r ∧ erase r =
          pack w (initList M.tm ((encodeBitPair (x, u)).map M.inputAlphabet.symm)) := by
  rw [holds_initialClauses M a x b hw]
  constructor
  · rintro ⟨u, hu, hr⟩
    exact ⟨u, hu, _, hr, erase_initialRow M w _⟩
  · rintro ⟨u, hu, r, hr, he⟩
    exact ⟨u, hu, (erase_injective M (he.trans (erase_initialRow M w _).symm)) ▸ hr⟩

/-- A finite row can be realised by an assignment to the tableau atoms. -/
theorem exists_assignment (r : VerifierRow M w) (t : Fin (n + 1)) :
    ∃ a : VerifierAtom M n w → Bool, Realises M a t r := by
  classical
  let a : VerifierAtom M n w → Bool := fun (j, z) => j == t &&
    match z with
    | .inl q => decide (r.1 = q)
    | .inr (.inl v) => decide (r.2.1 = v)
    | .inr (.inr ⟨k, i, c⟩) => decide (r.2.2 k i = c)
  exact ⟨a, by simp [Realises, a, cellAtom]⟩

/-- Every witness within the cap, including empty and full-length words, gives a model. -/
theorem witness_has_model (x u : List Bool) (b : ℕ)
    (hw : (encodeBitsWithEnd x).length + b ≤ w) (hu : u.length ≤ b) :
    ∃ a : VerifierAtom M n w → Bool, Holds a (initialClauses M n w x b) ∧
      Realises M a 0 (initialRow M w (encodeBitPair (x, u))) := by
  obtain ⟨a, ha⟩ := exists_assignment M (initialRow M w (encodeBitPair (x, u))) 0
  exact ⟨a, (holds_initialClauses M a x b hw).mpr ⟨u, hu, ha⟩, ha⟩

/-- The initial block composes with any clauses over the existing tableau atoms. -/
theorem sat_with_initialClauses_iff (x : List Bool) (b : ℕ)
    (hw : (encodeBitsWithEnd x).length + b ≤ w) (rest : Clauses (VerifierAtom M n w)) :
    CnfSat.sat (CnfSat.encodeFormula (number unaryIndex (initialClauses M n w x b ++ rest))) ↔
      ∃ a : VerifierAtom M n w → Bool, Holds a rest ∧
        ∃ u : List Bool, u.length ≤ b ∧ Realises M a 0 (initialRow M w (encodeBitPair (x, u))) := by
  simp only [sat_unaryIndex_iff M.tm, holds_append, holds_initialClauses M _ x b hw, and_comm]

/-- The uniform verifier tableau has room for the full framed input and witness cap. -/
theorem verifier_room (x : List Bool) (b n : ℕ) :
    (encodeBitsWithEnd x).length + b ≤
      TM2Multistack.tableauWidth M.tm n b ((encodeBitsWithEnd x).map M.inputAlphabet.symm)
        ((encodeBool true).map M.outputAlphabet.symm) := by
  simp only [TM2Multistack.tableauWidth, List.length_map]
  exact (Nat.le_add_right ..).trans (le_max_left ..)

section Size

/-- A uniform block size gives a linear bound for concatenation. -/
private theorem flatMap_count {α β : Type} (xs : List α) (f : α → List β) (c : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ c) : (xs.flatMap f).length ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [List.flatMap_cons, Nat.add_mul, Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- There is at most one unit per row-zero atom. -/
private theorem fixedClauses_count_le (n w : ℕ) :
    (fixedClauses M n w).length ≤ atomCount M.tm (verifierAlphabet M) 0 w := by
  have hcard : Fintype.card (RowAtom (verifierAlphabet M) w) =
      atomCount M.tm (verifierAlphabet M) 0 w := by
    simpa [Atom, Fintype.card_prod] using atom_card M.tm (verifierAlphabet M) 0 w
  unfold fixedClauses
  refine (List.length_filterMap_le _ _).trans ?_
  simpa using hcard.le

/-- Every fixed clause is a unit. -/
private theorem fixedClauses_width_le {c : List (VerifierAtom M n w × Bool)}
    (hc : c ∈ fixedClauses M n w) : c.length ≤ 3 := by
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp hc
  obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hz
  simp

/-- Each input coordinate contributes at most seven one-hot clauses and two constraints. -/
private theorem inputClauses_count_le (n w : ℕ) (x : List Bool) (b : ℕ) :
    (inputClauses M n w x b).length ≤ 9 * w := by
  have hone : (windowClauses inputValues (inputAtom M n w)).length ≤ w * 7 := by
    simpa only [windowClauses, List.length_finRange] using
      flatMap_count (List.finRange w) (fun i => oneHot inputValues (inputAtom M n w i)) 7
        (fun _ _ => by change 7 ≤ 7; exact le_rfl)
  have hholes : (TM2Control.noHoleClauses (inputAtom M n w)).length ≤ w := by
    cases w with
    | zero => simp [TM2Control.noHoleClauses]
    | succ d =>
      exact (flatMap_count (List.finRange d) _ 1
        (fun _ _ => by simp [TM2Tableau.guard, unit])).trans (by simp)
  have hpins : ((List.finRange w).flatMap fun i =>
      if i.val < (encodeBitsWithEnd x).length
      then unit (inputAtom M n w i (encodeBitsWithEnd x)[i.val]?, true)
      else if (encodeBitsWithEnd x).length + b ≤ i.val
        then unit (inputAtom M n w i none, true) else []).length ≤ w := by
    simpa only [List.length_finRange, Nat.mul_one] using
      flatMap_count (List.finRange w) _ 1 (fun i _ => by
        split
        · simp [unit]
        · split <;> simp [unit])
  simp only [inputClauses, TM2Control.initialClauses, List.length_append]
  omega

/-- Input clauses have width at most three, with the maximum attained by one-hot existence. -/
private theorem inputClauses_width_le (x : List Bool) (b : ℕ)
    {c : List (VerifierAtom M n w × Bool)} (hc : c ∈ inputClauses M n w x b) :
    c.length ≤ 3 := by
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hc
    rcases List.mem_cons.mp hi with rfl | ht
    · simp [inputValues]
    · obtain ⟨_, _, hp⟩ := List.mem_flatMap.mp ht
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      simp
  · rcases List.mem_append.mp hc with hh | hp
    · cases w with
      | zero => simp [TM2Control.noHoleClauses] at hh
      | succ d =>
        obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp hh
        simp [TM2Tableau.guard, unit] at hi
        subst c
        simp
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
      split at hi
      · obtain rfl := List.mem_singleton.mp hi
        simp
      · split at hi
        · obtain rfl := List.mem_singleton.mp hi
          simp
        · simp at hi

/-- A row's worth of fixed units and at most nine clauses per input cell suffice. -/
theorem initialClauses_count_le (n w : ℕ) (x : List Bool) (b : ℕ) :
    (initialClauses M n w x b).length ≤ atomCount M.tm (verifierAlphabet M) 0 w + 9 * w := by
  simpa only [initialClauses, List.length_append] using
    Nat.add_le_add (fixedClauses_count_le M n w) (inputClauses_count_le M n w x b)

/-- Every initial clause has at most three literals, independently of the machine. -/
theorem initialClauses_width_le (x : List Bool) (b : ℕ)
    {c : List (VerifierAtom M n w × Bool)} (hc : c ∈ initialClauses M n w x b) :
    c.length ≤ 3 :=
  (List.mem_append.mp hc).elim (fixedClauses_width_le M) (inputClauses_width_le M x b)

/-- Unary encoding size is polynomial in the time and width, with no extra atoms. -/
theorem encodedInitial_length_le (n w : ℕ) (x : List Bool) (b : ℕ) :
    (CnfSat.encodeFormula (number unaryIndex (initialClauses M n w x b))).length ≤
      (atomCount M.tm (verifierAlphabet M) 0 w + 9 * w) *
        (3 * (atomCount M.tm (verifierAlphabet M) n w + 3) + 1) :=
  (unary_encoded_length_le M.tm _ (fun _ => initialClauses_width_le M x b)).trans
    (Nat.mul_le_mul_right _ (initialClauses_count_le M n w x b))

end Size

#print axioms erase_initialRow
#print axioms holds_initialClauses
#print axioms erase_injective
#print axioms holds_initialClauses_packed
#print axioms exists_assignment
#print axioms witness_has_model
#print axioms sat_with_initialClauses_iff
#print axioms verifier_room
#print axioms initialClauses_count_le
#print axioms initialClauses_width_le
#print axioms encodedInitial_length_le

end OMA.S_opg_p_vs_np.InitialWitness
