import TM2Multistack

/-!
# Finite typed alphabets for the Mathlib TM2 verifier tableau

AI agents by Baris Ari

A push can read only the finite register. Collect the push functions for each target stack
from all labelled statements, including both branches, and enumerate their images. Add
the two endpoint alphabets. Induction on statements proves preservation, and induction
on execution carries it through the padded tableau.
-/

namespace OMA.S_opg_p_vs_np.TM2FiniteAlphabet

open Function Turing Computability TM2Tableau TM2Multistack
open scoped BigOperators

section Support

variable {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K]

/-- The push functions for a particular stack, with one entry per syntactic push site. -/
def pushFns (k : K) : TM2.Stmt Γ Λ σ → List (σ → Γ k)
  | .push j f q => if h : j = k then (h ▸ f) :: pushFns k q else pushFns k q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushFns k q
  | .branch _ q r => pushFns k q ++ pushFns k r
  | .goto _ | .halt => []

/-- Each symbol currently on a stack belongs to its typed alphabet. -/
def Supported (A : ∀ k, Finset (Γ k)) (s : ∀ k, List (Γ k)) : Prop :=
  ∀ k a, a ∈ s k → a ∈ A k

/-- Replacing one stack by a supported list preserves support of the entire family. -/
private theorem supported_update {A : ∀ k, Finset (Γ k)} {s : ∀ k, List (Γ k)}
    (hs : Supported A s) (j : K) {l : List (Γ j)} (hl : ∀ a ∈ l, a ∈ A j) :
    Supported A (update s j l) := by
  intro k a ha
  by_cases h : k = j
  · subst k
    exact hl a (by simpa using ha)
  · exact hs k a (by simpa [Function.update_of_ne h] using ha)

/-- Every primitive and every intermediate stack update preserves support. -/
theorem stepAux_supported {A : ∀ k, Finset (Γ k)} (q : TM2.Stmt Γ Λ σ)
    (hq : ∀ k f, f ∈ pushFns k q → ∀ v, f v ∈ A k)
    (v : σ) (s : ∀ k, List (Γ k)) (hs : Supported A s) :
    Supported A (TM2.stepAux q v s).stk := by
  induction q generalizing v s with
  | push j f q ih =>
    simp only [TM2.stepAux]
    refine ih (fun k g hg => hq k g ?_) _ _ (supported_update hs j ?_)
    · by_cases h : j = k <;> simp [pushFns, h, hg]
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hq j f (by simp [pushFns]) v
      · exact hs j a ha
  | peek j f q ih => exact ih hq _ _ hs
  | pop j f q ih =>
    exact ih hq _ _ (supported_update hs j (fun a ha => hs j a (List.tail_subset _ ha)))
  | load f q ih => exact ih hq _ _ hs
  | branch f q r ihq ihr =>
    cases h : f v with
    | false =>
      simpa [TM2.stepAux, h] using ihr (fun k g hg => hq k g (by simp [pushFns, hg])) v s hs
    | true =>
      simpa [TM2.stepAux, h] using ihq (fun k g hg => hq k g (by simp [pushFns, hg])) v s hs
  | goto => exact hs
  | halt => exact hs

end Support

variable (tm : FinTM2)

/-- Push sites for stack k across the finite control program. -/
noncomputable def machinePushFns (k : tm.K) : List (tm.σ → tm.Γ k) :=
  (@Finset.univ tm.Λ tm.ΛFin).toList.flatMap fun q => pushFns k (tm.m q)

/-- All register values applied to each push function, with duplicates allowed. -/
noncomputable def pushValues (k : tm.K) : List (tm.Γ k) :=
  (machinePushFns tm k).flatMap fun f => (@Finset.univ tm.σ tm.σFin).toList.map f

/-- The seed and the ranges of all push functions give a finite alphabet for each stack. -/
noncomputable def alphabet (seed : ∀ k, Finset (tm.Γ k)) (k : tm.K) : Finset (tm.Γ k) := by
  classical
  exact seed k ∪ (pushValues tm k).toFinset

/-- For each stack, there is at most one new symbol per push site and register value. -/
theorem alphabet_card_le (seed : ∀ k, Finset (tm.Γ k)) (k : tm.K) :
    (alphabet tm seed k).card ≤ (seed k).card +
      (machinePushFns tm k).length * @Fintype.card tm.σ tm.σFin := by
  classical
  have hlen : ∀ fs : List (tm.σ → tm.Γ k),
      (fs.flatMap fun f => (@Finset.univ tm.σ tm.σFin).toList.map f).length =
        fs.length * @Fintype.card tm.σ tm.σFin := by
    intro fs
    induction fs with
    | nil => simp
    | cons f fs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  exact (Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((List.toFinset_card_le _).trans_eq (hlen _)) _)

/-- Every entry of every push table lands in its supported stack alphabet. -/
theorem push_mem_alphabet (seed : ∀ k, Finset (tm.Γ k)) (q : tm.Λ) (k : tm.K)
    {f : tm.σ → tm.Γ k} (hf : f ∈ pushFns k (tm.m q)) (v : tm.σ) :
    f v ∈ alphabet tm seed k := by
  classical
  apply Finset.mem_union_right
  rw [List.mem_toFinset, pushValues, List.mem_flatMap]
  refine ⟨f, List.mem_flatMap.mpr ⟨q, by simp, hf⟩, List.mem_map.mpr ⟨v, by simp, rfl⟩⟩

/-- A live Mathlib step preserves every stack's finite symbol support. -/
theorem step_supported (seed : ∀ k, Finset (tm.Γ k)) {a b : tm.Cfg}
    (ha : Supported (alphabet tm seed) a.stk) (h : tm.step a = some b) :
    Supported (alphabet tm seed) b.stk := by
  rcases a with ⟨_ | q, v, s⟩
  · contradiction
  · change some (TM2.stepAux (tm.m q) v s) = some b at h
    rw [← Option.some.inj h]
    exact stepAux_supported (tm.m q) (fun k f hf => push_mem_alphabet tm seed q k hf) v s ha

/-- The totalised step preserves support, including a halted configuration. -/
theorem padded_step_supported (seed : ∀ k, Finset (tm.Γ k)) {a : tm.Cfg}
    (ha : Supported (alphabet tm seed) a.stk) :
    Supported (alphabet tm seed) (padded tm.step a).stk := by
  cases h : tm.step a with
  | none =>
    rw [padded, h]
    exact ha
  | some b =>
    rw [padded, h]
    exact step_supported tm seed ha h

/-- Halt padding and any number of whole statements preserve support. -/
theorem padded_iterate_supported (seed : ∀ k, Finset (tm.Γ k)) {a : tm.Cfg}
    (ha : Supported (alphabet tm seed) a.stk) (i : ℕ) :
    Supported (alphabet tm seed) (((padded tm.step)^[i]) a).stk := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    rw [iterate_succ_apply']
    exact padded_step_supported tm seed ih

/-- The initial configuration is supported once its input symbols are supported. -/
theorem init_supported (A : ∀ k, Finset (tm.Γ k)) (input : List (tm.Γ tm.k₀))
    (hi : ∀ a ∈ input, a ∈ A tm.k₀) : Supported A (initList tm input).stk := by
  intro k a ha
  by_cases hk : k = tm.k₀
  · subst k
    exact hi a (by simpa [initList] using ha)
  · simp [initList, hk] at ha

/-- The exact halt configuration is supported once its output symbols are supported. -/
theorem halt_supported (A : ∀ k, Finset (tm.Γ k)) (output : List (tm.Γ tm.k₁))
    (ho : ∀ a ∈ output, a ∈ A tm.k₁) : Supported A (haltList tm output).stk := by
  intro k a ha
  by_cases hk : k = tm.k₁
  · subst k
    exact ho a (by simpa [haltList] using ha)
  · simp [haltList, hk] at ha

/-- Seed the designated stack with the two images of a Boolean alphabet. -/
noncomputable def bitsAt (j : tm.K) (f : Bool → tm.Γ j) : ∀ k, Finset (tm.Γ k) := by
  classical
  exact update (fun _ => ∅) j (Finset.univ.image f)

/-- Both Boolean symbols belong to the seed of their designated stack. -/
private theorem bit_mem_bitsAt (j : tm.K) (f : Bool → tm.Γ j) (v : Bool) :
    f v ∈ bitsAt tm j f j := by
  classical
  cases v <;> simp [bitsAt]

/-- No seed symbols occur outside their designated stack. -/
private theorem bitsAt_card_le (j : tm.K) (f : Bool → tm.Γ j) (k : tm.K) :
    (bitsAt tm j f k).card ≤ if k = j then 2 else 0 := by
  classical
  by_cases h : k = j
  · subst k
    simpa [bitsAt] using (Finset.card_image_le (s := (Finset.univ : Finset Bool)) (f := f))
  · simp [bitsAt, h]

section Verifier

variable {R : List Bool × List Bool → Bool}
variable (M : TM2ComputableInPolyTime encodeBitPair encodeBool R)

/-- Include the input and output Boolean alphabets, even for an always-rejecting verifier. -/
noncomputable def verifierSeed (k : M.tm.K) : Finset (M.tm.Γ k) := by
  classical
  exact bitsAt M.tm M.tm.k₀ M.inputAlphabet.symm k ∪
    bitsAt M.tm M.tm.k₁ M.outputAlphabet.symm k

/-- The verifier's finite symbol alphabet at each stack. -/
noncomputable abbrev verifierAlphabet := alphabet M.tm (verifierSeed M)

/-- Input and output need at most two seed symbols each, and may share the same stack. -/
theorem verifierAlphabet_card_le (k : M.tm.K) :
    (verifierAlphabet M k).card ≤
      (if k = M.tm.k₀ then 2 else 0) + (if k = M.tm.k₁ then 2 else 0) +
        (machinePushFns M.tm k).length * @Fintype.card M.tm.σ M.tm.σFin := by
  classical
  exact (alphabet_card_le M.tm (verifierSeed M) k).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      (bitsAt_card_le M.tm M.tm.k₀ M.inputAlphabet.symm k)
      (bitsAt_card_le M.tm M.tm.k₁ M.outputAlphabet.symm k))) _)

/-- Every Boolean word mapped through the input equivalence starts inside the alphabet. -/
theorem verifier_init_supported (l : List Bool) :
    Supported (verifierAlphabet M) (initList M.tm (l.map M.inputAlphabet.symm)).stk := by
  classical
  apply init_supported
  intro a ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (bit_mem_bitsAt _ _ _ v))

/-- Both exact Boolean output configurations use only supported symbols. -/
theorem verifier_halt_supported (b : Bool) :
    Supported (verifierAlphabet M)
      (haltList M.tm ((encodeBool b).map M.outputAlphabet.symm)).stk := by
  classical
  apply halt_supported
  intro a ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  exact Finset.mem_union_left _ (Finset.mem_union_right _ (bit_mem_bitsAt _ _ _ v))

end Verifier

section Rows

variable {tm}

/-- A finite stack-cell alphabet consists of the supported symbols and an empty marker. -/
abbrev Cell (A : Finset α) := Option ↥A

/-- A row uses finite control and a finite alphabet at each typed stack position. -/
abbrev FiniteRow (A : ∀ k, Finset (tm.Γ k)) (w : ℕ) :=
  Option tm.Λ × tm.σ × (∀ k, Fin w → Cell (A k))

/-- Forget the membership certificates so that the existing row checker can read the row. -/
def erase {A : ∀ k, Finset (tm.Γ k)} {w : ℕ} (r : FiniteRow A w) :
    Row tm.Γ tm.Λ tm.σ w := ⟨r.1, r.2.1, fun k i => (r.2.2 k i).map Subtype.val⟩

/-- Pack a supported configuration directly into the finite row representation. -/
private def finitePack {A : ∀ k, Finset (tm.Γ k)} (w : ℕ) (a : tm.Cfg)
    (ha : Supported A a.stk) : FiniteRow A w :=
  ⟨a.l, a.var, fun k i =>
    match h : (a.stk k)[i.val]? with
    | none => none
    | some v => some ⟨v, ha k v (List.mem_of_getElem? h)⟩⟩

/-- Forgetting membership certificates recovers the original packed row. -/
private theorem erase_finitePack {A : ∀ k, Finset (tm.Γ k)} (w : ℕ) (a : tm.Cfg)
    (ha : Supported A a.stk) : erase (finitePack w a ha) = pack w a := by
  suffices hs : (fun k i => ((finitePack w a ha).2.2 k i).map Subtype.val) =
      fun k i => window w (a.stk k) i from
    congrArg (fun s => (⟨a.l, a.var, s⟩ : Row tm.Γ tm.Λ tm.σ w)) hs
  funext k i
  dsimp only [finitePack, window]
  split <;> simp_all

/-- At fixed width every valid tableau row encodes a configuration with supported stacks. -/
theorem tableau_rows_supported (seed : ∀ k, Finset (tm.Γ k)) {n w : ℕ}
    {input : List (tm.Γ tm.k₀)} (hi : input.length ≤ w)
    (ha : Supported (alphabet tm seed) (initList tm input).stk)
    (r : Fin (n + 1) → Row tm.Γ tm.Λ tm.σ w) (hfirst : r 0 = pack w (initList tm input))
    (hstep : ∀ i : Fin n, rowStep tm (r i.castSucc) = some (r i.succ)) (i : Fin (n + 1)) :
    ∃ a : tm.Cfg, Fits w a.stk ∧ Supported (alphabet tm seed) a.stk ∧ r i = pack w a := by
  induction i using Fin.induction with
  | zero =>
    refine ⟨initList tm input, ?_, ha, hfirst⟩
    intro k
    by_cases h : k = tm.k₀
    · subst k
      simpa [initList] using hi
    · simp [initList, h]
  | succ i ih =>
    obtain ⟨a, hfit, hs, hr⟩ := ih
    obtain ⟨hfit', hr'⟩ := rowStep_sound tm hfit (hr ▸ hstep i)
    exact ⟨padded tm.step a, hfit', padded_step_supported tm seed hs, hr'⟩

/-- A tableau over finite row alphabets with the same checker and exact endpoints. -/
def FiniteTableau (A : ∀ k, Finset (tm.Γ k)) (n w : ℕ)
    (input : List (tm.Γ tm.k₀)) (output : List (tm.Γ tm.k₁)) : Prop :=
  ∃ r : Fin (n + 1) → FiniteRow A w,
    erase (r 0) = pack w (initList tm input) ∧
    erase (r (Fin.last n)) = pack w (haltList tm output) ∧
    ∀ i : Fin n, rowStep tm (erase (r i.castSucc)) = some (erase (r i.succ))

/-- On a supported initial word, finite and original tableaux have the same semantics. -/
theorem finiteTableau_iff (seed : ∀ k, Finset (tm.Γ k)) {n w : ℕ}
    {input : List (tm.Γ tm.k₀)} {output : List (tm.Γ tm.k₁)} (hi : input.length ≤ w)
    (ha : Supported (alphabet tm seed) (initList tm input).stk) :
    FiniteTableau (alphabet tm seed) n w input output ↔ Tableau tm n w input output := by
  classical
  constructor
  · rintro ⟨r, hfirst, hlast, hstep⟩
    exact ⟨fun i => erase (r i), hfirst, hlast, hstep⟩
  · rintro ⟨r, hfirst, hlast, hstep⟩
    choose a ha using tableau_rows_supported seed hi ha r hfirst hstep
    let f (i : Fin (n + 1)) := finitePack w (a i) (ha i).2.1
    have hf (i) : erase (f i) = r i := (erase_finitePack ..).trans (ha i).2.2.symm
    exact ⟨f, (hf _).trans hfirst, (hf _).trans hlast, fun i => by simpa [hf] using hstep i⟩

/-- The bit verifier's tableau with all rows over finite typed alphabets. -/
def FiniteVerifierTableau {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime encodeBitPair encodeBool R) (x : List Bool) (b : ℕ) : Prop :=
  let first := (encodeBitsWithEnd x).map M.inputAlphabet.symm
  let yes := (encodeBool true).map M.outputAlphabet.symm
  let n := M.time.eval ((encodeBitsWithEnd x).length + b)
  ∃ u : List Bool, u.length ≤ b ∧
    FiniteTableau (verifierAlphabet M) n (tableauWidth M.tm n b first yes)
      (first ++ u.map M.inputAlphabet.symm) yes

/-- The finite tableau recognises exactly the canonical polynomial-time verifier's witnesses. -/
theorem finiteVerifierTableau_iff {R : List Bool × List Bool → Bool}
    (M : TM2ComputableInPolyTime encodeBitPair encodeBool R) (x : List Bool) (b : ℕ) :
    FiniteVerifierTableau M x b ↔ ∃ u : List Bool, u.length ≤ b ∧ R (x, u) = true := by
  rw [← verifierTableau_iff M x b]
  unfold FiniteVerifierTableau VerifierTableau
  apply exists_congr
  intro u
  apply and_congr_right
  intro hu
  apply finiteTableau_iff (verifierSeed M)
  · rw [List.length_append, List.length_map (as := u)]
    exact (Nat.add_le_add_left hu _).trans ((Nat.le_add_right ..).trans (le_max_left ..))
  · rw [← List.map_append]
    exact verifier_init_supported M _

end Rows

section Cardinality

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- A stack cell has one option for each symbol and one option for emptiness. -/
theorem cell_card (A : Finset α) : Fintype.card (Cell A) = A.card + 1 := by
  rw [Fintype.card_option, Fintype.card_coe]

/-- The ambient finite row space, allowing all bounded cell patterns, has this exact size. -/
theorem finiteRow_card (A : ∀ k, Finset (tm.Γ k)) (w : ℕ) :
    Fintype.card (FiniteRow A w) = (Fintype.card tm.Λ + 1) *
      (Fintype.card tm.σ * ∏ k, ((A k).card + 1) ^ w) := by
  simp only [FiniteRow, Fintype.card_prod, Fintype.card_option, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe]

variable {tm} in
/-- One atom for a label, a register value, or a symbol at a particular stack cell. -/
abbrev RowAtom (A : ∀ k, Finset (tm.Γ k)) (w : ℕ) :=
  Option tm.Λ ⊕ (tm.σ ⊕ (Σ k : tm.K, Fin w × Cell (A k)))

variable {tm} in
/-- Each atom belongs to one of the n + 1 tableau rows. -/
abbrev Atom (A : ∀ k, Finset (tm.Γ k)) (n w : ℕ) := Fin (n + 1) × RowAtom A w

/-- The count of one-hot atoms is linear in width for a fixed machine and alphabet. -/
def atomCount (A : ∀ k, Finset (tm.Γ k)) (n w : ℕ) : ℕ :=
  (n + 1) * ((Fintype.card tm.Λ + 1) + (Fintype.card tm.σ + w * ∑ k, ((A k).card + 1)))

/-- The atom count is exact for the disjoint one-hot groups. -/
theorem atom_card (A : ∀ k, Finset (tm.Γ k)) (n w : ℕ) :
    Fintype.card (Atom A n w) = atomCount tm A n w := by
  simp only [Atom, RowAtom, atomCount, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_option, Fintype.card_sigma, Fintype.card_coe, Finset.mul_sum]

variable {tm} in
/-- A dense zero-based enumeration of all atoms in the base tableau. -/
noncomputable def atomIndex {A : ∀ k, Finset (tm.Γ k)} {n w : ℕ} :
    Atom A n w → Fin (atomCount tm A n w) := Fintype.equivFinOfCardEq (atom_card tm A n w)

/-- Dense enumeration never aliases two one-hot atoms. -/
theorem atomIndex_injective {A : ∀ k, Finset (tm.Γ k)} {n w : ℕ} :
    Injective (atomIndex (tm := tm) (A := A) (n := n) (w := w)) :=
  (Fintype.equivFinOfCardEq (atom_card tm A n w)).injective

variable {tm} in
/-- An injective unary SAT index for the base tableau atoms. -/
noncomputable def unaryIndex {A : ∀ k, Finset (tm.Γ k)} {n w : ℕ} (a : Atom A n w) : ℕ :=
  (atomIndex a).val

/-- All unary indices are bounded by the base tableau's exact atom count. -/
theorem unaryIndex_lt {A : ∀ k, Finset (tm.Γ k)} {n w : ℕ} (a : Atom A n w) :
    unaryIndex a < atomCount tm A n w := (atomIndex a).isLt

/-- Numbering any base-atom clauses preserves satisfiability in the canonical unary encoding. -/
theorem sat_unaryIndex_iff {A : ∀ k, Finset (tm.Γ k)} {n w : ℕ}
    (f : Clauses (Atom A n w)) :
    CnfSat.sat (CnfSat.encodeFormula (number unaryIndex f)) ↔ ∃ a, Holds a f :=
  sat_number_iff (Fin.val_injective.comp (atomIndex_injective tm)) f

/-- Unary-index cost for a formula using only base atoms and clauses of bounded width. -/
theorem unary_encoded_length_le {A : ∀ k, Finset (tm.Γ k)} {n w W : ℕ}
    (f : Clauses (Atom A n w)) (hW : ∀ c ∈ f, c.length ≤ W) :
    (CnfSat.encodeFormula (number unaryIndex f)).length ≤
      f.length * (W * (atomCount tm A n w + 3) + 1) :=
  encoded_length_le unaryIndex f _ W (unaryIndex_lt tm) hW

end Cardinality

#print axioms stepAux_supported
#print axioms alphabet_card_le
#print axioms step_supported
#print axioms padded_iterate_supported
#print axioms verifierAlphabet_card_le
#print axioms verifier_init_supported
#print axioms verifier_halt_supported
#print axioms tableau_rows_supported
#print axioms finiteTableau_iff
#print axioms finiteVerifierTableau_iff
#print axioms cell_card
#print axioms finiteRow_card
#print axioms atom_card
#print axioms atomIndex_injective
#print axioms unaryIndex_lt
#print axioms sat_unaryIndex_iff
#print axioms unary_encoded_length_le

end OMA.S_opg_p_vs_np.TM2FiniteAlphabet
