import EndpointWriter
import MultistackCnf

/-!
# A finite TM2 writer for bounded-arity row clauses

AI agents by Baris Ari

A slot starts with a one and carries its IDs as marked unary fields. The slot ends
with a zero, and end of input ends the sequence. The compiler uses one register per
possible value and tests equality of register names while building the program.
The machine restores the empty work stacks and writes the CNF on the input stack.
-/

namespace OMA.S_opg_p_vs_np.TM2Tableau.RowWriter.RowClauses

open CnfSat Unary Computability Turing Polynomial
open TM2MultistackCnf (oneHot_map number_oneHot oneHot_size)

open TM2MultistackCnf renaming oneHot → oneHotSlots

/-- A slot's unary IDs in order, each preceded by one, with a zero at the end. -/
def encodeFields : List ℕ → Bits
  | [] => [false]
  | i :: ids => true :: (encodeIndex i ++ encodeFields ids)

/-- A one introduces each slot. End of input ends the slot sequence. -/
def encodeSlots (slots : List (List ℕ)) : Bits :=
  slots.flatMap fun ids => true :: encodeFields ids

/-- The exact numbered one-hot formula for all slots, in input order. -/
def clauses (slots : List (List ℕ)) : Formula :=
  slots.flatMap fun ids => number id (oneHotSlots ids id)

/-- The CNF bitstream for a single slot. -/
def slotBits (ids : List ℕ) : Bits := encodeFormula (number id (oneHotSlots ids id))

/-- The CNF bitstream for the whole slot sequence. -/
def outputBits (slots : List (List ℕ)) : Bits := encodeFormula (clauses slots)

private theorem encodeFormula_append (f g : Formula) :
    encodeFormula (f ++ g) = encodeFormula f ++ encodeFormula g := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [encodeFormula, ih, List.append_assoc]

@[simp] private theorem outputBits_cons (ids : List ℕ) (slots : List (List ℕ)) :
    outputBits (ids :: slots) = slotBits ids ++ outputBits slots := by
  simp [outputBits, clauses, slotBits, encodeFormula_append]

section Blocks

variable {C : Type} [DecidableEq C]

/-- Emit the listed literals and their clause terminator. -/
private def writeClause (tmp : C) : List (C × Bool) → Block C
  | [] => emit [false]
  | (r, p) :: ls => (literal tmp r false p false).seq (writeClause tmp ls)

private theorem writeClause_run (s : Store C) (tmp : C) (ls : List (C × Bool))
    (ht : s.count tmp = 0) (hl : ∀ l ∈ ls, l.1 ≠ tmp) :
    let bs := (ls.flatMap fun l => encodeLiteral ⟨s.count l.1, l.2⟩) ++ [false]
    Run (writeClause tmp ls) s (s.wrote bs) (4 * bs.length) := by
  induction ls generalizing s with
  | nil => exact Code.Runs.weaken (emit_run s [false]) (by change 1 ≤ 4; decide)
  | cons l ls ih =>
    obtain ⟨r, p⟩ := l
    let bs := encodeLiteral ⟨s.count r, p⟩
    have hhead : Run (literal tmp r false p false) s (s.wrote bs)
        (4 * s.count r + 4) := by
      simpa [Store.wrote, bs, literalBits] using
        literal_run s tmp r false p false (hl (r, p) (by simp)) ht
    have htail := ih (s.wrote bs) ht (fun l hm => hl l (by simp [hm]))
    let ts := (ls.flatMap fun l => encodeLiteral ⟨s.count l.1, l.2⟩) ++ [false]
    simp only [List.flatMap_cons, List.append_assoc]
    change Run _ s (s.wrote (bs ++ ts)) (4 * (bs ++ ts).length)
    rw [List.length_append, Nat.mul_add, ← Store.wrote_append]
    refine Code.Runs.seq (hhead.weaken ?_) htail
    simp [bs, encodeLiteral, encodeIndex]
    omega

/-- Emit every clause without changing the register bank. -/
private def write (tmp : C) : List (List (C × Bool)) → Block C
  | [] => skip
  | c :: f => (writeClause tmp c).seq (write tmp f)

private theorem write_run (s : Store C) (tmp : C) (f : List (List (C × Bool)))
    (ht : s.count tmp = 0) (hf : ∀ c ∈ f, ∀ l ∈ c, l.1 ≠ tmp) :
    let bs := encodeFormula (number s.count f)
    Run (write tmp f) s (s.wrote bs) (4 * bs.length + 1) := by
  induction f generalizing s with
  | nil => simpa [write, number, encodeFormula] using skip_run s
  | cons c f ih =>
    have hhead := writeClause_run s tmp c ht (hf c (by simp))
    let bs := (c.flatMap fun l => encodeLiteral ⟨s.count l.1, l.2⟩) ++ [false]
    let ts := encodeFormula (number s.count f)
    have htail := ih (s.wrote bs) ht (fun c hc => hf c (by simp [hc]))
    have he : bs ++ ts = encodeFormula (number s.count (c :: f)) := by
      simp [bs, ts, number, encodeFormula, List.flatMap_map, List.append_assoc]
    dsimp only
    rw [← he, List.length_append, Nat.mul_add, Nat.add_assoc, ← Store.wrote_append]
    exact Code.Runs.seq hhead htail

/-- The statically compiled clause list refers only to the specified registers. -/
private theorem oneHot_mem {D : Type} [DecidableEq D] (rs : List D) :
    ∀ c ∈ oneHotSlots rs id, ∀ l ∈ c, l.1 ∈ rs := by
  intro c hc l hl
  simp only [TM2MultistackCnf.oneHot, List.mem_cons, List.mem_flatMap] at hc
  rcases hc with rfl | ⟨r, hr, u, hu, h⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hl
    exact hr
  · split at h
    · simp at h
    · obtain rfl := List.mem_singleton.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> assumption

/-- Read another ID if marked, or execute the one-hot code for the registers loaded. -/
private def scan (tmp : C) (done : List C) : List C → Block C
  | [] => .read .raw skip (write tmp (oneHotSlots done id)) skip
  | r :: rs => .read .raw skip (write tmp (oneHotSlots done id))
      ((parse r).seq ((scan tmp (done ++ [r]) rs).seq (sweep r [])))

private theorem scan_run (tmp : C) (done todo : List C) (s : Store C) (ids : List ℕ)
    (tail : Bits) (hcap : ids.length ≤ todo.length)
    (hreg : (tmp :: (done ++ todo)).Nodup)
    (ht : s.count tmp = 0) (hz : ∀ r ∈ todo, s.count r = 0)
    (hids : (done.map s.count ++ ids).Nodup) :
    let bs := slotBits (done.map s.count ++ ids)
    Run (scan tmp done todo) { s with raw := encodeFields ids ++ tail }
      { s.wrote bs with raw := tail } (4 * (encodeFields ids).length + 4 * bs.length) := by
  induction ids generalizing done todo s with
  | nil =>
    have hinj : Set.InjOn s.count {r | r ∈ done} :=
      List.inj_on_of_nodup_map (by simpa using hids)
    have he : number s.count (oneHotSlots done id) =
        number id (oneHotSlots (done.map s.count) id) := by
      rw [number_oneHot, oneHot_map _ _ _ hinj]
      rfl
    let t : Store C := { s with raw := tail }
    have hwrite := write_run t tmp (oneHotSlots done id) ht
      (fun c hc l hl e => (List.nodup_cons.mp hreg).1
        (List.mem_append_left _ (e ▸ oneHot_mem done c hc l hl)))
    change Run _ _ _ (4 * (encodeFormula (number s.count (oneHotSlots done id))).length + 1)
      at hwrite
    simp only [t, he] at hwrite
    have hread : ({ s with raw := encodeFields [] ++ tail } : Store C).stacks .raw =
        false :: tail := rfl
    have hb (n : ℕ) : 4 * n + 1 + 1 ≤ 4 * (encodeFields []).length + 4 * n := by
      simp [encodeFields]
      omega
    cases todo <;> simp only [scan, List.append_nil] <;>
      refine Code.Runs.weaken (Code.Runs.readFalse hread ?_)
        (hb (slotBits (done.map s.count)).length) <;>
      simpa only [set_stack_raw, Run, Store.wrote, slotBits] using hwrite
  | cons i ids ih =>
    cases todo with
    | nil => simp at hcap
    | cons r rs =>
      let rest := encodeFields ids ++ tail
      let u : Store C := { s with raw := encodeIndex i ++ rest }
      let v := s.set r i
      have hr0 := hz r (by simp)
      have hsplit := List.nodup_append'.mp (List.nodup_cons.mp hreg).2
      have hr : r ∉ done := fun h => List.disjoint_left.mp hsplit.2.2 h (by simp)
      have hr' : r ∉ rs := (List.nodup_cons.mp hsplit.2.1).1
      have hrt : tmp ≠ r := fun e => (List.nodup_cons.mp hreg).1 (by simp [e])
      have hdone : done.map v.count = done.map s.count :=
        List.map_congr_left fun j hj => Store.count_set_other _ _ (fun e => hr (e ▸ hj))
      have hm : (done ++ [r]).map v.count ++ ids = done.map s.count ++ i :: ids := by
        simp [List.map_append, hdone, v, List.append_assoc]
      have hrec := ih (done ++ [r]) rs v (by simpa using hcap)
        (by simpa [List.append_assoc] using hreg) (by simpa [v, hrt] using ht)
        (fun j hj => by
          change (s.set r i).count j = 0
          rw [Store.count_set_other _ _ (show j ≠ r from fun e => hr' (e ▸ hj))]
          exact hz j (by simp [hj]))
        (by rw [hm]; exact hids)
      rw [hm] at hrec
      let bs := slotBits (done.map s.count ++ i :: ids)
      have hparse : Run (parse r) u { v with raw := rest } (2 * i + 1) := by
        simpa [u, v, hr0, encodeIndex, List.append_assoc, Store.set] using
          parse_run u r i rest (by simp [u, encodeIndex, List.append_assoc])
      have hclear : Run (sweep r []) { v.wrote bs with raw := tail }
          { s.wrote bs with raw := tail } (2 * i + 1) := by
        have hs : s.set r 0 = s := by rw [← hr0, Store.set_id]
        have h := clear_run { v.wrote bs with raw := tail } r
        change Run _ _ { (v.set r 0).wrote bs with raw := tail }
          (2 * v.count r + 1) at h
        simpa [v, hs] using h
      have hbody : Run _ u _ _ := Code.Runs.seq hparse (Code.Runs.seq hrec hclear)
      have hread : ({ s with raw := encodeFields (i :: ids) ++ tail } : Store C).stacks .raw =
          true :: u.raw := by simp [Store.stacks, encodeFields, u, rest, List.append_assoc]
      refine Code.Runs.weaken (Code.Runs.readTrue hread
        (by simpa only [u, set_stack_raw, Run] using hbody)) ?_
      simp [encodeFields, encodeIndex]
      omega

end Blocks

private abbrev Reg (cap : ℕ) := Option (Fin cap)

/-- The static register order, from the first value of a slot to the last. -/
private def registers (cap : ℕ) : List (Reg cap) := (List.finRange cap).map some

private def state (cap : ℕ) (raw rev : Bits) : Store (Reg cap) :=
  ⟨raw, rev, fun _ => 0⟩

private def writeSlots (cap : ℕ) : Block (Reg cap) :=
  .loop .raw true skip (scan none [] (registers cap))

private theorem writeSlots_run (cap : ℕ) (slots : List (List ℕ)) (acc : Bits)
    (hslots : ∀ ids ∈ slots, ids.length ≤ cap ∧ ids.Nodup) :
    Run (writeSlots cap) (state cap (encodeSlots slots) acc)
      (state cap [] ((outputBits slots).reverse ++ acc))
      (4 * (encodeSlots slots).length + 4 * (outputBits slots).length + 1) := by
  induction slots generalizing acc with
  | nil => exact Code.Runs.loopEnd (k := .raw) (s := (state cap [] acc).stacks) rfl
  | cons ids slots ih =>
    obtain ⟨hlen, hids⟩ := hslots ids (by simp)
    let tail := encodeSlots slots
    let bs := slotBits ids
    have hread : (state cap (encodeSlots (ids :: slots)) acc).stacks .raw =
        true :: (encodeFields ids ++ tail) := rfl
    have hbody := scan_run (none : Reg cap) [] (registers cap) (state cap [] acc)
      ids tail (by simpa [registers] using hlen)
      (by simpa [registers] using (List.nodup_finRange cap).map (Option.some_injective _))
      rfl (fun _ _ => rfl) (by simpa using hids)
    have hstep : Run (scan (none : Reg cap) [] (registers cap))
        (state cap (encodeFields ids ++ tail) acc) (state cap tail (bs.reverse ++ acc))
        (4 * (encodeFields ids).length + 4 * bs.length) := by
      simpa [state, bs, Store.wrote] using hbody
    have hrest := ih (bs.reverse ++ acc) (fun s hs => hslots s (by simp [hs]))
    have hr := Code.Runs.loopTrue (p := true) (f := skip) hread
      (by simpa only [set_stack_raw, state] using hstep) hrest
    refine Code.Runs.weaken (by
      simpa [writeSlots, bs, state, List.reverse_append, List.append_assoc] using hr) ?_
    simp [encodeSlots]
    omega

private theorem fields_index_lt (ids : List ℕ) {i : ℕ} (hi : i ∈ ids) :
    i < (encodeFields ids).length := by
  induction ids with
  | nil => simp at hi
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with rfl | hi <;> simp [encodeFields, encodeIndex]
    grind

private def slotBound (cap m : ℕ) : ℕ := (1 + cap * cap) * (max cap 2 * (m + 4) + 1)

private theorem slotBits_length_le (cap m : ℕ) (ids : List ℕ)
    (hc : ids.length ≤ cap) (hm : (encodeFields ids).length ≤ m) :
    (slotBits ids).length ≤ slotBound cap m := by
  let f := oneHotSlots ids id
  have hn : number (fun i => min i m) f = number id f := by
    apply List.map_congr_left
    intro c h
    apply List.map_congr_left
    intro l hl
    simp only [id_eq, min_eq_left ((fields_index_lt ids (oneHot_mem ids c h l hl)).le.trans hm)]
  have hs := oneHot_size ids id
  have hlen := encoded_length_le (fun i => min i m) f (m + 1) (max ids.length 2)
    (fun i => Nat.lt_succ_of_le (Nat.min_le_right ..)) hs.width_le
  rw [hn] at hlen
  refine hlen.trans ?_
  simp only [slotBound, show m + 1 + 3 = m + 4 by omega]
  gcongr
  exact hs.count_le.trans (by gcongr)

private theorem output_length_le (cap m : ℕ) (slots : List (List ℕ))
    (hcap : ∀ ids ∈ slots, ids.length ≤ cap) (hm : (encodeSlots slots).length ≤ m) :
    (outputBits slots).length ≤ (encodeSlots slots).length * slotBound cap m := by
  induction slots with
  | nil => simp [outputBits, clauses, encodeFormula]
  | cons ids slots ih =>
    have hn : (encodeSlots (ids :: slots)).length =
        (encodeFields ids).length + 1 + (encodeSlots slots).length := by
      simp only [encodeSlots, List.flatMap_cons, List.length_append, List.length_cons]
    have h := slotBits_length_le cap m ids (hcap ids (by simp)) (by omega)
    have ht := ih (fun s hs => hcap s (by simp [hs])) (by omega)
    rw [outputBits_cons, List.length_append, hn, Nat.add_mul]
    exact Nat.add_le_add (h.trans (Nat.le_mul_of_pos_left _ (by omega))) ht

/-- An input for a fixed arity cap, with distinct IDs within each slot. -/
abbrev SlotInput (cap : ℕ) := { slots : List (List ℕ) //
  ∀ ids ∈ slots, ids.length ≤ cap ∧ ids.Nodup }

private theorem state_stacks (cap : ℕ) (raw : Bits) :
    (state cap raw []).stacks = Code.io .raw raw := by
  funext k
  cases k <;> rfl

/-- A quadratic clock in the framed input length, including the final halt. -/
noncomputable def rowTime (cap : ℕ) : Polynomial ℕ :=
  4 * X + 6 * (X * (C (1 + cap * cap) * (C (max cap 2) * (X + 4) + 1))) + 3

private theorem raw_run (cap : ℕ) (slots : SlotInput cap) :
    Nonempty (TM2OutputsInTime (Code.machine ((writeSlots cap).seq drain) .raw)
      (encodeSlots slots.1) (some (outputBits slots.1))
      ((rowTime cap).eval (encodeSlots slots.1).length)) := by
  let bs := outputBits slots.1
  let m := (encodeSlots slots.1).length
  have hw := writeSlots_run cap slots.1 [] slots.2
  have h : Run ((writeSlots cap).seq drain) (state cap (encodeSlots slots.1) [])
      (state cap bs []) (4 * m + 4 * bs.length + 1 + (2 * bs.length + 1)) := by
    refine Code.Runs.seq (by simpa [bs, m] using hw) ?_
    simpa [state] using drain_run (state cap [] bs.reverse)
  simp only [Run, state_stacks] at h
  obtain ⟨r⟩ := h.outputs
  refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩⟩
  have hlen : bs.length ≤ m * slotBound cap m :=
    output_length_le cap m slots.1 (fun ids hi => (slots.2 ids hi).1) le_rfl
  simp only [rowTime, eval_add, eval_mul, eval_C, eval_X, eval_ofNat, eval_one]
  change 4 * m + 4 * bs.length + 1 + (2 * bs.length + 1) + 1 ≤
    4 * m + 6 * (m * slotBound cap m) + 3
  omega

/-- One finite TM2, with its polynomial certificate, for each fixed arity cap. -/
noncomputable def rowMachine (cap : ℕ) :
    TM2ComputableInPolyTime (fun s : SlotInput cap => encodeSlots s.1) id
      (fun s : SlotInput cap => outputBits s.1) where
  tm := Code.machine ((writeSlots cap).seq drain) .raw
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := rowTime cap
  outputsFun slots := by
    let run (x y : Bits) := TM2OutputsInTime (Code.machine ((writeSlots cap).seq drain) .raw)
      x (some y) ((rowTime cap).eval (encodeSlots slots.1).length)
    change run ((encodeSlots slots.1).map id) ((outputBits slots.1).map id)
    rw [List.map_id, List.map_id]
    exact Classical.choice (raw_run cap slots)

/-- A standard Mathlib haltList run with the exact framed input, output and clock. -/
theorem run_rowMachine (cap : ℕ) (slots : SlotInput cap) :
    Nonempty (TM2OutputsInTime (rowMachine cap).tm (encodeSlots slots.1)
      (some (outputBits slots.1)) ((rowTime cap).eval (encodeSlots slots.1).length)) :=
  raw_run cap slots

end OMA.S_opg_p_vs_np.TM2Tableau.RowWriter.RowClauses
