import TableauRows

/-!
# Exact bit order of the restricted tableau suffix

AI agents by Baris Ari

Express the transition and endpoint clauses as consecutive unary writes. The source
and destination bases are the indices for empty cells. An occupied cell adds one.
-/

namespace OMA.S_opg_p_vs_np.TM2Tableau.RowWriter

open CnfSat

/-- One literal and, when requested, the clause delimiter. -/
def literalBits (base : ℕ) (high polarity close : Bool) : Bits :=
  encodeLiteral ⟨base + high.toNat, polarity⟩ ++ if close then [false] else []

/-- The suffix writes literals with exactly the prefix writer's token format. -/
theorem literalBits_eq_token (base : ℕ) (stage : Fin 6) :
    literalBits base (high stage) (polarity stage) (closes stage) = token base stage := rfl

/-- A positive unit clause pins a cell's symbol. -/
def pinBits (base : ℕ) (high : Bool) : Bits := literalBits base high true true

/-- Copy implications in the encoder's order, empty first and occupied second. -/
def copyBits (src dst : ℕ) : Bits :=
  literalBits src false false false ++ pinBits dst false ++
    literalBits src true false false ++ pinBits dst true

/-- Copy consecutive pairs of addresses, increasing both bases by two each time. -/
def copies (src dst : ℕ) : ℕ → Bits
  | 0 => []
  | count + 1 => copyBits src dst ++ copies (src + 2) (dst + 2) count

/-- Pin one row, clipping its input word at the window width. -/
def pins (base length : ℕ) : ℕ → Bits
  | 0 => []
  | count + 1 => pinBits base (decide (0 < length)) ++ pins (base + 2) (length - 1) count

/-- Each unit clause uses at most its base plus five bits. -/
theorem pinBits_length_le (base : ℕ) (high : Bool) : (pinBits base high).length ≤ base + 5 := by
  cases high <;> simp [pinBits, literalBits, encodeLiteral, encodeIndex]

/-- A row with at most `bound` as its final base has a uniform per-cell bit bound. -/
theorem pins_length_le (base length count bound : ℕ) (h : base + 2 * count ≤ bound) :
    (pins base length count).length ≤ count * (bound + 5) := by
  induction count generalizing base length with
  | zero => simp [pins]
  | succ count ih =>
    rw [pins, List.length_append, Nat.succ_mul]
    have hpin := pinBits_length_le base (decide (0 < length))
    have htail := ih (base + 2) (length - 1) (by omega)
    omega

/-- The two endpoint rows, in the order used by the tableau encoder. -/
def endpointBits (n w : ℕ) (first last : List Unit) : Bits :=
  pins 0 first.length w ++ pins (2 * (n * w)) last.length w

/-- Probe the first source cell, including the zero-width cases. -/
def topBits (base : ℕ) (high : Bool) : ℕ → Bits
  | 0 => if high then [false] else []
  | _ + 1 => pinBits base high

/-- A complete transition block for every primitive and width. -/
def transitionBits (src : ℕ) (w : ℕ) (op : StackOp Unit) : Bits :=
  let dst := src + 2 * w
  match op with
  | .keep => copies src dst w
  | .peek x => topBits src x.isSome w ++ copies src dst w
  | .pop x => topBits src x.isSome w ++
    match w with
    | 0 => []
    | count + 1 => copies (src + 2) dst count ++ pinBits (dst + 2 * count) false
  | .push _ =>
    match w with
    | 0 => [false]
    | count + 1 => pinBits (src + 2 * count) false ++
      (pinBits dst true ++ copies src (dst + 2) count)

/-- Stream transition blocks, retaining the base of the last destination row. -/
def scheduleBits (src w : ℕ) : List (StackOp Unit) → Bits
  | [] => []
  | op :: ops => transitionBits src w op ++ scheduleBits (src + 2 * w) w ops

private abbrev encoded (f : Clauses (TraceAtom n w Unit)) : Bits :=
  encodeFormula (number ((↑) ∘ traceNumbering symbols) f)

private theorem encode_append (xs ys : Clauses (TraceAtom n w Unit)) :
    encoded (xs ++ ys) = encoded xs ++ encoded ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encoded, number, List.cons_append, List.map_cons, encodeFormula] at ih ⊢
    rw [ih, List.append_assoc, List.cons_append]

private theorem encode_flatMap (xs : List X) (f : X → Clauses (TraceAtom n w Unit)) :
    encoded (xs.flatMap f) = xs.flatMap (fun x => encoded (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, encode_append, ih]

private theorem address (i : Fin (n + 1)) (j : Fin w) (x : Option Unit) :
    (traceNumbering symbols (i, j, x)).val =
      2 * (i.val * w) + 2 * j.val + x.isSome.toNat := by
  change (symbols x).val + 2 * j.val + (w * 2) * i.val = _
  cases x <;> simp [symbols] <;> ring

private theorem encode_pin (i : Fin (n + 1)) (j : Fin w) (x : Option Unit) :
    encoded (unit ((i, j, x), true)) = pinBits (2 * (i.val * w) + 2 * j.val) x.isSome := by
  simp [encoded, unit, number, encodeFormula, pinBits, literalBits, address]

private theorem encode_atValue (i : Fin (n + 1)) (j : ℕ) (x : Option Unit) (h : j < w) :
    encoded (atValue (fun (k : Fin w) v => (i, k, v)) j x) =
      pinBits (2 * (i.val * w) + 2 * j) x.isSome := by
  simpa only [atValue, dif_pos h] using encode_pin i ⟨j, h⟩ x

private theorem encode_copyCell (i k : Fin (n + 1)) (j : ℕ) (l : Fin w) (h : j < w) :
    encoded (copyCell (alphabet symbols) (fun j x => (i, j, x)) (fun l x => (k, l, x)) j l) =
      copyBits (2 * (i.val * w) + 2 * j) (2 * (k.val * w) + 2 * l.val) := by
  have hs : alphabet symbols = [none, some ()] := rfl
  simp [copyCell, h, hs, guard, unit, encoded, number, encodeFormula, address,
    copyBits, pinBits, literalBits, List.append_assoc]

private theorem copies_finRange (src dst count : ℕ) :
    copies src dst count = (List.finRange count).flatMap (fun j =>
      copyBits (src + 2 * j.val) (dst + 2 * j.val)) := by
  induction count generalizing src dst with
  | zero => rfl
  | succ count ih =>
    rw [copies, List.finRange_succ, List.flatMap_cons, List.flatMap_map, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    exact List.flatMap_congr fun j _ => by congr 1 <;> omega

private theorem pins_finRange (base length count : ℕ) :
    pins base length count = (List.finRange count).flatMap (fun j =>
      pinBits (base + 2 * j.val) (decide (j.val < length))) := by
  induction count generalizing base length with
  | zero => rfl
  | succ count ih =>
    rw [pins, List.finRange_succ, List.flatMap_cons, List.flatMap_map, ih]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    exact List.flatMap_congr fun j _ => by
      have h : j.val < length - 1 ↔ j.val + 1 < length := by omega
      simp only [h]
      congr 1
      omega

/-- The row stream is the existing encoder's ordered pin clauses, even for long words. -/
theorem pins_eq_encoder (i : Fin (n + 1)) (word : List Unit) :
    pins (2 * (i.val * w)) word.length w =
      encoded (pinWindow (fun j x => (i, j, x)) (window w word)) := by
  rw [pins_finRange, pinWindow, encode_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  rw [encode_pin]
  unfold window
  by_cases h : j.val < word.length
  · simp [h]
  · simp [h]

/-- The second row uses the final row's address, even when both rows coincide. -/
theorem endpoints_eq_encoder (n w : ℕ) (first last : List Unit) :
    endpointBits n w first last =
      encoded (pinWindow (fun j x => (0, j, x)) (window w first) ++
        pinWindow (fun j x => (Fin.last n, j, x)) (window w last)) := by
  rw [encode_append, ← pins_eq_encoder, ← pins_eq_encoder]
  simp [endpointBits]

private theorem encode_top (i : Fin (n + 1)) (x : Option Unit) :
    encoded (atValue (fun (j : Fin w) v => (i, j, v)) 0 x) =
      topBits (2 * (i.val * w)) x.isSome w := by
  cases w with
  | zero => cases x <;> rfl
  | succ w => simpa [topBits] using encode_atValue i 0 x (Nat.zero_lt_succ w)

private theorem dst_base (i : Fin n) (w : ℕ) :
    2 * (i.succ.val * w) = 2 * (i.val * w) + 2 * w := by simp; ring

private theorem encode_sameCopy (i : Fin n) (w : ℕ) :
    encoded ((List.finRange w).flatMap fun j =>
      copyCell (alphabet symbols) (fun k x => (i.castSucc, k, x)) (fun k x => (i.succ, k, x))
        j.val j) =
      copies (2 * (i.val * w)) (2 * (i.val * w) + 2 * w) w := by
  rw [encode_flatMap, copies_finRange]
  exact List.flatMap_congr fun j _ => by rw [encode_copyCell _ _ _ _ j.isLt, dst_base]; rfl

/-- Exact ordered bits for any one transition in a schedule over `Unit`. -/
theorem transition_eq_encoder (i : Fin n) (w : ℕ) (op : StackOp Unit) :
    transitionBits (2 * (i.val * w)) w op =
      encoded (stackClauses (alphabet symbols) (fun (j : Fin w) x => (i.castSucc, j, x))
        (fun j x => (i.succ, j, x)) op) := by
  cases op with
  | keep => exact (encode_sameCopy i w).symm
  | peek x =>
    rw [transitionBits, stackClauses, encode_append, encode_top, encode_sameCopy]
    rfl
  | pop x =>
    cases w with
    | zero => cases x <;> rfl
    | succ w =>
      rw [transitionBits, stackClauses, encode_append, encode_top]
      simp only [Fin.val_castSucc]
      congr 1
      rw [encode_flatMap, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.flatMap_singleton, copies_finRange]
      congr 1
      · refine List.flatMap_congr fun j _ => ?_
        rw [encode_copyCell i.castSucc i.succ (j.castSucc.val + 1) j.castSucc
          (Nat.succ_lt_succ j.isLt)]
        simp only [dst_base, Fin.val_castSucc]
        congr 1
        omega
      · simp [copyCell, encode_pin]
        congr 1
        ring
  | push x =>
    cases x
    cases w with
    | zero => rfl
    | succ w =>
      rw [transitionBits, stackClauses, encode_append, if_pos (Nat.zero_lt_succ w),
        encode_atValue _ _ _ (by omega), encode_flatMap, List.finRange_succ, List.flatMap_cons,
        List.flatMap_map]
      simp only [Fin.val_zero, Fin.val_castSucc, Nat.add_sub_cancel, Option.isSome_none, if_true]
      congr 1
      simp only [encode_pin, dst_base, Fin.val_zero, Nat.mul_zero, Nat.add_zero,
        Option.isSome_some, copies_finRange]
      congr 1
      refine List.flatMap_congr fun j _ => ?_
      rw [if_neg (by simp), encode_copyCell i.castSucc i.succ (j.succ.val - 1) j.succ
        (j.isLt.trans (Nat.lt_succ_self w))]
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_cancel, Nat.succ_eq_add_one]
      congr 1
      ring

private theorem schedule_finRange (src w : ℕ) (ops : Fin n → StackOp Unit) :
    scheduleBits src w (List.ofFn ops) = (List.finRange n).flatMap (fun i =>
      transitionBits (src + 2 * (i.val * w)) w (ops i)) := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, scheduleBits, List.finRange_succ, List.flatMap_cons, List.flatMap_map, ih]
    simp only [Fin.val_zero, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Fin.val_succ]
    congr 1
    exact List.flatMap_congr fun i _ => by congr 1; ring

/-- All transition clauses come first, followed by the initial and final rows. -/
theorem suffix_eq_encoder (w : ℕ) (ops : Fin n → StackOp Unit) (first last : List Unit) :
    scheduleBits 0 w (List.ofFn ops) ++ endpointBits n w first last =
      traceSuffix w ops first last := by
  let steps := (List.finRange n).flatMap fun i =>
    stackClauses (alphabet symbols) (fun (j : Fin w) x => (i.castSucc, j, x))
      (fun j x => (i.succ, j, x)) (ops i)
  let a := pinWindow (fun (j : Fin w) x => ((0 : Fin (n + 1)), j, x)) (window w first)
  let b := pinWindow (fun (j : Fin w) x => (Fin.last n, j, x)) (window w last)
  change _ = encoded ((steps ++ a) ++ b)
  have he : endpointBits n w first last = encoded (a ++ b) := endpoints_eq_encoder n w first last
  rw [List.append_assoc, encode_append steps (a ++ b), he, schedule_finRange]
  congr 1
  unfold steps
  rw [encode_flatMap]
  exact List.flatMap_congr fun i _ => by simpa using transition_eq_encoder i w (ops i)

/-- The original encoder decomposes into the one-hot, transition and endpoint streams. -/
theorem encodeTrace_eq_writer_blocks (w : ℕ) (ops : Fin n → StackOp Unit)
    (first last : List Unit) :
    encodeTrace symbols w ops first last =
      rowsBits (n + 1, w) ++ (scheduleBits 0 w (List.ofFn ops) ++ endpointBits n w first last) := by
  rw [encodeTrace_eq_rows_append, suffix_eq_encoder]

#print axioms endpoints_eq_encoder
#print axioms transition_eq_encoder
#print axioms suffix_eq_encoder
#print axioms encodeTrace_eq_writer_blocks

end OMA.S_opg_p_vs_np.TM2Tableau.RowWriter
