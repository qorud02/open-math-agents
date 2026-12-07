import WriterMachine
import SuffixBits

/-!
# Unary counter and output blocks

AI agents by Baris Ari

As in the prefix writer, a tally is moved to a temporary stack while writing its
ones, then restored. The same two passes add or double a tally without emitting.
All output is accumulated in reverse and moved back to the input stack at the end.
-/

namespace OMA.S_opg_p_vs_np.TM2Tableau.RowWriter.Unary

open CnfSat Function

/-- Counter stacks contain only ones. The two bit streams have dedicated stacks. -/
inductive Key (C : Type)
  | raw | rev | count (c : C)
  deriving DecidableEq

instance [Fintype C] : Fintype (Key C) :=
  Fintype.ofEquiv (Bool ⊕ C)
    { toFun := fun s => match s with
        | .inl false => .raw
        | .inl true => .rev
        | .inr c => .count c
      invFun := fun k => match k with
        | .raw => .inl false
        | .rev => .inl true
        | .count c => .inr c
      left_inv := by rintro (_ | _) <;> first | rfl | cases ‹Bool› <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

@[ext] structure Store (C : Type) where
  raw : Bits
  rev : Bits
  count : C → ℕ

variable {C : Type} [DecidableEq C]

abbrev ones (n : ℕ) : Bits := List.replicate n true

def Store.stacks (s : Store C) : Stacks (Key C)
  | .raw => s.raw
  | .rev => s.rev
  | .count c => ones (s.count c)

def Store.set (s : Store C) (c : C) (n : ℕ) : Store C :=
  { s with count := update s.count c n }

@[simp] theorem Store.raw_set (s : Store C) (c : C) (n : ℕ) : (s.set c n).raw = s.raw := rfl
@[simp] theorem Store.rev_set (s : Store C) (c : C) (n : ℕ) : (s.set c n).rev = s.rev := rfl

@[simp] theorem Store.count_set_self (s : Store C) (c : C) (n : ℕ) :
    (s.set c n).count c = n := update_self ..

@[simp] theorem Store.count_set_other (s : Store C) {c d : C} (n : ℕ) (h : d ≠ c) :
    (s.set c n).count d = s.count d := update_of_ne h ..

theorem Store.set_id (s : Store C) (c : C) : s.set c (s.count c) = s := by
  cases s
  simp [Store.set]

@[simp] theorem Store.set_set (s : Store C) (c : C) (m n : ℕ) :
    (s.set c m).set c n = s.set c n := by
  simp [Store.set]

@[simp] theorem set_stack_count (s : Store C) (c : C) (n : ℕ) :
    update s.stacks (.count c) (ones n) = (s.set c n).stacks := by
  funext k
  cases k with
  | raw => simp [Store.stacks]
  | rev => simp [Store.stacks]
  | count d =>
    by_cases h : d = c
    · subst d; simp [Store.stacks]
    · simp [Store.stacks, h]

@[simp] theorem set_stack_raw (s : Store C) (x : Bits) :
    update s.stacks .raw x = ({ s with raw := x } : Store C).stacks := by
  funext k
  cases k <;> simp [Store.stacks]

@[simp] theorem set_stack_rev (s : Store C) (x : Bits) :
    update s.stacks .rev x = ({ s with rev := x } : Store C).stacks := by
  funext k
  cases k <;> simp [Store.stacks]

abbrev Block (C : Type) := Code (Key C)

abbrev Run (c : Block C) (s t : Store C) (n : ℕ) : Prop :=
  Code.Runs c s.stacks t.stacks n

def skip : Block C := .put []

theorem skip_run (s : Store C) : Run skip s s 1 := Code.Runs.put

/-- One transition pushes a mark to each listed counter and optionally to the output. -/
def mark (cs : List C) (emit : Bool := false) : Block C :=
  .put (cs.map (fun c => (.count c, true)) ++ if emit then [(.rev, true)] else [])

def Store.addMarks (s : Store C) (cs : List C) (n : ℕ) (emit : Bool := false) : Store C :=
  ⟨s.raw, (if emit then ones n else []) ++ s.rev, fun k => s.count k + n * cs.count k⟩

@[simp] theorem Store.addMarks_zero (s : Store C) (cs : List C) (emit : Bool) :
    s.addMarks cs 0 emit = s := by cases s; cases emit <;> simp [Store.addMarks]

private theorem push_marks (s : Store C) (cs : List C) (emit : Bool) :
    Code.pushes (cs.map (fun c => (.count c, true)) ++ if emit then [(.rev, true)] else [])
      s.stacks = (s.addMarks cs 1 emit).stacks := by
  induction cs generalizing s with
  | nil =>
    cases emit <;> simp [Code.pushes, Store.addMarks, Store.stacks]
  | cons c cs ih =>
    simp only [List.map_cons, List.cons_append, Code.pushes,
      show true :: s.stacks (.count c) = ones (s.count c + 1) from List.replicate_succ,
      set_stack_count, ih]
    congr 1
    apply Store.ext
    · rfl
    · rfl
    · funext d
      by_cases h : d = c
      · subst d; simp [Store.addMarks, List.count_cons]; omega
      · simp [Store.addMarks, List.count_cons, h, Ne.symm h]

theorem mark_run (s : Store C) (cs : List C) (emit : Bool := false) :
    Run (mark cs emit) s (s.addMarks cs 1 emit) 1 := by
  rw [Run, ← push_marks]
  exact Code.Runs.put

private theorem addMarks_add (s : Store C) (cs : List C) (m n : ℕ) (emit : Bool) :
    (s.addMarks cs m emit).addMarks cs n emit = s.addMarks cs (m + n) emit := by
  apply Store.ext
  · rfl
  · cases emit
    · rfl
    · change ones n ++ (ones m ++ s.rev) = ones (m + n) ++ s.rev
      rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_comm n m]
  · funext k
    simp only [Store.addMarks, Nat.add_mul, Nat.add_assoc]

/-- Consume one unary tally, distributing its marks to the listed counters. -/
def sweep (src : C) (cs : List C) (emit : Bool := false) : Block C :=
  .loop (.count src) true skip (mark cs emit)

private theorem addMarks_set_comm (s : Store C) (src : C) (cs : List C) (n m : ℕ)
    (emit : Bool) (h : src ∉ cs) :
    (s.set src n).addMarks cs m emit = (s.addMarks cs m emit).set src n := by
  apply Store.ext
  · rfl
  · rfl
  · funext d
    by_cases hd : d = src
    · subst d; simp [Store.addMarks, List.count_eq_zero.mpr h]
    · simp [Store.addMarks, hd]

theorem sweep_run (s : Store C) (src : C) (cs : List C) (h : src ∉ cs)
    (emit : Bool := false) :
    Run (sweep src cs emit) s ((s.set src 0).addMarks cs (s.count src) emit)
      (2 * s.count src + 1) := by
  generalize hn : s.count src = n
  induction n generalizing s with
  | zero =>
    simp only [Store.addMarks_zero, Nat.mul_zero, Nat.zero_add]
    rw [← hn, s.set_id]
    exact Code.Runs.loopEnd (by simp [Store.stacks, hn])
  | succ n ih =>
    let t := (s.set src n).addMarks cs 1 emit
    have ht : t.count src = n := by simp [t, Store.addMarks, List.count_eq_zero.mpr h]
    have hk : s.stacks (.count src) = true :: ones n := by
      simp [Store.stacks, hn, List.replicate_succ]
    have hstep : Code.Runs (mark cs emit) (update s.stacks (.count src) (ones n)) t.stacks 1 := by
      rw [set_stack_count]
      exact mark_run (s.set src n) cs emit
    have hr := Code.Runs.loopTrue (p := true) (f := skip) hk hstep (ih t ht)
    have he : (t.set src 0).addMarks cs n emit = (s.set src 0).addMarks cs (n + 1) emit := by
      dsimp only [t]
      rw [← addMarks_set_comm (s.set src n) src cs 0 1 emit h, Store.set_set,
        addMarks_add, Nat.add_comm 1 n]
    rw [he] at hr
    exact Code.Runs.weaken hr (by omega)

/-- Add the source tally once for each target occurrence, restoring the source. -/
def add (tmp src : C) (targets : List C) : Block C :=
  (sweep src [tmp]).seq (sweep tmp (src :: targets))

theorem add_run (s : Store C) (tmp src : C) (targets : List C)
    (hne : src ≠ tmp) (ht : tmp ∉ targets) (hs : src ∉ targets) (hz : s.count tmp = 0) :
    Run (add tmp src targets) s (s.addMarks targets (s.count src)) (4 * s.count src + 2) := by
  let u := (s.set src 0).addMarks [tmp] (s.count src)
  have hu : u.count tmp = s.count src := by
    simp [u, Store.addMarks, Ne.symm hne, hz, List.count_cons]
  have hx : tmp ∉ src :: targets := by simp [Ne.symm hne, ht]
  have hrun := Code.Runs.seq (sweep_run s src [tmp] (by simp [hne])) (sweep_run u tmp _ hx)
  rw [hu] at hrun
  have he : (u.set tmp 0).addMarks (src :: targets) (s.count src) =
      s.addMarks targets (s.count src) := by
    apply Store.ext
    · rfl
    · rfl
    · funext d
      by_cases hdt : d = tmp
      · subst d; simp [Store.addMarks, List.count_eq_zero.mpr hx, List.count_eq_zero.mpr ht, hz]
      · by_cases hds : d = src
        · subst d
          simp [u, Store.addMarks, hne, Ne.symm hne, List.count_cons, List.count_eq_zero.mpr hs]
        · simp [u, Store.addMarks, hdt, hds, Ne.symm hdt, Ne.symm hds, List.count_cons]
  rw [he] at hrun
  exact Code.Runs.weaken hrun (by omega)

theorem clear_run (s : Store C) (c : C) :
    Run (sweep c []) s (s.set c 0) (2 * s.count c + 1) := by
  have hnil (u : Store C) (n : ℕ) : u.addMarks [] n = u := by cases u; simp [Store.addMarks]
  simpa only [hnil] using sweep_run s c [] (by simp)

/-- Emit literal headers or delimiters in ordinary order onto the reversed stack. -/
def emit (bs : Bits) : Block C := .put (bs.map fun b => (.rev, b))

theorem emit_run (s : Store C) (bs : Bits) :
    Run (emit bs) s { s with rev := bs.reverse ++ s.rev } 1 := by
  have eq : Code.pushes (bs.map fun b => (.rev, b)) s.stacks =
      ({ s with rev := bs.reverse ++ s.rev } : Store C).stacks := by
    induction bs generalizing s with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, Code.pushes, show s.stacks .rev = s.rev from rfl,
        set_stack_rev, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [Run, ← eq]
  exact Code.Runs.put

/-- Restore the literal's base counter after writing the unary index. -/
def literal (tmp base : C) (high polarity close : Bool) : Block C :=
  let trailer := (if high then [true] else []) ++ [false] ++ if close then [false] else []
  (emit [true, polarity]).seq <| (sweep base [tmp] true).seq <|
    (emit trailer).seq (sweep tmp [base])

theorem literal_run (s : Store C) (tmp base : C) (high polarity close : Bool)
    (hne : base ≠ tmp) (hz : s.count tmp = 0) :
    Run (literal tmp base high polarity close) s
      { s with rev := (literalBits (s.count base) high polarity close).reverse ++ s.rev }
      (4 * s.count base + 4) := by
  let tailBits := (if high then [true] else []) ++ [false] ++ if close then [false] else []
  let a : Store C := { s with rev := polarity :: true :: s.rev }
  let b := (a.set base 0).addMarks [tmp] (s.count base) true
  let d : Store C := { b with rev := tailBits.reverse ++ b.rev }
  have h1 : Run (emit [true, polarity]) s a 1 := emit_run s _
  have h2 : Run (sweep base [tmp] true) a b (2 * s.count base + 1) :=
    sweep_run a base [tmp] (by simp [hne]) true
  have h3 : Run (emit tailBits) b d 1 := emit_run b tailBits
  have hd : d.count tmp = s.count base := by
    simp [d, b, a, Store.addMarks, Ne.symm hne, hz, List.count_cons]
  have h4 := sweep_run d tmp [base] (by simp [Ne.symm hne])
  rw [hd] at h4
  have hrun := Code.Runs.seq h1 (Code.Runs.seq h2 (Code.Runs.seq h3 h4))
  have he : (d.set tmp 0).addMarks [base] (s.count base) =
      { s with rev := (literalBits (s.count base) high polarity close).reverse ++ s.rev } := by
    apply Store.ext
    · rfl
    · cases high <;> cases close <;>
        simp [d, b, a, tailBits, literalBits, encodeLiteral, encodeIndex, Store.addMarks,
          List.replicate_add, -List.replicate_append_replicate, List.reverse_cons,
          List.append_assoc]
    · funext k
      by_cases hk : k = tmp
      · subst k; simp [Store.addMarks, hne, List.count_cons, hz]
      · by_cases hb : k = base
        · subst k; simp [d, b, a, Store.addMarks, hne, Ne.symm hne, List.count_cons]
        · simp [d, b, a, Store.addMarks, hk, hb, Ne.symm hk, Ne.symm hb, List.count_cons]
  rw [he] at hrun
  exact Code.Runs.weaken hrun (by omega)

/-- Read a unary field and consume its separator. -/
def parse (c : C) : Block C := .loop .raw true skip (mark [c])

theorem parse_run (s : Store C) (c : C) (n : ℕ) (xs : Bits)
    (hs : s.raw = ones n ++ false :: xs) :
    Run (parse c) s ({ s with raw := xs }.set c (s.count c + n)) (2 * n + 1) := by
  induction n generalizing s with
  | zero =>
    have hk : s.stacks .raw = false :: xs := by simpa [Store.stacks] using hs
    simpa [Store.set_id, parse, Run] using
      (Code.Runs.loopStop (f := skip) (a := mark [c]) hk)
  | succ n ih =>
    let a : Store C := { s with raw := ones n ++ false :: xs }
    let b := a.set c (s.count c + 1)
    have hk : s.stacks .raw = true :: a.raw := by
      simpa [Store.stacks, a, List.replicate_succ] using hs
    have hmark : a.addMarks [c] 1 = b := by
      apply Store.ext
      · rfl
      · rfl
      · funext k
        by_cases h : k = c
        · subst k; simp [b, a, Store.addMarks, List.count_cons]
        · simp [b, a, Store.addMarks, h, Ne.symm h, List.count_cons]
    have hbody : Code.Runs (mark [c]) (update s.stacks .raw a.raw) b.stacks 1 := by
      rw [set_stack_raw, ← hmark]
      exact mark_run a [c]
    have hrun := Code.Runs.loopTrue hk hbody (ih b rfl)
    refine Code.Runs.weaken ?_ (show 1 + (2 * n + 1) + 1 ≤ 2 * (n + 1) + 1 by omega)
    simpa [parse, Run, b, a, Store.set, Nat.add_assoc, Nat.add_comm 1 n] using hrun

theorem read_zero {s t : Store C} {c : C} {e f a : Block C} {n : ℕ}
    (hz : s.count c = 0) (hr : Run e s t n) :
    Run (.read (.count c) e f a) s t (n + 1) :=
  Code.Runs.readEnd (by simp [Store.stacks, hz]) hr

theorem read_succ {s t : Store C} {c : C} {e f a : Block C} {k n : ℕ}
    (hz : s.count c = k + 1) (hr : Run a (s.set c k) t n) :
    Run (.read (.count c) e f a) s t (n + 1) := by
  refine Code.Runs.readTrue (xs := ones k) (by simp [Store.stacks, hz, List.replicate_succ]) ?_
  simpa only [set_stack_count] using hr

/-- Move the reversed output to the now-empty input stack in forward order. -/
def drain : Block C := .loop .rev false (.put [(.raw, false)]) (.put [(.raw, true)])

theorem drain_run (s : Store C) :
    Run drain s { s with raw := s.rev.reverse ++ s.raw, rev := [] } (2 * s.rev.length + 1) := by
  generalize h : s.rev = bs
  induction bs generalizing s with
  | nil =>
    have hs : ({ s with raw := [].reverse ++ s.raw, rev := [] } : Store C) = s := by
      cases s; simp_all
    rw [hs]
    exact Code.Runs.loopEnd (by simp [Store.stacks, h])
  | cons b bs ih =>
    let u : Store C := { s with raw := b :: s.raw, rev := bs }
    have hread : s.stacks .rev = b :: bs := h
    have hrest := ih u rfl
    have hfinal : ({ u with raw := bs.reverse ++ u.raw, rev := [] } : Store C) =
        { s with raw := (b :: bs).reverse ++ s.raw, rev := [] } := by
      simp [u, List.reverse_cons, List.append_assoc]
    rw [hfinal] at hrest
    refine Code.Runs.weaken ?_ (show 1 + (2 * bs.length + 1) + 1 ≤
      2 * (b :: bs).length + 1 by simp; omega)
    cases b
    · refine Code.Runs.loopFalse hread ?_ hrest
      simpa [Code.pushes, u, Store.stacks] using
        (Code.Runs.put (bs := [(.raw, false)]) (s := ({ s with rev := bs } : Store C).stacks))
    · refine Code.Runs.loopTrue hread ?_ hrest
      simpa [Code.pushes, u, Store.stacks] using
        (Code.Runs.put (bs := [(.raw, true)]) (s := ({ s with rev := bs } : Store C).stacks))

end OMA.S_opg_p_vs_np.TM2Tableau.RowWriter.Unary
