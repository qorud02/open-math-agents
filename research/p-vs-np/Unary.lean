import Control

/-!
# Unary polynomial evaluation on TM2 stacks

AI agents by Baris Ari

Horner evaluation uses four unary registers and leaves every other stack alone.
It moves the old accumulator to a countdown stack and adds a restored copy of the
input for each tick. The fixed coefficients are finite sequences of pushes.
-/

namespace OMA.S_opg_p_vs_np.LengthGate.Unary

open Function Turing StateTransition Code

noncomputable section

abbrev Key (F : Type) := Sum (Fin 4) F

abbrev counter (k : Fin 4) : Key F := .inl k

abbrev ticks (n : ℕ) := List.replicate n false

/-- Four unary counters and arbitrary stacks kept untouched during arithmetic. -/
def store (frame : Stacks F) (n v c t : ℕ) : Stacks (Key F)
  | .inl k => ticks (match k.val with | 0 => n | 1 => v | 2 => c | _ => t)
  | .inr k => frame k

@[simp] theorem read0 (r : Stacks F) (n v c t : ℕ) :
    store r n v c t (counter 0) = ticks n := rfl
@[simp] theorem read1 (r : Stacks F) (n v c t : ℕ) :
    store r n v c t (counter 1) = ticks v := rfl
@[simp] theorem read2 (r : Stacks F) (n v c t : ℕ) :
    store r n v c t (counter 2) = ticks c := rfl
@[simp] theorem read3 (r : Stacks F) (n v c t : ℕ) :
    store r n v c t (counter 3) = ticks t := rfl
@[simp] theorem readFrame (r : Stacks F) (n v c t : ℕ) (k : F) :
    store r n v c t (.inr k) = r k := rfl

variable {F Λ : Type} [DecidableEq F]

/-- Replace a register by a new unary value. -/
@[simp] theorem write0 (r : Stacks F) (n v c t e : ℕ) :
    update (store r n v c t) (counter 0) (ticks e) = store r e v c t := by
  funext k
  cases k with
  | inl k => fin_cases k <;> rfl
  | inr k => simp [counter]

/-- Replace the accumulator by a new unary value. -/
@[simp] theorem write1 (r : Stacks F) (n v c t e : ℕ) :
    update (store r n v c t) (counter 1) (ticks e) = store r n e c t := by
  funext k
  cases k with
  | inl k => fin_cases k <;> rfl
  | inr k => simp [counter]

/-- Replace the multiplication countdown by a new unary value. -/
@[simp] theorem write2 (r : Stacks F) (n v c t e : ℕ) :
    update (store r n v c t) (counter 2) (ticks e) = store r n v e t := by
  funext k
  cases k with
  | inl k => fin_cases k <;> rfl
  | inr k => simp [counter]

/-- Replace the temporary input copy by a new unary value. -/
@[simp] theorem write3 (r : Stacks F) (n v c t e : ℕ) :
    update (store r n v c t) (counter 3) (ticks e) = store r n v c e := by
  funext k
  cases k with
  | inl k => fin_cases k <;> rfl
  | inr k => simp [counter]

/-- Replace a saved or input stack independently of the unary registers. -/
@[simp] theorem writeFrame (r : Stacks F) (n v c t : ℕ) (k : F) (bits : List Bool) :
    update (store r n v c t) (.inr k) bits = store (update r k bits) n v c t := by
  funext j
  cases j with
  | inl j => simp [store]
  | inr j =>
    by_cases h : j = k
    · subst j
      simp
    · simp [h, update_of_ne]

/-- A unary push adds a tick. -/
@[simp] theorem consTicks (n : ℕ) : false :: ticks n = ticks (n + 1) := rfl

/-- A unary pop removes a tick. -/
@[simp] theorem tailTicks (n : ℕ) : (ticks (n + 1)).tail = ticks n := rfl

@[simp] theorem headTicks (n : ℕ) : (ticks (n + 1)).head? = some false := rfl

private abbrev pushTick (k : Fin 4) (q : Stmt (Key F) Λ) : Stmt (Key F) Λ :=
  .push (counter k) (fun _ => false) q

private abbrev popTick (k : Fin 4) (q : Stmt (Key F) Λ) : Stmt (Key F) Λ :=
  .pop (counter k) (fun _ _ => none) q

private def stash : Code (Key F) :=
  .loop (counter 1) (.atom fun exit => popTick 1 (pushTick 2 (.goto (fun _ => exit))))

private def restore : Code (Key F) :=
  .loop (counter 3) (.atom fun exit => popTick 3 (pushTick 0 (.goto (fun _ => exit))))

private def copy : Code (Key F) :=
  .loop (counter 0)
    (.atom fun exit => popTick 0 (pushTick 1 (pushTick 3 (.goto (fun _ => exit)))))

private def copyAdd : Code (Key F) := copy.seq restore

private def addIteration : Code (Key F) :=
  (Code.atom fun exit => popTick 2 (.goto (fun _ => exit))).seq copyAdd

private def scale : Code (Key F) := stash.seq (.loop (counter 2) addIteration)

private def pushConst (k : Fin 4) : ℕ → Stmt (Key F) Λ → Stmt (Key F) Λ
  | 0, q => q
  | a + 1, q => pushTick k (pushConst k a q)

private def addConst (a : ℕ) : Code (Key F) :=
  .atom fun exit => pushConst 1 a (.goto (fun _ => exit))

/-- Subtract the lengths in both directions, consuming the accumulator. -/
def difference (actual excess : F) : Code (Key F) :=
  .loop (counter 1) (.atom fun exit =>
    popTick 1 (.pop (.inr actual) (fun _ b => b) (.branch Option.isSome
      (.load (fun _ => none) (.goto (fun _ => exit)))
      (.push (.inr excess) (fun _ => false) (.goto (fun _ => exit))))))

variable {m : Λ → Stmt (Key F) Λ}

/-- Move the accumulator to the multiplication countdown. -/
private def runStash {f : (stash (F := F)).Label → Λ} {exit : Λ}
    (h : stash.Embedded m f exit) (r : Stacks F) (n v c t : ℕ) :
    Run m (f stash.entry) exit (store r n v c t) (store r n 0 (c + v) t) (2 * v + 1) := by
  induction v generalizing c with
  | zero => exact stop h rfl
  | succ v ih =>
    have hl := (body h) ()
    change m (f (some ())) = _ at hl
    simp only [compile] at hl
    have step : Run m (f (some ())) (f none) (store r n (v + 1) c t)
        (store r n v (c + 1) t) 1 := by
      apply single
      simp [cfg, hl]
    rw [show c + (v + 1) = (c + 1) + v by omega]
    exact widen (more h (by simp) step (ih (c + 1))) (by omega)

/-- Recover the input from its temporary copy. -/
private def runRestore {f : (restore (F := F)).Label → Λ} {exit : Λ}
    (h : restore.Embedded m f exit) (r : Stacks F) (n v c t : ℕ) :
    Run m (f restore.entry) exit (store r n v c t) (store r (n + t) v c 0) (2 * t + 1) := by
  induction t generalizing n with
  | zero => exact stop h rfl
  | succ t ih =>
    have hl := (body h) ()
    change m (f (some ())) = _ at hl
    simp only [compile] at hl
    have step : Run m (f (some ())) (f none) (store r n v c (t + 1))
        (store r (n + 1) v c t) 1 := by
      apply single
      simp [cfg, hl]
    rw [show n + (t + 1) = (n + 1) + t by omega]
    exact widen (more h (by simp) step (ih (n + 1))) (by omega)

/-- Move the input to both the accumulator and a temporary copy. -/
private def runCopy {f : (copy (F := F)).Label → Λ} {exit : Λ}
    (h : copy.Embedded m f exit) (r : Stacks F) (n v c t : ℕ) :
    Run m (f copy.entry) exit (store r n v c t) (store r 0 (v + n) c (t + n))
      (2 * n + 1) := by
  induction n generalizing v t with
  | zero => exact stop h rfl
  | succ n ih =>
    have hl := (body h) ()
    change m (f (some ())) = _ at hl
    simp only [compile] at hl
    have step : Run m (f (some ())) (f none) (store r (n + 1) v c t)
        (store r n (v + 1) c (t + 1)) 1 := by
      apply single
      simp [cfg, hl]
    rw [show v + (n + 1) = (v + 1) + n by omega, show t + (n + 1) = (t + 1) + n by omega]
    exact widen (more h (by simp) step (ih (v + 1) (t + 1))) (by omega)

/-- Add the input to the accumulator while preserving the input. -/
private def runCopyAdd {f : (copyAdd (F := F)).Label → Λ} {exit : Λ}
    (h : copyAdd.Embedded m f exit) (r : Stacks F) (n v c : ℕ) :
    Run m (f copyAdd.entry) exit (store r n v c 0) (store r n (v + n) c 0) (4 * n + 2) := by
  have move := runCopy (first h) r n v c 0
  have back := runRestore (next h) r 0 (v + n) c n
  simp only [Nat.zero_add] at move back
  exact widen (join move back) (by omega)

/-- Consume one countdown tick and add the input to the accumulator. -/
private def runAddIteration {f : (addIteration (F := F)).Label → Λ} {exit : Λ}
    (h : addIteration.Embedded m f exit) (r : Stacks F) (n v c : ℕ) :
    Run m (f addIteration.entry) exit (store r n v (c + 1) 0)
      (store r n (v + n) c 0) (4 * n + 3) := by
  have step : Run m (f (Sum.inl ())) (f (Sum.inr copyAdd.entry)) (store r n v (c + 1) 0)
      (store r n v c 0) 1 := by
    have hl := first h ()
    change m (f (Sum.inl ())) = _ at hl
    simp only [compile] at hl
    apply single
    simp [cfg, hl]
  exact widen (join step (runCopyAdd (next h) r n v c)) (by omega)

/-- Add one copy of the input per countdown tick. -/
private def runAddLoop {f : ((loop (counter 2) addIteration : Code (Key F))).Label → Λ} {exit : Λ}
    (h : (loop (counter 2) addIteration).Embedded m f exit) (r : Stacks F) (n v c : ℕ) :
    Run m (f none) exit (store r n v c 0) (store r n (v + c * n) 0 0)
      (c * (4 * n + 4) + 1) := by
  induction c generalizing v with
  | zero =>
    simpa only [Nat.zero_mul, Nat.add_zero, Nat.zero_add] using
      stop h (s := store r n v 0 0) rfl
  | succ c ih =>
    rw [show v + (c + 1) * n = v + n + c * n by rw [Nat.succ_mul]; omega]
    exact widen (more h (by simp) (runAddIteration (body h) r n v c) (ih (v + n))) (by
      simp only [Nat.add_mul, Nat.one_mul]
      omega)

/-- Multiply the accumulator by the input, using two cleared work registers. -/
private def runScale {f : (scale (F := F)).Label → Λ} {exit : Λ}
    (h : scale.Embedded m f exit) (r : Stacks F) (n v : ℕ) :
    Run m (f scale.entry) exit (store r n v 0 0) (store r n (v * n) 0 0)
      (v * (4 * n + 6) + 2) := by
  have move := runStash (first h) r n v 0 0
  have mul := runAddLoop (next h) r n 0 v
  simp only [Nat.zero_add] at move mul
  exact widen (join move mul) (by
    simp only [Nat.mul_add]
    omega)

/-- A fixed number of pushes is a single TM2 statement. -/
private theorem stepPushConst (a : ℕ) (q : Stmt (Key F) Λ)
    (r : Stacks F) (n v c t : ℕ) :
    TM2.stepAux (pushConst 1 a q) none (store r n v c t) =
      TM2.stepAux q none (store r n (v + a) c t) := by
  induction a generalizing v with
  | zero => rfl
  | succ a ih =>
    simp [pushConst, ih]
    rw [show v + 1 + a = v + (a + 1) by omega]

/-- Add the fixed coefficient to the accumulator. -/
def runAddConst (a : ℕ) {f : (addConst (F := F) a).Label → Λ} {exit : Λ}
    (h : (addConst a).Embedded m f exit) (r : Stacks F) (n v c t : ℕ) :
    Run m (f (addConst a).entry) exit (store r n v c t) (store r n (v + a) c t) 1 := by
  apply single
  have hl := h ()
  simp only [addConst, compile] at hl
  simp [cfg, addConst, hl, stepPushConst]

/-- Polynomial represented by its coefficients in increasing degree order. -/
def ofCoeffs : List ℕ → Polynomial ℕ
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * ofCoeffs as

/-- The finite Horner program for a fixed list of coefficients. -/
def horner : List ℕ → Code (Key F)
  | [] => .atom fun exit => .goto (fun _ => exit)
  | a :: as => (horner as).seq (scale.seq (addConst a))

/-- Explicit polynomial step bound for the Horner program. -/
def hornerTime : List ℕ → Polynomial ℕ
  | [] => 1
  | _ :: as => hornerTime as + ofCoeffs as * (4 * Polynomial.X + 6) + 3

/-- The TM2 program computes a fixed polynomial in unary, preserving its input and frame. -/
def runHorner (as : List ℕ) {f : (horner (F := F) as).Label → Λ} {exit : Λ}
    (h : (horner as).Embedded m f exit) (r : Stacks F) (n : ℕ) :
    Run m (f (horner as).entry) exit (store r n 0 0 0)
      (store r n ((ofCoeffs as).eval n) 0 0) ((hornerTime as).eval n) := by
  induction as generalizing exit with
  | nil =>
    simp only [hornerTime, ofCoeffs, Polynomial.eval_one, Polynomial.eval_zero]
    apply single
    have hl := h ()
    simp only [horner, compile] at hl
    simp [cfg, horner, hl]
  | cons a as ih =>
    have run := join (ih (first h)) (join
      (runScale (first (next h)) r n ((ofCoeffs as).eval n))
      (runAddConst a (next (next h)) r n (((ofCoeffs as).eval n) * n) 0 0))
    rw [show (ofCoeffs (a :: as)).eval n = (ofCoeffs as).eval n * n + a by
      simp [ofCoeffs]; ring]
    refine widen run ?_
    simp [hornerTime]
    omega

/-- Read a polynomial into a fixed list of coefficients up to a supplied cutoff. -/
def coeffs : ℕ → Polynomial ℕ → List ℕ
  | 0, _ => []
  | k + 1, p => p.coeff 0 :: coeffs k p.divX

private theorem ofCoeffs_coeffs (k : ℕ) (p : Polynomial ℕ)
    (h : ∀ i, k ≤ i → p.coeff i = 0) : ofCoeffs (coeffs k p) = p := by
  induction k generalizing p with
  | zero =>
    simp only [coeffs, ofCoeffs]
    ext i
    simp [h i (Nat.zero_le i)]
  | succ k ih =>
    rw [coeffs, ofCoeffs, ih p.divX (fun i hi =>
      Polynomial.coeff_divX.trans (h _ (Nat.succ_le_succ hi))), add_comm,
      Polynomial.X_mul_divX_add]

/-- Every natural-coefficient polynomial is represented by the fixed Horner program. -/
theorem ofCoeffs_all (p : Polynomial ℕ) : ofCoeffs (coeffs (p.natDegree + 1) p) = p :=
  ofCoeffs_coeffs _ _ fun _ hi => Polynomial.coeff_eq_zero_of_natDegree_lt hi

/-- The two residual stacks hold the two directed length differences. -/
def runDifference (actual excess : F) (hne : actual ≠ excess)
    {f : (difference actual excess).Label → Λ} {exit : Λ}
    (h : (difference actual excess).Embedded m f exit)
    (r : Stacks F) (n v a e : ℕ) (ha : r actual = ticks a) (he : r excess = ticks e) :
    Run m (f none) exit (store r n v 0 0)
      (store (update (update r actual (ticks (a - v))) excess (ticks (e + (v - a)))) n 0 0 0)
      (2 * v + 1) := by
  induction v generalizing r a e with
  | zero =>
    have hr : update (update r actual (ticks a)) excess (ticks e) = r := by
      rw [← ha, update_eq_self, ← he, update_eq_self]
    simpa [hr] using stop h (s := store r n 0 0 0) rfl
  | succ v ih =>
    have hl := (body h) ()
    change m (f (some ())) = _ at hl
    simp only [compile] at hl
    cases a with
    | zero =>
      let r' := update r excess (ticks (e + 1))
      have ha0 : update r actual [] = r := by rw [← show r actual = [] from ha, update_eq_self]
      have step : Run m (f (some ())) (f none) (store r n (v + 1) 0 0)
          (store r' n v 0 0) 1 := by
        apply single
        simp [cfg, hl, ha, he, r', ha0]
      have run := more h (by simp) step
        (ih r' 0 (e + 1) (by simp [r', update_of_ne hne, ha]) (by simp [r']))
      have hr : update (update r' actual (ticks 0)) excess (ticks (e + 1 + v)) =
          update (update r actual (ticks 0)) excess (ticks (e + (v + 1))) := by
        simp only [r', ← ha, update_eq_self]
        rw [← show r' actual = r actual by simp [r', update_of_ne hne], update_eq_self]
        simp only [update_idem]
        congr 2
        omega
      simp only [Nat.zero_sub, Nat.sub_zero] at run ⊢
      rw [hr] at run
      exact widen run (by omega)
    | succ a =>
      let r' := update r actual (ticks a)
      have step : Run m (f (some ())) (f none) (store r n (v + 1) 0 0)
          (store r' n v 0 0) 1 := by
        apply single
        simp [cfg, hl, ha, r']
      have run := more h (by simp) step
        (ih r' a e (by simp [r']) (by simp [r', update_of_ne hne.symm, he]))
      simpa only [r', update_idem, Nat.succ_sub_succ_eq_sub] using
        widen run (show 1 + (2 * v + 1) + 1 ≤ 2 * (v + 1) + 1 by omega)

end
end OMA.S_opg_p_vs_np.LengthGate.Unary

#print axioms OMA.S_opg_p_vs_np.LengthGate.Unary.runHorner
#print axioms OMA.S_opg_p_vs_np.LengthGate.Unary.ofCoeffs_all
#print axioms OMA.S_opg_p_vs_np.LengthGate.Unary.runDifference
