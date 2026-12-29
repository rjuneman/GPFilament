/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Translates

/-! # Jets in space and time evaluated on words of directions -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators

noncomputable section

namespace GPFilament

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}

/-- The domain of the two variables of a periodic path. -/
def timeSlab (T : ℝ) : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T

theorem timeSlab_uniqueDiffOn (hT : 0 < T) : UniqueDiffOn ℝ (timeSlab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

/-- The directions are labelled by whether the derivative is in time. -/
def jetAxis (b : Bool) : ℝ × ℝ := if b then (0, 1) else (1, 0)

def timeOrder {n : ℕ} (w : Fin n → Bool) : ℕ := ∑ i, if w i then 1 else 0

def spaceOrder {n : ℕ} (w : Fin n → Bool) : ℕ := ∑ i, if w i then 0 else 1

def jetWeight {n : ℕ} (w : Fin n → Bool) : ℕ := ∑ i, if w i then 2 else 1

private theorem timeOrder_cons {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    timeOrder (Fin.cons b w) = (if b then 1 else 0) + timeOrder w := by
  simp only [timeOrder, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

private theorem spaceOrder_cons {n : ℕ} (b : Bool) (w : Fin n → Bool) :
    spaceOrder (Fin.cons b w) = (if b then 0 else 1) + spaceOrder w := by
  simp only [spaceOrder, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem jetWeight_eq {n : ℕ} (w : Fin n → Bool) :
    jetWeight w = 2 * timeOrder w + spaceOrder w := by
  simp only [jetWeight, timeOrder, spaceOrder, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases w i <;> rfl

theorem le_jetWeight {n : ℕ} (w : Fin n → Bool) : n ≤ jetWeight w := by
  calc
    n = ∑ _i : Fin n, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by cases w i <;> decide

/-- An iterated derivative evaluated on a word of space and time directions. -/
def evalJet (f : ℝ × ℝ → Y) {n : ℕ} (w : Fin n → Bool) (x : ℝ × ℝ) (T : ℝ) : Y :=
  iteratedFDerivWithin ℝ n f (timeSlab T) x (jetAxis ∘ w)

private theorem hasFDerivWithinAt_evalJet (hT : 0 < T) {f : ℝ × ℝ → Y}
    (hf : ContDiffOn ℝ ∞ f (timeSlab T)) {n : ℕ} (w : Fin n → Bool)
    {x : ℝ × ℝ} (hx : x ∈ timeSlab T) :
    HasFDerivWithinAt (fun x => evalJet f w x T)
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) Y (jetAxis ∘ w)).comp
        (fderivWithin ℝ (iteratedFDerivWithin ℝ n f (timeSlab T)) (timeSlab T) x))
      (timeSlab T) x :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℝ × ℝ) Y (jetAxis ∘ w)).comp_hasFDerivWithinAt
    ((hf.differentiableOn_iteratedFDerivWithin (by simp) (timeSlab_uniqueDiffOn hT)) x hx).hasFDerivWithinAt

theorem fderivWithin_evalJet (hT : 0 < T) {f : ℝ × ℝ → Y}
    (hf : ContDiffOn ℝ ∞ f (timeSlab T)) {n : ℕ} (w : Fin n → Bool)
    {x : ℝ × ℝ} (hx : x ∈ timeSlab T) (b : Bool) :
    (fderivWithin ℝ (fun x => evalJet f w x T) (timeSlab T) x) (jetAxis b) =
      evalJet f (Fin.cons b w) x T := by
  rw [(hasFDerivWithinAt_evalJet hT hf w hx).fderivWithin (timeSlab_uniqueDiffOn hT x hx)]
  simp only [evalJet, iteratedFDerivWithin_succ_apply_left, ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousMultilinearMap.apply_apply, Fin.cons_zero]
  congr 1

/-- A family with the requisite first derivative identities represents every evaluated jet. -/
theorem evalJet_of_family (hT : 0 < T) (J : ℕ → ℕ → (ℝ × ℝ) → X)
    (hJ : ∀ j p, ContDiffOn ℝ ∞ (J j p) (timeSlab T))
    (hs : ∀ j p x, x ∈ timeSlab T →
      fderivWithin ℝ (J j p) (timeSlab T) x (jetAxis false) = J j (p + 1) x)
    (ht : ∀ j p x, x ∈ timeSlab T →
      fderivWithin ℝ (J j p) (timeSlab T) x (jetAxis true) = J (j + 1) p x)
    {n : ℕ} (w : Fin n → Bool) (j p : ℕ) {x : ℝ × ℝ} (hx : x ∈ timeSlab T) :
    evalJet (J j p) w x T = J (j + timeOrder w) (p + spaceOrder w) x := by
  induction n generalizing x with
  | zero => simp [evalJet, timeOrder, spaceOrder]
  | succ n ih =>
    rw [← Fin.cons_self_tail w, ← fderivWithin_evalJet hT (hJ j p) (Fin.tail w) hx]
    have he := fderivWithin_congr (𝕜 := ℝ) (fun _ hy => ih (Fin.tail w) hy) (ih (Fin.tail w) hx)
    rw [he]
    rw [timeOrder_cons, spaceOrder_cons]
    cases w 0
    · simp only [Bool.false_eq_true, ite_false, zero_add, hs _ _ _ hx]
      rw [Nat.add_comm 1, Nat.add_assoc]
    · simp only [ite_true, zero_add, ht _ _ _ hx]
      rw [Nat.add_comm 1, Nat.add_assoc]

private theorem hasDerivAt_evalJet_space (hT : 0 < T) {f : ℝ × ℝ → Y}
    (hf : ContDiffOn ℝ ∞ f (timeSlab T)) {n : ℕ} (w : Fin n → Bool)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun a => evalJet f w (a, t) T) (evalJet f (Fin.cons false w) (s, t) T) s := by
  have hx : (s, t) ∈ timeSlab T := ⟨mem_univ _, ht⟩
  have hline : HasDerivAt (fun a : ℝ => (a, t)) (jetAxis false) s := by
    simpa [jetAxis, id_eq] using (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  rw [← hasDerivWithinAt_univ, ← fderivWithin_evalJet hT hf w hx]
  exact (((hasFDerivWithinAt_evalJet hT hf w hx).differentiableWithinAt).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt s hline.hasDerivWithinAt
      (show MapsTo (fun a : ℝ => (a, t)) univ (timeSlab T) from fun _ _ => ⟨mem_univ _, ht⟩))

private theorem hasDerivWithinAt_evalJet_time (hT : 0 < T) {f : ℝ × ℝ → Y}
    (hf : ContDiffOn ℝ ∞ f (timeSlab T)) {n : ℕ} (w : Fin n → Bool)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun a => evalJet f w (s, a) T) (evalJet f (Fin.cons true w) (s, t) T)
      (Icc 0 T) t := by
  have hx : (s, t) ∈ timeSlab T := ⟨mem_univ _, ht⟩
  have hline : HasDerivAt (fun a : ℝ => (s, a)) (jetAxis true) t := by
    simpa [jetAxis, id_eq] using (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  rw [← fderivWithin_evalJet hT hf w hx]
  exact (((hasFDerivWithinAt_evalJet hT hf w hx).differentiableWithinAt).hasFDerivWithinAt
    |>.comp_hasDerivWithinAt t hline.hasDerivWithinAt (fun _ ha => ⟨mem_univ _, ha⟩))

/-- The order convention for evaluating a mixed derivative by a word. -/
def mixedWord (j p : ℕ) : Fin (p + j) → Bool := fun i => decide (i.val < j)

private theorem mixedWord_time_succ (j p : ℕ) :
    mixedWord (j + 1) p = Fin.cons true (mixedWord j p) := by
  ext i
  refine Fin.cases ?_ (fun _ => ?_) i <;> simp [mixedWord]

theorem timeOrder_mixedWord (j p : ℕ) : timeOrder (mixedWord j p) = j := by
  induction j with
  | zero => simp [timeOrder, mixedWord]
  | succ j ih =>
    rw [mixedWord_time_succ, timeOrder_cons, ih]
    exact Nat.add_comm _ _

theorem spaceOrder_mixedWord (j p : ℕ) : spaceOrder (mixedWord j p) = p := by
  induction j with
  | zero => simp [spaceOrder, mixedWord]
  | succ j ih =>
    rw [mixedWord_time_succ, spaceOrder_cons, ih]
    exact zero_add _

theorem jetWeight_mixedWord (j p : ℕ) : jetWeight (mixedWord j p) = 2 * j + p := by
  rw [jetWeight_eq, timeOrder_mixedWord, spaceOrder_mixedWord]

theorem mixedDeriv_eq_evalJet (hT : 0 < T) {f : ℝ × ℝ → Y} (hf : ContDiffOn ℝ ∞ f (timeSlab T))
    (j p : ℕ) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin j (fun a => iteratedDeriv p (fun b => f (b, a)) s) (Icc 0 T) t =
      evalJet f (mixedWord j p) (s, t) T := by
  induction j generalizing t with
  | zero =>
    simp only [iteratedDerivWithin_zero]
    induction p generalizing s with
    | zero => simp [evalJet]
    | succ p ih =>
      rw [iteratedDeriv_succ, show iteratedDeriv p (fun b => f (b, t)) =
        (fun a => evalJet f (mixedWord 0 p) (a, t) T) from funext ih]
      rw [(hasDerivAt_evalJet_space hT hf (mixedWord 0 p) s ht).deriv]
      congr 1
      ext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> simp [mixedWord]
  | succ j ih =>
    rw [iteratedDerivWithin_succ]
    have he := derivWithin_congr (s := Icc 0 T) (x := t) (fun τ hτ => ih hτ) (ih ht)
    rw [he, (hasDerivWithinAt_evalJet_time hT hf (mixedWord j p) s ht).derivWithin
      (uniqueDiffOn_Icc hT t ht), mixedWord_time_succ]

end GPFilament
