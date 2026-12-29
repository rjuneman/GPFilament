/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.RadialLog

/-! # The derivative estimates for the phase and massive radial equations -/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

private theorem contDiffOn_radial_iteratedDeriv {u : ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioi 0))
    (n : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv n u) (Ioi 0) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hu
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

private theorem abs_iteratedDeriv_deriv_log_le {u : ℝ → ℝ} {n : ℕ} {A s r : ℝ}
    (hu : ∀ i ≤ n, |iteratedDeriv i u r| ≤ A * radialLogWeight (s - i) r) (i : ℕ) (hi : i < n) :
    |iteratedDeriv i (deriv u) r| ≤ A * radialLogWeight (s - 1 - i) r := by
  rw [← iteratedDeriv_succ', show s - 1 - i = s - (i + 1 : ℕ) by push_cast; ring]
  exact hu (i + 1) hi

/-- The next phase derivative has the gain of one radius under the bounds for the differentiated equation. -/
theorem exists_radial_phase_log_step {w : ℝ → ℝ} (hw : IsVortexProfile w) (s : ℝ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {u f : ℝ → ℝ} {A : ℝ}, 0 ≤ A → ContDiffOn ℝ ∞ u (Ioi 0) →
      (∀ r > 0, deriv (deriv u) r + radialDrift w r * deriv u r = f r) →
      (∀ i ≤ n, ∀ r, 1 ≤ r → |iteratedDeriv i u r| ≤ A * radialLogWeight (s - i) r) →
      (∀ r, 1 ≤ r → |iteratedDeriv n f r| ≤ A * radialLogWeight (s - 2 - n) r) →
      ∀ r, 1 ≤ r → |iteratedDeriv (n + 1) u r| ≤ C * A * radialLogWeight (s - (n + 1 : ℕ)) r := by
  obtain ⟨B, _, hB, _, hb, _⟩ := exists_radial_coefficient_bounds hw n
  obtain ⟨D, hD, hgrad⟩ := exists_radial_phase_log_deriv_bound hw (s - n)
  let E := 1 + (2 : ℝ) ^ n * B
  have hE : 1 ≤ E := le_add_of_nonneg_right (by positivity)
  let C := max 1 (D * E)
  refine ⟨C, le_max_left .., fun {u f A} hA hu he hU hF r hr => ?_⟩
  have hEA := le_mul_of_one_le_left hA hE
  have hF' t (ht : 1 ≤ t) : |deriv (deriv (iteratedDeriv n u)) t + radialDrift w t * deriv (iteratedDeriv n u) t| ≤
      E * A * radialLogWeight (s - n - 2) t := by
    rw [radialPhase_iteratedDeriv hw hu he n (zero_lt_one.trans_le ht)]
    have hc := abs_radialComm_log_le hB ht (fun i hi => hb i hi t ht)
      (fun i hi => abs_iteratedDeriv_deriv_log_le (fun j hj => hU j hj t ht) i hi) hA
    rw [show -1 + (s - 1) - n = s - 2 - n by ring] at hc
    refine ((abs_sub ..).trans (add_le_add (hF t ht) hc)).trans_eq ?_
    rw [show s - n - 2 = s - 2 - n by ring]
    unfold E
    ring
  have h := hgrad (mul_nonneg (zero_le_one.trans hE) hA)
    ((contDiffOn_radial_iteratedDeriv hu n).of_le (by simp))
    (fun t ht => (hU n le_rfl t ht).trans (mul_le_mul_of_nonneg_right hEA (radialLogWeight_nonneg _ (zero_le_one.trans ht))))
    hF' r hr
  rw [iteratedDeriv_succ, show s - (n + 1 : ℕ) = s - n - 1 by push_cast; ring]
  exact h.trans ((show _ = (D * E) * A * radialLogWeight (s - n - 1) r by ring).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
      (radialLogWeight_nonneg _ (zero_le_one.trans hr))))

/-- A unit-interval estimate supplies the polynomial bound for the next massive derivative. -/
theorem exists_radial_massive_log_crude_step {w : ℝ → ℝ} (hw : IsVortexProfile w) (s : ℝ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {u f : ℝ → ℝ} {A : ℝ}, 0 ≤ A → ContDiffOn ℝ ∞ u (Ioi 0) →
      (∀ r > 0, radialMassive w u r = f r) →
      (∀ i ≤ n, ∀ r, 1 ≤ r → |iteratedDeriv i u r| ≤ A * radialLogWeight (s - i) r) →
      (∀ r, 1 ≤ r → |iteratedDeriv n f r| ≤ A * radialLogWeight (s - n) r) →
      ∀ r, 1 ≤ r → |iteratedDeriv (n + 1) u r| ≤ C * A * radialLogWeight (s - n) r := by
  obtain ⟨B, M, hB, hM, hb, hm⟩ := exists_radial_coefficient_bounds hw n
  let E := 1 + (2 : ℝ) ^ n * (B + M)
  have hE : 0 ≤ E := by unfold E; positivity
  let F := max 1 ((2 : ℝ) ^ (s - n)) * (1 + Real.log 2) ^ 2
  have hF : 0 ≤ F := by unfold F; positivity
  let C := max 1 ((8 + 2 * E) * F / w 1 ^ 2)
  refine ⟨C, le_max_left .., fun {u f A} hA hu he hU hforcing r hr => ?_⟩
  have hL t (ht : 1 ≤ t) : |radialMassive w (iteratedDeriv n u) t| ≤ E * A * radialLogWeight (s - n) t := by
    rw [radialMassive_iteratedDeriv hw hu he n (zero_lt_one.trans_le ht)]
    have h₁ := abs_radialComm_log_le hB ht (fun i hi => hb i hi t ht)
      (fun i hi => abs_iteratedDeriv_deriv_log_le (fun j hj => hU j hj t ht) i hi) hA
    have h₂ := abs_radialComm_log_le hM ht (fun i hi => hm i hi t ht) (fun i hi => hU i hi.le t ht) hA
    have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (radialLogWeight_mono ht (show -1 + (s - 1) - n ≤ s - n by linarith)) (by positivity))
    rw [zero_add] at h₂
    exact ((abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add (hforcing t ht) h₁')) h₂)).trans_eq (by unfold E; ring)
  have hscale t (ht : t ∈ Icc r (r + 1)) : radialLogWeight (s - n) t ≤ F * radialLogWeight (s - n) r :=
    radialLogWeight_le_doubled _ hr ⟨ht.1, by linarith [ht.2]⟩
  have h := radial_deriv_le hw ((contDiffOn_radial_iteratedDeriv hu n).of_le (by simp)) hr
    (fun t ht => (hU n le_rfl t (hr.trans ht.1)).trans (mul_le_mul_of_nonneg_left (hscale t ht) hA))
    (fun t ht => (hL t (hr.trans ht.1)).trans (mul_le_mul_of_nonneg_left (hscale t ht) (mul_nonneg hE hA)))
  rw [iteratedDeriv_succ]
  exact h.trans ((show _ = ((8 + 2 * E) * F / w 1 ^ 2) * A * radialLogWeight (s - n) r by ring).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
      (radialLogWeight_nonneg _ (zero_le_one.trans hr))))

/-- The next massive derivative has the sharper order when its forcing gains a power. -/
theorem exists_radial_massive_log_step {w : ℝ → ℝ} (hw : IsVortexProfile w) (s : ℝ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {u f : ℝ → ℝ} {A : ℝ}, 0 ≤ A → ContDiffOn ℝ ∞ u (Ioi 0) →
      (∀ r > 0, radialMassive w u r = f r) →
      (∀ i ≤ n, ∀ r, 1 ≤ r → |iteratedDeriv i u r| ≤ A * radialLogWeight (s - i) r) →
      (∀ r, 1 ≤ r → |iteratedDeriv (n + 1) u r| ≤ A * radialLogWeight (s - n) r) →
      (∀ r, 1 ≤ r → |iteratedDeriv (n + 1) f r| ≤ A * radialLogWeight (s - (n + 1 : ℕ)) r) →
      ∀ r, 1 ≤ r → |iteratedDeriv (n + 1) u r| ≤ C * A * radialLogWeight (s - (n + 1 : ℕ)) r := by
  obtain ⟨B, M, hB, hM, hb, hm⟩ := exists_radial_coefficient_bounds hw (n + 1)
  obtain ⟨D, hD, himp⟩ := exists_radial_massive_log_improvement hw (s - (n + 1 : ℕ))
  let E := 1 + (2 : ℝ) ^ (n + 1) * (B + M)
  have hE : 1 ≤ E := le_add_of_nonneg_right (by positivity)
  let C := max 1 (D * E)
  refine ⟨C, le_max_left .., fun {u f A} hA hu he hU hcrude hforcing r hr => ?_⟩
  have hL t (ht : 1 ≤ t) : |radialMassive w (iteratedDeriv (n + 1) u) t| ≤ E * A * radialLogWeight (s - (n + 1 : ℕ)) t := by
    rw [radialMassive_iteratedDeriv hw hu he (n + 1) (zero_lt_one.trans_le ht)]
    have hd i (hi : i < n + 1) : |iteratedDeriv i (deriv u) t| ≤ A * radialLogWeight (s - i) t := by
      by_cases hin : i < n
      · exact (abs_iteratedDeriv_deriv_log_le (fun j hj => hU j hj t ht) i hin).trans
          (mul_le_mul_of_nonneg_left (radialLogWeight_mono ht (by linarith)) hA)
      · have : i = n := by omega
        subst i
        rw [← iteratedDeriv_succ']
        exact hcrude t ht
    have h₁ := abs_radialComm_log_le hB ht (fun i hi => hb i hi t ht) hd hA
    have h₂ := abs_radialComm_log_le hM ht (fun i hi => hm i hi t ht) (fun i hi => hU i (by omega) t ht) hA
    have h₁' := h₁.trans (mul_le_mul_of_nonneg_left (radialLogWeight_mono ht (show -1 + s - (n + 1 : ℕ) ≤ s - (n + 1 : ℕ) by linarith)) (by positivity))
    rw [zero_add] at h₂
    exact ((abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add (hforcing t ht) h₁')) h₂)).trans_eq (by unfold E; ring)
  have h := himp (mul_nonneg (zero_le_one.trans hE) hA)
    ((contDiffOn_radial_iteratedDeriv hu (n + 1)).of_le (by simp)) (fun t ht => ?_) hL r hr
  · exact h.trans ((show _ = (D * E) * A * radialLogWeight (s - (n + 1 : ℕ)) r by ring).trans_le
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hA)
        (radialLogWeight_nonneg _ (zero_le_one.trans hr))))
  · rw [show s - (n + 1 : ℕ) + 1 = s - n by push_cast; ring]
    exact (hcrude t ht).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA hE)
      (radialLogWeight_nonneg _ (zero_le_one.trans ht)))

end GPFilament
