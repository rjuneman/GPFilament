/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PlanarDensities

/-! # Weighted one-dimensional estimates on a fixed core -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GPFilament.PlanarCoercivity

theorem weighted_hardy {P : ℝ} (hP : 0 ≤ P) {f d : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 P))
    (hfP : f P = 0) (hd : ∀ r ∈ Ioo 0 P, HasDerivAt f (d r) r)
    (hi : IntervalIntegrable (fun r ↦ r ^ 3 * d r ^ 2) volume 0 P) :
    (∫ r in (0 : ℝ)..P, f r ^ 2 * r) ≤ ∫ r in (0 : ℝ)..P, r ^ 3 * d r ^ 2 := by
  have hfI : IntervalIntegrable (fun r ↦ f r ^ 2 * r) volume 0 P :=
    ((hf.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP
  let J (r : ℝ) := r ^ 2 * f r ^ 2
  have hJ : ContinuousOn J (Icc 0 P) := (continuousOn_id.pow 2).mul (hf.pow 2)
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := J)
    (g' := fun r ↦ (2 * r ^ 1 * 1) * f r ^ 2 + r ^ 2 * (2 * f r ^ 1 * d r)) hP hJ
    (fun r hr ↦ (((hasDerivAt_id' r).pow 2).fun_mul ((hd r hr).pow 2)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hP).1 (hfI.sub hi)) fun r hr ↦ by
      simp only [pow_one,mul_one]
      nlinarith [mul_nonneg hr.1.le (sq_nonneg (f r + r * d r))]
  rw [intervalIntegral.integral_sub hfI hi] at h
  simp [J,hfP] at h
  linarith

theorem weighted_anchor {P : ℝ} (hP : 0 ≤ P) {f d : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 P))
    (hd : ∀ r ∈ Ioo 0 P, HasDerivAt f (d r) r) (hdc : ContinuousOn d (Icc 0 P)) :
    (∫ r in (0 : ℝ)..P, (f r - f P) ^ 2 * r) ≤ P ^ 2 * ∫ r in (0 : ℝ)..P, d r ^ 2 * r := by
  have h₁ : IntervalIntegrable (fun r ↦ r ^ 3 * d r ^ 2) volume 0 P :=
    ((continuousOn_id.pow 3).mul (hdc.pow 2)).intervalIntegrable_of_Icc hP
  have h₂ : IntervalIntegrable (fun r ↦ d r ^ 2 * r) volume 0 P :=
    ((hdc.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP
  have h := weighted_hardy hP (hf.sub continuousOn_const) (sub_self _) (fun r hr ↦ (hd r hr).sub_const _) h₁
  rw [← intervalIntegral.integral_const_mul]
  exact h.trans (intervalIntegral.integral_mono_on hP h₁ (h₂.const_mul _) fun r hr ↦ by
    have hp := pow_le_pow_left₀ hr.1 hr.2 2
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (mul_nonneg (sq_nonneg (d r)) hr.1)])

theorem weighted_integral_sq {P : ℝ} (hP : 0 < P) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 P)) :
    (∫ r in (0 : ℝ)..P, f r * r) ^ 2 ≤ (P ^ 2 / 2) * ∫ r in (0 : ℝ)..P, f r ^ 2 * r := by
  set c := ∫ r in (0 : ℝ)..P, f r * r
  set d := P ^ 2 / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdI : (∫ r in (0 : ℝ)..P, r) = d := by
    dsimp [d]
    rw [integral_id]
    simp
  have h₀ : IntervalIntegrable (fun r : ℝ ↦ r) volume 0 P := continuous_id.intervalIntegrable 0 P
  have h₁ : IntervalIntegrable (fun r ↦ f r * r) volume 0 P := (hf.mul continuousOn_id).intervalIntegrable_of_Icc hP.le
  have h₂ : IntervalIntegrable (fun r ↦ f r ^ 2 * r) volume 0 P :=
    ((hf.pow 2).mul continuousOn_id).intervalIntegrable_of_Icc hP.le
  have hpos : 0 ≤ ∫ r in (0 : ℝ)..P, (f r - c / d) ^ 2 * r :=
    intervalIntegral.integral_nonneg hP.le fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1
  have hE : (∫ r in (0 : ℝ)..P, (f r - c / d) ^ 2 * r) =
      (∫ r in (0 : ℝ)..P, f r ^ 2 * r) - 2 * (c / d) * c + (c / d) ^ 2 * d := by
    calc
      _ = ∫ r in (0 : ℝ)..P, (f r ^ 2 * r - (2 * (c / d)) * (f r * r) + (c / d) ^ 2 * r) := by
        apply intervalIntegral.integral_congr
        intro r _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (h₂.sub (h₁.const_mul _)) (h₀.const_mul _),
          intervalIntegral.integral_sub h₂ (h₁.const_mul _),intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,hdI]
  rw [hE] at hpos
  have he : d * ((∫ r in (0 : ℝ)..P, f r ^ 2 * r) - 2 * (c / d) * c + (c / d) ^ 2 * d) =
      d * (∫ r in (0 : ℝ)..P, f r ^ 2 * r) - c ^ 2 := by
    field_simp
    ring
  rw [← sub_nonneg,← he]
  exact mul_nonneg hd.le hpos

end GPFilament.PlanarCoercivity
