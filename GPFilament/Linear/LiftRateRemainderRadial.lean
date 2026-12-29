/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.PairingEnvelopes

/-! # The mass of the logarithmic exterior remainder -/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped Interval

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem log_ratio_sq_le {x : ℝ} (hx : 1 ≤ x) : (1+Real.log x)^2 ≤ 4*x := by
  have hx₀ := zero_lt_one.trans_le hx
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx₀)
  rw [Real.log_sqrt hx₀.le] at h
  have hh : 1+Real.log x ≤ 2*√x := by linarith
  have he := pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hh 2
  rw [mul_pow,Real.sq_sqrt hx₀.le] at he
  exact he.trans_eq (by ring)

private theorem inverse_radius_mass_one {R : ℝ} (hR : 0 ≤ R) :
    (∫ y in ball (0:ℝ²) R, (max 1 ‖y‖)⁻¹) ≤ 2*Real.pi*R := by
  let f (y : ℝ²) := (max 1 ‖y‖)⁻¹
  have hf : Continuous f := (continuous_const.max continuous_norm).inv₀ (fun _ ↦
    (zero_lt_one.trans_le (le_max_left 1 _)).ne')
  have hi : IntegrableOn f (ball 0 R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  change (∫ y in ball (0:ℝ²) R, f y) ≤ _
  rw [DiscCoercivity.integral_ball hR hi]
  have heq : (∫ r in (0:ℝ)..R, r*∫ θ in (0:ℝ)..2*Real.pi, f (EuclideanSpace.polar r θ)) =
      ∫ r in (0:ℝ)..R, (2*Real.pi)*(r*(max 1 r)⁻¹) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR] at hr
    simp [f,EuclideanSpace.norm_polar,abs_of_nonneg hr.1]
    ring
  rw [heq,intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hC : Continuous (fun r : ℝ ↦ r*(max 1 r)⁻¹) :=
    continuous_id.mul ((continuous_const.max continuous_id).inv₀ (fun _ ↦
      (zero_lt_one.trans_le (le_max_left 1 _)).ne'))
  calc
    _ ≤ ∫ r in (0:ℝ)..R, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on hR (hC.intervalIntegrable _ _) intervalIntegrable_const
      intro r _
      rw [← div_eq_mul_inv]
      exact (div_le_one (zero_lt_one.trans_le (le_max_left _ _))).mpr (le_max_right _ _)
    _ = _ := by simp

/-- The exterior logarithm has bounded transverse mass after multiplication by `ε`. -/
theorem remainder_log_mass {ε d : ℝ} (he : 0 < ε) (hd : 0 < d) (hd₁ : d ≤ 1) (hR : 1 ≤ 4*d/ε) :
    let R := 4*d/ε
    (∫ y in ball (0:ℝ²) R, (ε*(1+|Real.log (ε*(max 1 ‖y‖))|))^2) ≤
      128*Real.pi*(1+|Real.log (4*d)|)^2 := by
  intro R
  let D := 1+|Real.log (4*d)|
  let f (y : ℝ²) := (ε*(1+|Real.log (ε*(max 1 ‖y‖))|))^2
  let g (y : ℝ²) := (4*ε^2*D^2*R)*(max 1 ‖y‖)⁻¹
  have hR₀ := zero_lt_one.trans_le hR
  have hc : Continuous (fun y : ℝ² ↦ ε*(max 1 ‖y‖)) :=
    (continuous_const.max continuous_norm).const_mul ε
  have hf : Continuous f := ((continuous_const.add (hc.log (fun y ↦
    mul_ne_zero he.ne' (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne')).abs).const_mul ε).pow 2
  have hg : Continuous g := ((continuous_const.max continuous_norm).inv₀ (fun y ↦
    (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne')).const_mul _
  have hle (y : ℝ²) (hy : y ∈ ball 0 R) : f y ≤ g y := by
    let r := max 1 ‖y‖
    have hr : 1 ≤ r := le_max_left _ _
    have hr₀ := zero_lt_one.trans_le hr
    have hrR : r ≤ R := max_le hR (mem_ball_zero_iff.mp hy).le
    have hx : 1 ≤ R/r := (le_div_iff₀ hr₀).mpr (by simpa using hrR)
    have h := physical_log_le he hd hr hrR
    have h' := log_ratio_sq_le hx
    have hD : 0 ≤ D := by unfold D; positivity
    have h₀ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|Real.log (ε*r)|) h 2
    have h₁ := mul_le_mul_of_nonneg_left h' (sq_nonneg D)
    rw [mul_pow] at h₀
    have h₂ := mul_le_mul_of_nonneg_left (h₀.trans h₁) (sq_nonneg ε)
    dsimp only [f,g]
    change (ε*(1+|Real.log (ε*r)|))^2 ≤ (4*ε^2*D^2*R)*r⁻¹
    rw [mul_pow]
    exact h₂.trans_eq (by simp only [div_eq_mul_inv]; ring)
  have hεR : ε*R ≤ 4 := by
    dsimp only [R]
    rw [mul_div_cancel₀ _ he.ne']
    linarith only [hd₁]
  change (∫ y in ball (0:ℝ²) R, f y) ≤ _
  refine (setIntegral_mono_on
    ((hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    ((hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
    measurableSet_ball hle).trans ?_
  unfold g
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (inverse_radius_mass_one hR₀.le)
    (by positivity : 0 ≤ 4*ε^2*D^2*R)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg he.le hR₀.le) hεR 2)
    (by positivity : 0 ≤ 8*Real.pi*D^2)
  exact h.trans (by change _ ≤ 128*Real.pi*D^2; nlinarith only [h₂])

end GPFilament.LiftRate

end
