/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramIntegral
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.ProjectionsSizes

/-! # The uniform radial integral for the connection and its time derivative -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def connectionWeight (ε : ℝ) (y : ℝ²) : ℝ :=
  let v := (max 1 ‖y‖)⁻¹
  v^3 + ε^(1/8:ℝ)*v^2 + ε^(9/8:ℝ)*v

theorem clippedInverse_continuous : Continuous (fun y : ℝ² ↦ (max 1 ‖y‖)⁻¹) :=
  (continuous_const.max continuous_norm).inv₀ (fun y ↦
    (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne')

theorem connectionWeight_continuous (ε : ℝ) : Continuous (connectionWeight ε) :=
  ((clippedInverse_continuous.pow 3).add
    ((clippedInverse_continuous.pow 2).const_mul (ε^(1/8:ℝ)))).add
    (clippedInverse_continuous.const_mul (ε^(9/8:ℝ)))

theorem connectionWeight_nonneg {ε : ℝ} (he : 0 ≤ ε) (y : ℝ²) : 0 ≤ connectionWeight ε y := by
  unfold connectionWeight
  positivity [le_max_left (1:ℝ) ‖y‖]

theorem clippedInverse_integral {R : ℝ} (hR : 0 ≤ R) :
    (∫ y in ball 0 R, (max 1 ‖(y : ℝ²)‖)⁻¹) ≤ 2*Real.pi*R := by
  let f (y : ℝ²) := (max 1 ‖y‖)⁻¹
  have hi : IntegrableOn f (ball 0 R) :=
    (clippedInverse_continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [DiscCoercivity.integral_ball hR hi]
  have he (r : ℝ) (hr : r ∈ Icc 0 R) :
      r * (∫ t in (0:ℝ)..2*Real.pi, f (EuclideanSpace.polar r t)) =
        (2*Real.pi) * (r * (max 1 r)⁻¹) := by
    simp [f,EuclideanSpace.norm_polar,abs_of_nonneg hr.1]
    ring
  have hf : Continuous (fun r : ℝ ↦ (2*Real.pi) * (r * (max 1 r)⁻¹)) :=
    (continuous_id.mul ((continuous_const.max continuous_id).inv₀
      (fun r ↦ (zero_lt_one.trans_le (le_max_left 1 r)).ne'))).const_mul _
  have h₁ (r : ℝ) (hr : r ∈ Icc 0 R) : (2*Real.pi) * (r * (max 1 r)⁻¹) ≤ 2*Real.pi := by
    have hh := (div_le_one (zero_lt_one.trans_le (le_max_left 1 r))).mpr (le_max_right 1 r)
    rw [div_eq_mul_inv] at hh
    exact mul_le_of_le_one_right (by positivity) hh
  have hd := intervalIntegral.integral_mono_on hR (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable (μ := volume) _ _) h₁
  rw [intervalIntegral.integral_const] at hd
  refine (le_of_eq ?_).trans (hd.trans_eq (by simp [smul_eq_mul,mul_comm]))
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hR] at hr
  exact he r hr

theorem connectionWeight_integral {ε d : ℝ} (he : 0 < ε) (he₄ : ε ≤ 1/4) (hd : 0 < d) (hd' : d ≤ 1)
    (hR : 1 ≤ 4*d/ε) (hlog : ε^(1/8:ℝ)*|Real.log ε| ≤ 1) :
    (∫ y in ball 0 (4*d/ε), connectionWeight ε y) ≤ 16*Real.pi := by
  let R := 4*d/ε
  let f (y : ℝ²) := (max 1 ‖y‖)⁻¹
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hf : Continuous f := clippedInverse_continuous
  have h (g : ℝ² → ℝ) (hg : Continuous g) : IntegrableOn g (ball 0 R) :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h₁ := clippedInverse_integral hR₀
  have he₁ : ε ≤ 1 := he₄.trans (by norm_num)
  have he' : ε^(1/8:ℝ) ≤ 1 := Real.rpow_le_one he.le he₁ (by norm_num)
  have e : ε^(9/8:ℝ) = ε * ε^(1/8:ℝ) := by
    rw [show (9/8:ℝ) = 1+1/8 by norm_num,Real.rpow_add he,Real.rpow_one]
  have hεR : ε * R ≤ 4 := by
    dsimp only [R]
    rw [mul_div_cancel₀ _ he.ne']
    linarith only [hd']
  have hb₁ : ε^(9/8:ℝ)* (∫ y in ball 0 R, f y) ≤ 8*Real.pi := by
    have H := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg he.le (9/8:ℝ))
    have HH := mul_le_mul hεR he' (Real.rpow_nonneg he.le (1/8:ℝ)) (by norm_num)
    have H' := mul_le_mul_of_nonneg_left HH (by positivity : 0 ≤ 2*Real.pi)
    rw [e] at H
    rw [e]
    exact H.trans (show ε * ε^(1/8:ℝ) * (2 * Real.pi * R) ≤ 8*Real.pi by nlinarith only [H'])
  have hb₂ : ε^(1/8:ℝ) * (∫ y in ball 0 R, f y^2) ≤ 5*Real.pi := by
    rw [inverse_radius_mass hR]
    have H := Projections.projection_log_radius he he₄ hd hd'
    have hh := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg he.le (1/8:ℝ))
    have hh' : ε^(1/8:ℝ)*Real.log R ≤ 2 := by
      dsimp only [R] at *
      nlinarith only [hh,hlog]
    have H' := mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ 2*Real.pi)
    have H'' := mul_le_mul_of_nonneg_right he' Real.pi_pos.le
    nlinarith only [H',H'']
  change ∫ y in ball 0 R, (f y^3 + ε^(1/8:ℝ)*f y^2) + ε^(9/8:ℝ)*f y ≤ _
  have hiA : IntegrableOn (fun y ↦ f y^3) (ball 0 R) := h _ (hf.pow 3)
  have hiB : IntegrableOn (fun y ↦ ε^(1/8:ℝ)*f y^2) (ball 0 R) := h _ ((hf.pow 2).const_mul _)
  have hiC : IntegrableOn (fun y ↦ ε^(9/8:ℝ)*f y) (ball 0 R) := h _ (hf.const_mul _)
  have hh := integral_add (hiA.add hiB) hiC
  have hh' := integral_add hiA hiB
  simp only [Pi.add_apply] at hh hh'
  rw [hh,hh',integral_const_mul,integral_const_mul]
  have hb₃ : (∫ y in ball 0 R, f y^3) ≤ 3*Real.pi := gram_envelope_integral hR
  linarith only [hb₃,hb₂,hb₁]

end GPFilament.LiftRate

end
