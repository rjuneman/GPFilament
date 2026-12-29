/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramCoordinates
import GPFilament.Linear.LiftTube
import GPFilament.Phase.ResidualRadial

/-! # The inverse-radius decay of the planar translation fields -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The planar vortex is bounded by one, including at the origin. -/
theorem gram_vortex_norm_le {w : ℝ → ℝ} (hw : IsVortexProfile w) (y : ℝ²) :
    ‖GLSolvability.vortex w y‖ ≤ 1 := by
  rw [← vortex_eq, hw.norm_vortex]
  by_cases hy : y = 0
  · simp [hy, hw.apply_zero]
  · exact (hw.lt_one (norm_pos_iff.mpr hy)).le

/-- The derivative of the planar vortex has a uniform inverse-radius envelope. -/
theorem gram_vortex_fderiv_le {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ y : ℝ², ‖fderiv ℝ (GLSolvability.vortex w) y‖ ≤ C * (max 1 ‖y‖)⁻¹ := by
  obtain ⟨A, hA⟩ := hw.exists_iteratedDeriv_bound (n := 1) (by decide)
  have hc : Continuous (fderiv ℝ (GLSolvability.vortex w)) :=
    hw.toGL.contDiff_vortex.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ²) (1 : ℝ)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M (|A| + 1), (by positivity : 0 ≤ |A| + 1).trans (le_max_right _ _), ?_⟩
  intro y
  by_cases hy : ‖y‖ ≤ 1
  · rw [max_eq_left hy, inv_one, mul_one]
    exact (hM y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
  have hr : 1 ≤ ‖y‖ := le_of_not_ge hy
  have hr₀ := zero_lt_one.trans_le hr
  have hy₀ := norm_pos_iff.mp hr₀
  rw [max_eq_right hr]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro u
  rw [← vortex_eq, residual_vortex_fderiv hw hy₀, residualAmplitude_fderiv hw hy₀]
  have hunit := lift_residual_unit_sq hy₀
  have hu : ‖residualUnit y‖ = 1 := by nlinarith [norm_nonneg (residualUnit y)]
  have hrot := residual_norm_rot y
  have hrot' : ‖rotPlane y‖ = ‖y‖ := by nlinarith [norm_nonneg (rotPlane y)]
  have hw₁ : |w ‖y‖| ≤ 1 := by
    rw [abs_of_pos (hw.pos hr₀)]
    exact (hw.lt_one hr₀).le
  have hd : |deriv w ‖y‖| ≤ |A| * ‖y‖⁻¹ := by
    have H := hA ‖y‖ hr
    rw [iteratedDeriv_one] at H
    have hh : ‖y‖ ≤ ‖y‖ ^ (1 + 2 : ℕ) := by
      calc
        ‖y‖ = ‖y‖ * 1 := (mul_one _).symm
        _ ≤ ‖y‖ * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hr) hr₀.le
        _ = _ := by ring
    exact H.trans (by
      rw [← div_eq_mul_inv]
      exact (div_le_div_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) hr₀ hh))
  rw [norm_mul, hu, mul_one]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hr₀,
    abs_of_nonneg (sq_nonneg ‖y‖)]
  have h₀ : |deriv w ‖y‖| * |⟪y,u⟫_ℝ| / ‖y‖ ≤ |A| * ‖y‖⁻¹ * ‖u‖ := by
    apply (div_le_iff₀ hr₀).2
    calc
      _ ≤ (|A| * ‖y‖⁻¹) * (‖y‖ * ‖u‖) :=
        mul_le_mul hd (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have h₁ : |w ‖y‖| * |⟪rotPlane y,u⟫_ℝ| / ‖y‖ ^ 2 ≤ ‖y‖⁻¹ * ‖u‖ := by
    apply (div_le_iff₀ (sq_pos_of_pos hr₀)).2
    calc
      _ ≤ 1 * (‖y‖ * ‖u‖) := mul_le_mul hw₁ (hrot' ▸ abs_real_inner_le_norm (rotPlane y) u)
        (abs_nonneg _) zero_le_one
      _ = _ := by field_simp [hr₀.ne']
  refine (add_le_add h₀ h₁).trans ?_
  rw [← add_mul]
  have hh : |A| * ‖y‖⁻¹ + ‖y‖⁻¹ ≤ max M (|A| + 1) * ‖y‖⁻¹ := by
    calc
      _ = (|A| + 1) * ‖y‖⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hr₀.le)
  exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- On the fixed core the dephased translations differ from the vortex translations by a small error. -/
theorem gram_translation_core_error {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hε₁ : B.ε ≤ 1) (s : ℝ) (j : Fin 2)
    {y : ℝ²} (hy : ‖y‖ ≤ B.r₁) :
    ‖translationCore B t s j y -
      fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)‖ ≤
      3 * B.ε ^ (7 / 8 : ℝ) := by
  let e := EuclideanSpace.single j (1 : ℝ)
  let δ := B.ε ^ (7 / 8 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  obtain ⟨_,_,_,hε,_,hr₁,_,hrR,_⟩ := H.scales
  have hc : matchingCutoff (B.R / 4) y = 1 := Matching.cutoff_one (by positivity) (by linarith)
  have hyc : y ∈ closedBall (0 : ℝ²) (2 * B.r₁) := mem_closedBall_zero_iff.mpr (by linarith)
  have hcore := H.core s y hyc
  have hΘ := (H.corePhase s y hyc).1
  have hδ : δ ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hv : ‖B.v s y t‖ ≤ 2 := by
    calc
      ‖B.v s y t‖ = ‖B.v s y t - GLSolvability.vortex w y + GLSolvability.vortex w y‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (by linarith [hcore.1.trans hδ, gram_vortex_norm_le hw y])
  have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith)
  have hvd : DifferentiableAt ℝ (fun z ↦ B.v s z t) y :=
    ((H.smooth.2.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz ↦ ⟨mem_univ s,hz⟩)).contDiffAt (isOpen_ball.mem_nhds hyS)).differentiableAt (by simp)
  have hdW := hw.toGL.contDiff_vortex.differentiable (by simp) y
  have hD := hcore.2.1
  change ‖fderiv ℝ ((fun z ↦ B.v s z t) - GLSolvability.vortex w) y‖ ≤ δ at hD
  rw [fderiv_sub hvd hdW] at hD
  have hD₁ : ‖fderiv ℝ (fun z ↦ B.v s z t) y e -
      fderiv ℝ (GLSolvability.vortex w) y e‖ ≤ δ := by
    have hh := ((fderiv ℝ (fun z ↦ B.v s z t) y - fderiv ℝ (GLSolvability.vortex w) y).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg e))
    rw [he, mul_one] at hh
    exact hh
  have hΘ₁ : |fderiv ℝ (fun z ↦ B.Θ s z t) y e| ≤ δ := by
    simpa only [Real.norm_eq_abs, he, mul_one] using
      (((fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm e).trans
        (mul_le_mul_of_nonneg_right hΘ (norm_nonneg e)))
  unfold translationCore
  simp only [hc, Complex.ofReal_one, one_mul]
  change ‖(fderiv ℝ (fun z ↦ B.v s z t) y e +
    Complex.I * (fderiv ℝ (fun z ↦ B.Θ s z t) y e : ℝ) * B.v s y t) -
    fderiv ℝ (GLSolvability.vortex w) y e‖ ≤ 3 * δ
  rw [add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add hD₁ (mul_le_mul hΘ₁ hv (norm_nonneg _) (by dsimp [δ]; positivity))).trans_eq (by ring)

end GPFilament.LiftSize

end
