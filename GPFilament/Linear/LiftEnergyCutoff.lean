/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyJet
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry

/-! # Cutoff derivative estimates in the lift coordinates -/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A smooth function constant outside a fixed disc has a bounded first derivative. -/
theorem lift_cutoff_model_bound {f : ℝ² → ℝ} (hf : ContDiff ℝ ∞ f)
    {r c : ℝ} (h : ∀ y, r < ‖y‖ → f y = c) :
    ∃ C ≥ 0, ∀ y, ‖fderiv ℝ f y‖ ≤ C := by
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : ℝ²) r).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨max A 0,le_max_right _ _,?_⟩
  intro y
  by_cases hy : ‖y‖ ≤ r
  · exact (hA y (mem_closedBall_zero_iff.mpr hy)).trans (le_max_left _ _)
  · have hh : f =ᶠ[𝓝 y] fun _ ↦ c := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hy)]
        with z hz using h z hz
    simpa only [hh.fderiv_eq,fderiv_fun_const,norm_zero] using (le_max_right A 0)

/-- The derivative of a rescaled cutoff gains the inverse scale. -/
theorem lift_cutoff_dilation {f : ℝ² → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} (hC : ∀ y, ‖fderiv ℝ f y‖ ≤ C) {R : ℝ} (hR : 0 < R) (y : ℝ²) :
    EnergyJet (fun z ↦ f (R⁻¹ • z)) y ‖f (R⁻¹ • y)‖ (C / R) := by
  let L : ℝ² →L[ℝ] ℝ² := R⁻¹ • ContinuousLinearMap.id ℝ ℝ²
  have hh := (hf (L y)).hasFDerivAt.comp y L.hasFDerivAt
  change HasFDerivAt (fun z ↦ f (R⁻¹ • z)) _ y at hh
  refine ⟨hh.differentiableAt,le_rfl,?_⟩
  rw [hh.fderiv,div_eq_mul_inv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hL : ‖L‖ ≤ R⁻¹ := by
    simp [L,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  exact mul_le_mul (hC _) hL (norm_nonneg _) ((norm_nonneg (fderiv ℝ f (L y))).trans (hC (L y)))

/-- The large matching cutoff has a derivative bounded by the inverse tube radius. -/
theorem lift_matching_cutoff_jet : ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ y : ℝ²,
    EnergyJet (matchingCutoff (R / 4)) y 1 (C / R) := by
  obtain ⟨C,hC,h⟩ := lift_cutoff_model_bound (Matching.cutoff_smooth 1)
    (r := 1) (c := 0) (fun y hy ↦ Matching.cutoff_zero one_pos (by linarith))
  refine ⟨4*C,by positivity,?_⟩
  intro R hR y
  have hs : (fun z : ℝ² ↦ matchingCutoff 1 ((R / 4)⁻¹ • z)) = matchingCutoff (R / 4) := by
    funext z
    unfold matchingCutoff
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity : 0 ≤ R / 4)),div_one,div_eq_mul_inv ‖z‖ (R / 4),mul_comm (R / 4)⁻¹ ‖z‖]
  have hb := lift_cutoff_dilation ((Matching.cutoff_smooth 1).differentiable (by simp)) h
    (show 0 < R/4 by positivity) y
  rw [hs] at hb
  refine hb.mono ?_ (by rw [show C / (R / 4) = 4 * C / R by ring])
  rw [Real.norm_eq_abs]
  unfold matchingCutoff
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The cutoff of the core transition has a uniformly bounded derivative when the core radius is at least one. -/
theorem lift_core_cutoff_jet : ∃ C ≥ 0, ∀ (B : FilamentData), 1 ≤ B.r₁ → ∀ y : ℝ²,
    EnergyJet (fun z : ℝ² ↦ B.cut ‖z‖) y 1 C := by
  let F (z : ℝ²) := Real.smoothTransition ((‖z‖ ^ 2 - 1) / 3)
  have hF : ContDiff ℝ ∞ F :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  obtain ⟨C,hC,h⟩ := lift_cutoff_model_bound hF (r := 2) (c := 1) (fun y hy ↦ by
    apply Real.smoothTransition.one_of_one_le
    nlinarith only [sq_nonneg (‖y‖ - 2), hy])
  refine ⟨C,hC,?_⟩
  intro B hr y
  have hr₀ := zero_lt_one.trans_le hr
  have hf : (fun z : ℝ² ↦ F (B.r₁⁻¹ • z)) = fun z ↦ B.cut ‖z‖ := by
    funext z
    unfold F FilamentData.cut
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le),mul_pow,inv_pow,div_eq_mul_inv (‖z‖ ^ 2) (B.r₁ ^ 2),mul_comm (B.r₁ ^ 2)⁻¹ (‖z‖ ^ 2)]
  have hh := lift_cutoff_dilation (hF.differentiable (by simp)) h hr₀ y
  rw [hf] at hh
  refine hh.mono ?_ (div_le_self hC hr)
  change ‖(fun z ↦ F (B.r₁⁻¹ • z)) y‖ ≤ 1
  rw [hf,Real.norm_eq_abs,abs_of_nonneg (Regional.cut_mem B ‖y‖).1]
  exact (Regional.cut_mem B ‖y‖).2

end GPFilament.LiftSize

end
