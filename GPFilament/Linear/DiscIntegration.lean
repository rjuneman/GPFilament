/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscBlocks

/-! # Integration of the angular series over the radial interval -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

open EuclideanSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem continuous_integrable_ball {f : ℝ² → ℝ} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (ball 0 R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) R)).mono_set ball_subset_closedBall

theorem integral_ball_average {f : ℝ² → ℝ} {R : ℝ} (hR : 0 ≤ R) (hf : IntegrableOn f (ball 0 R)) :
    (∫ y in ball 0 R, f y) = (2 * Real.pi) * ∫ r in (0 : ℝ)..R, r * average (fun t ↦ f (polar r t)) := by
  rw [integral_ball hR hf,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  have hper : Periodic (fun t ↦ f (polar r t)) (2 * Real.pi) := by
    intro t
    simp [polar,Real.sin_add_two_pi,Real.cos_add_two_pi]
  have he := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,zero_add] at he
  dsimp only [average,smul_eq_mul]
  rw [← he]
  field_simp [Real.pi_pos.ne']

theorem polar_integrable_ball {f : ℝ² → ℝ} {R : ℝ} (hR : 0 ≤ R) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F polarDomain) (hF₀ : ∀ p ∈ polarDomain, 0 ≤ F p)
    (he : ∀ r > 0, ∀ t, F (r,t) = r * f (polar r t))
    (hi : IntervalIntegrable (fun r ↦ ∫ t in -Real.pi..Real.pi, F (r,t)) volume 0 R) :
    IntegrableOn f (ball (0 : ℝ²) R) := by
  rw [← integrable_indicator_iff isOpen_ball.measurableSet]
  apply (integrableOn_comp_polar_iff _).1
  let S := Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hFint : IntegrableOn F S := by
    unfold IntegrableOn S
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    have hmeas : AEStronglyMeasurable F ((volume.restrict (Ioo (0 : ℝ) R)).prod
        (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
      exact (hF.mono (show S ⊆ polarDomain from fun p hp ↦ hp.1.1)).aestronglyMeasurable hS
    refine (integrable_prod_iff hmeas).2 ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hc : Continuous (fun t ↦ F (r,t)) :=
        hF.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ hr.1)
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · have hI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hR).1 hi
      refine hI.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      change (∫ t in -Real.pi..Real.pi, F (r,t)) = ∫ t in Ioo (-Real.pi) Real.pi, ‖F (r,t)‖
      rw [intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [Real.norm_of_nonneg (hF₀ (r,t) hr.1)]
  have hFI : Integrable (S.indicator F) := hFint.integrable_indicator hS
  refine hFI.integrableOn.congr_fun ?_ (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have hr : 0 < p.1 := hp.1
  have hm : polar p.1 p.2 ∈ ball (0 : ℝ²) R ↔ p.1 < R := by
    rw [mem_ball,dist_zero_right,norm_polar,abs_of_pos hr]
  change S.indicator F p = p.1 * (ball (0 : ℝ²) R).indicator f (polar p.1 p.2)
  by_cases h : p.1 < R
  · rw [indicator_of_mem (show p ∈ S from ⟨⟨hr,h⟩,hp.2⟩),indicator_of_mem (hm.2 h),he p.1 hr p.2]
  · rw [indicator_of_notMem (show p ∉ S from fun hp' ↦ h hp'.1.2),indicator_of_notMem (fun hy ↦ h (hm.1 hy)),mul_zero]

theorem densities_continuous {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z) :
    Continuous (planarFormDensity w z) ∧ Continuous (planarEnergyDensity w z) := by
  have hG : Continuous (planarGradSq z) := by
    unfold planarGradSq
    exact continuous_finsetSum _ (fun j _ ↦ ((hz.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow _)
  have hW : Continuous (vortex w) := hw.contDiff_vortex.continuous
  have hχ : Continuous (fun y : ℝ² ↦ w ‖y‖) := hw.continuousOn.comp_continuous continuous_norm fun _ ↦ norm_nonneg _
  have hM := hz.continuous.norm.pow 2
  have hA : Continuous (fun y ↦ ⟪vortex w y,z y⟫_ℝ ^ 2) := (hW.inner hz.continuous).pow 2
  have hd : Continuous (fun y : ℝ² ↦ 1 + ‖y‖ ^ 2) := continuous_const.add (continuous_norm.pow 2)
  exact ⟨(hG.sub ((continuous_const.sub (hχ.pow 2)).mul hM)).add (hA.const_mul 2),
    (hG.add (hM.div hd fun _ ↦ by positivity)).add hA⟩

theorem original_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (fun r ↦ r * average (polarForm w (slice z) r)) volume 0 R ∧
      IntervalIntegrable (fun r ↦ r * average (polarEnergy w (slice z) r)) volume 0 R := by
  obtain ⟨hD,hE⟩ := densities_continuous hw hz
  have hI {f : ℝ² → ℝ} (hf : Continuous f) :
      IntervalIntegrable (fun r ↦ r * average (fun t ↦ f (polar r t))) volume 0 R := by
    have hp : Continuous (Function.uncurry (fun r t ↦ f (polar r t))) := hf.comp continuous_polar
    have hc : Continuous (fun r ↦ average (fun t ↦ f (polar r t))) := by
      unfold average
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hp (-Real.pi) Real.pi).const_smul ((2 * Real.pi)⁻¹ : ℝ)
    exact (continuous_id.mul hc).intervalIntegrable _ _
  constructor
  · refine (hI hD).congr fun r hr ↦ ?_
    rw [uIoc_of_le hR] at hr
    congr 1
    unfold average
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ (densities_polar hr.1 (hz.differentiable (by simp) _)).1
  · refine (hI hE).congr fun r hr ↦ ?_
    rw [uIoc_of_le hR] at hr
    congr 1
    unfold average
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ (densities_polar hr.1 (hz.differentiable (by simp) _)).2

end GPFilament.DiscCoercivity
