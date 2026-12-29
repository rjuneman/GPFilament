/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.RegionalDisc
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Smoothness of the fixed-core measurements -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem coreMoment_smooth {w K B t} (H : IsStaticBackground w K B t)
    (hw : IsVortexProfile w) (he : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {χ : ℝ → ℝ} (hc : Continuous χ) (hp : ∀ r, 0 ≤ χ r)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (j : Fin 2) :
    ContDiff ℝ ∞ (fun s ↦ B.coreMoment t w χ h j s) := by
  obtain ⟨Z,hZ,hZE⟩ := Regional.extend_reduced H hw he hh
  let D := ball (0 : ℝ²) B.R
  let W (y : ℝ²) := ENNReal.ofReal (χ ‖y‖)
  let m := (volume : Measure ℝ²).withDensity W
  let F (s : ℝ) (y : ℝ²) := ⟪fderiv ℝ (vortex w) y (EuclideanSpace.single j 1),Z (s,y)⟫_ℝ
  have hF : ContDiff ℝ ∞ (uncurry F) :=
    (((hw.contDiff_vortex.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp
      contDiff_snd).clm_apply contDiff_const).inner ℝ hZ
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : ℝ²) B.R).exists_bound_of_continuousOn
    ((hc.comp continuous_norm).continuousOn)
  have hm : m D ≠ ⊤ := by
    refine ne_of_lt ?_
    unfold m
    rw [withDensity_apply _ measurableSet_ball]
    calc
      _ ≤ ∫⁻ y in D, ENNReal.ofReal A := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hA y (ball_subset_closedBall hy)))
      _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top)
  have hs : ContDiff ℝ ∞ (fun s ↦ ∫ y in D, F s y ∂m) :=
    hF.parametric_integral (isCompact_closedBall (0 : ℝ²) B.R) ball_subset_closedBall hm
  have hEq : (fun s ↦ ∫ y in D, F s y ∂m) = fun s ↦ B.coreMoment t w χ h j s := by
    funext s
    unfold m W D FilamentData.coreMoment cutoffMoment
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (f := fun y : ℝ² ↦ ENNReal.ofReal (χ ‖y‖))
      (hc.comp continuous_norm).measurable.ennreal_ofReal.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (F s) measurableSet_ball]
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp only [ENNReal.toReal_ofReal (hp ‖y‖),F,smul_eq_mul, hZE s (ball_subset_closedBall hy)]
  exact hEq ▸ hs

/-- Differentiation on a fixed disc needs joint continuity of the integrand and its axial derivative. -/
theorem disc_hasDerivAt_integral {R : ℝ} {F D : ℝ → ℝ² → ℝ}
    (hF : Continuous (uncurry F)) (hD : Continuous (uncurry D))
    (h : ∀ s y, HasDerivAt (fun u ↦ F u y) (D s y) s) (s : ℝ) :
    HasDerivAt (fun u ↦ ∫ y in ball 0 R, F u y) (∫ y in ball 0 R, D s y) s := by
  let Ω := ball (0 : ℝ²) R
  let ν := (volume : Measure ℝ²).restrict Ω
  have : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hFs (u : ℝ) : Continuous (F u) := hF.comp (continuous_const.prodMk continuous_id)
  have hDs (u : ℝ) : Continuous (D u) := hD.comp (continuous_const.prodMk continuous_id)
  have hI : Integrable (F s) ν :=
    ((hFs s).continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) R)).mono_set
      ball_subset_closedBall
  obtain ⟨A,hA⟩ := ((isCompact_closedBall s 1).prod (isCompact_closedBall (0 : ℝ²) R)).exists_bound_of_continuousOn
    hD.continuousOn
  have hbound : ∀ᵐ y ∂ν, ∀ u ∈ ball s 1, ‖D u y‖ ≤ A := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    intro u hu
    exact hA (u,y) ⟨ball_subset_closedBall hu,ball_subset_closedBall hy⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s one_pos)
    (Filter.Eventually.of_forall fun u ↦ (hFs u).aestronglyMeasurable) hI
    (hDs s).aestronglyMeasurable hbound (integrable_const A)
    (Filter.Eventually.of_forall fun y u _ ↦ h u y)).2

/-- Differentiate the core moment under the integral with the radial cutoff held fixed. -/
theorem coreMoment_deriv {w K B t} (H : IsStaticBackground w K B t)
    (hw : IsVortexProfile w) (he : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {χ : ℝ → ℝ} (hc : Continuous χ)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (j : Fin 2) (s : ℝ) :
    deriv (fun u ↦ B.coreMoment t w χ h j u) s =
      ∫ y in ball 0 B.R, χ ‖y‖ * ⟪fderiv ℝ (vortex w) y (EuclideanSpace.single j 1),
        deriv (fun u ↦ B.reduced t w h u y) s⟫_ℝ := by
  obtain ⟨Z,hZ,hZE⟩ := Regional.extend_reduced H hw he hh
  let Q (y : ℝ²) := fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)
  let dZ (s : ℝ) (y : ℝ²) := fderiv ℝ Z (s,y) (1,0)
  let F (s : ℝ) (y : ℝ²) := χ ‖y‖ * ⟪Q y,Z (s,y)⟫_ℝ
  let D (s : ℝ) (y : ℝ²) := χ ‖y‖ * ⟪Q y,dZ s y⟫_ℝ
  have hQ : Continuous Q := (hw.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdZ : Continuous (uncurry dZ) := (hZ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hF : Continuous (uncurry F) := ((hc.comp continuous_norm).comp continuous_snd).mul
    ((hQ.comp continuous_snd).inner hZ.continuous)
  have hD : Continuous (uncurry D) := ((hc.comp continuous_norm).comp continuous_snd).mul
    ((hQ.comp continuous_snd).inner hdZ)
  have hd (u : ℝ) (y : ℝ²) : HasDerivAt (fun v ↦ Z (v,y)) (dZ u y) u := by
    exact ((hZ.differentiable (by simp) (u,y)).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u y)))
  have hFD (u : ℝ) (y : ℝ²) : HasDerivAt (fun v ↦ F v y) (D u y) u :=
    by simpa only [F,D,inner_zero_left,add_zero] using
      (((hasDerivAt_const u (Q y)).inner ℝ (hd u y)).const_mul (χ ‖y‖))
  have hEq : (fun u ↦ B.coreMoment t w χ h j u) = fun u ↦ ∫ y in ball 0 B.R, F u y := by
    funext u
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    simp only [F,Q,hZE u (ball_subset_closedBall hy)]
  rw [hEq,(disc_hasDerivAt_integral hF hD hFD s).deriv]
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  change D s y = χ ‖y‖ * ⟪Q y,deriv (fun u ↦ B.reduced t w h u y) s⟫_ℝ
  rw [show (fun u ↦ B.reduced t w h u y) = (fun u ↦ Z (u,y)) from
    funext (fun u ↦ (hZE u (ball_subset_closedBall hy)).symm), (hd s y).deriv]

end GPFilament.Projections

end
