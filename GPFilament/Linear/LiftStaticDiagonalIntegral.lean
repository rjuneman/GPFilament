/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticDiagonal
import GPFilament.Analysis.SobolevEmbedding
import GPFilament.Linear.RegionalGeometry

/-! # Integrating the paired source bounds over the parameter circle -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped InnerProductSpace

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem coeff_norm_product {B : FilamentData} (hε : 0 < B.ε) (hL : 0 ≤ B.L)
    {a b : ℝ → ℝ²} (ha : Continuous a) (hb : Continuous b) :
    B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, ‖a s‖ * ‖b s‖) ≤
      √(B.coeffSq a) * √(B.coeffSq b) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 B.L)
  have hA : Integrable (fun s ↦ ‖a s‖ ^ 2) ν := by
    have h := (ha.norm.pow 2).intervalIntegrable (μ := volume) 0 B.L
    exact h.1
  have hB : Integrable (fun s ↦ ‖b s‖ ^ 2) ν := by
    have h := (hb.norm.pow 2).intervalIntegrable (μ := volume) 0 B.L
    exact h.1
  have hh := SobolevEmbedding.integral_mul_le_sqrt (μ := ν)
    ha.norm.aestronglyMeasurable hb.norm.aestronglyMeasurable hA hB
  simp only [abs_mul,abs_norm] at hh
  unfold FilamentData.coeffSq
  simp only [intervalIntegral.integral_of_le hL]
  change B.ε⁻¹ * (∫ s, ‖a s‖ * ‖b s‖ ∂ν) ≤
    √(B.ε⁻¹ * ∫ s, ‖a s‖ ^ 2 ∂ν) * √(B.ε⁻¹ * ∫ s, ‖b s‖ ^ 2 ∂ν)
  rw [Real.sqrt_mul (inv_nonneg.mpr hε.le),Real.sqrt_mul (inv_nonneg.mpr hε.le)]
  calc
    _ ≤ B.ε⁻¹ * (√(∫ s, ‖a s‖ ^ 2 ∂ν) * √(∫ s, ‖b s‖ ^ 2 ∂ν)) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hε.le)
    _ = _ := by
      nth_rw 1 [← Real.sq_sqrt (inv_nonneg.mpr hε.le)]
      ring

theorem paired_integral_bound {B : FilamentData} {t : ℝ} (hε : 0 < B.ε) (hL : 0 ≤ B.L)
    {a b : ℝ → ℝ²} (ha : Continuous a) (hb : Continuous b)
    {G : ℝ → ℝ² → ℂ} {u : ℝ³ → ℂ}
    (hG : ContinuousOn (uncurry G) (univ ×ˢ closedBall 0 B.R))
    (hu : Continuous u) (hpoint : Continuous (uncurry (B.point t)))
    {W : ℝ² → ℝ} (hW : Continuous W) (hW₀ : ∀ y, 0 ≤ W y)
    (h : ∀ s y, y ∈ ball (0 : ℝ²) B.R →
      |⟪G s y,u (B.point t s y)⟫_ℝ| ≤ W y * (‖a s‖ * ‖b s‖)) :
    |sourcePairing B t G u| ≤ (∫ y in ball 0 B.R, W y) *
      (√(B.coeffSq a) * √(B.coeffSq b)) := by
  let V := ball (0 : ℝ²) B.R
  let F (p : ℝ × ℝ²) := ⟪G p.1 p.2,u (B.point t p.1 p.2)⟫_ℝ
  let I (s : ℝ) := ∫ y in V, F (s,y)
  let A (s : ℝ) := ‖a s‖ * ‖b s‖
  let M := ∫ y in V, W y
  have hFc : ContinuousOn F (univ ×ˢ closedBall 0 B.R) :=
    hG.inner (hu.comp hpoint).continuousOn
  have hI : IntervalIntegrable I volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball ((hFc.mono
      (prod_mono (subset_univ _) (subset_rfl : closedBall (0 : ℝ²) B.R ⊆ _))).integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall _ _)) |>.mono_set
          (prod_mono (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self) ball_subset_closedBall))
  have hM : 0 ≤ M := integral_nonneg hW₀
  have hW' : IntegrableOn W V :=
    (hW.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsection (s : ℝ) : |I s| ≤ M * A s := by
    have hB : IntegrableOn (fun y ↦ F (s,y)) V :=
      ((hFc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy ↦ ⟨mem_univ _,hy⟩)).integrableOn_compact
          (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hh := norm_integral_le_of_norm_le (hW'.mul_const (A s))
      ((ae_restrict_mem measurableSet_ball).mono fun y hy ↦
        (Real.norm_eq_abs _).trans_le (h s y hy))
    rw [Real.norm_eq_abs,integral_mul_const] at hh
    exact hh
  have ht := intervalIntegral.integral_mono_on hL hI.abs
    ((ha.norm.mul hb.norm).const_mul M |>.intervalIntegrable (μ := volume) 0 B.L) (fun s _ ↦ hsection s)
  unfold sourcePairing
  change |B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, I s)| ≤ _
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hε.le)]
  have he := (intervalIntegral.abs_integral_le_integral_abs hL).trans ht
  rw [intervalIntegral.integral_const_mul] at he
  calc
    _ ≤ B.ε⁻¹ * (M * ∫ s in (0 : ℝ)..B.L, A s) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hε.le)
    _ = M * (B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, A s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (coeff_norm_product hε hL ha hb) hM

end GPFilament.LiftStatic

end
