/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateJacobiResidual
import GPFilament.Linear.LiftRateSupport
import GPFilament.Linear.LiftRateSlab
import GPFilament.Linear.LiftTimeSupport
import GPFilament.Linear.ExteriorIntegral
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.SymplecticDerivBounds

/-! # Squared mass reserves for the residual part of the Jacobi identity -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter
open scoped ContDiff Topology InnerProductSpace Interval

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem residualSource_slab {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    IsSlabSobolev B.T (residualSource B a) := by
  obtain ⟨r,hr,hz⟩ := LiftGeometry.normal_support H.toIsMovingTube
  refine LiftGeometry.compact_slab (r := r) H.toIsMovingTube.positive.2.1
    (residualSource_smooth H ha hp) ?_
  intro t ht x hx
  simp [residualSource,hz ht hp x hx]

theorem residualSource_zero {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²} (hp : Periodic a B.L) {x : ℝ³}
    (hx : 15/64*B.R ≤ B.dist t x) : residualSource B a x t = 0 := by
  simp [residualSource,((lift_tube H.toIsMovingTube ht hp).2 x hx).1]

theorem residualSource_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (hp : Periodic a B.L) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    ‖residualSource B a (B.point t s y) t‖ ≤ B.ε^10*‖a s‖ := by
  let x := B.point t s y
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hv := ((lift_tube H.toIsMovingTube ht hp).1 s y hy).1
  have hN : ‖B.normalField t a x‖ ≤ ‖a s‖ := by
    change B.normalField t a x = _ at hv
    rw [hv,norm_smul,Real.norm_eq_abs,
      show ‖B.normalVector t (a s) s‖ = ‖a s‖ from H.tube.framed.normal_norm s (a s)]
    exact mul_le_of_le_one_left (norm_nonneg _) (gram_cutoff_abs_le B y)
  change ‖-fderiv ℝ (rescaledResidual B.c B.T B.V · t) x (B.normalField t a x)‖ ≤ _
  rw [norm_neg]
  exact (LiftStatic.residual_spatial_bound H x _).trans
    (mul_le_mul_of_nonneg_left hN (pow_nonneg H.scales.2.2.2.1.le _))

set_option maxHeartbeats 850000 in
theorem source_uniform_mass {w K P B μ t} (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1)
    {a : ℝ → ℝ²} (ha : Continuous a) {f : ℝ³ → ℂ} (hf : Continuous f)
    (hz : ∀ x, B.R ≤ B.dist t x → f x = 0) {E : ℝ}
    (h : ∀ s y, y ∈ ball (0:ℝ²) B.R → ‖f (B.point t s y)‖ ≤ E*‖a s‖) :
    (∫ x, ‖f x‖^2) ≤ (24*Real.pi*K)*(E/B.ε)^2*B.coeffSq a := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he := H.scales.2.2.2.1
  have hK := gram_background_K H
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hd₀ := H.toIsMovingTube.positive.2.2.2
  let F (s : ℝ) (y : ℝ²) := B.area t s y*‖f (B.point t s y)‖^2
  let M := (24*Real.pi*K)*(E/B.ε)^2
  have hF : Continuous (uncurry F) := by
    have hTube := LiftGeometry.large_tube H.toIsMovingTube ht
    exact (SymplecticDeriv.area_smooth_slice H.toIsMovingTube ht).continuous.mul
      ((hf.comp (Exterior.tubePoint_smooth hTube.framed).continuous).norm.pow 2)
  have hsub : uIoc 0 B.L ×ˢ ball (0:ℝ²) B.R ⊆ Icc 0 B.L ×ˢ closedBall 0 B.R :=
    prod_mono (by rw [uIoc_of_le H.scales.1.le]; exact Ioc_subset_Icc_self) ball_subset_closedBall
  have hi : IntegrableOn (uncurry F) (uIoc 0 B.L ×ˢ ball (0:ℝ²) B.R) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set hsub
  have hsec (s : ℝ) : ∫ y in ball (0:ℝ²) B.R, F s y ≤ M*‖a s‖^2 := by
    have hp (y : ℝ²) (hy : y ∈ ball 0 B.R) : ‖F s y‖ ≤ (3/2*K)*(E*‖a s‖)^2 := by
      dsimp only [F]
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul (gram_area_value H s (mem_ball_zero_iff.mp hy).le).1
        (pow_le_pow_left₀ (norm_nonneg _) (h s y hy) 2) (sq_nonneg _) (by positivity)
    have hb := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℝ²))
      ((isCompact_closedBall (0:ℝ²) B.R).measure_lt_top.trans_le' (measure_mono ball_subset_closedBall)) hp
    rw [Real.norm_eq_abs,Exterior.normBall_measureReal _ hR.le] at hb
    refine ((le_abs_self _).trans hb).trans ?_
    have hr : B.R ≤ 4/B.ε := by
      unfold FilamentData.R
      exact div_le_div_of_nonneg_right (by linarith only [hd]) he.le
    have hh := pow_le_pow_left₀ hR.le hr 2
    have hL := mul_le_mul_of_nonneg_right hh (show 0 ≤ (3/2*K)*(E*‖a s‖)^2*Real.pi by positivity)
    refine (le_of_eq (by ring)).trans (hL.trans_eq ?_)
    unfold M
    ring
  have hg : Continuous (fun x ↦ ‖f x‖^2) := hf.norm.pow 2
  rw [LiftTime.tube_integral H.toIsMovingTube ht hg (fun x hx ↦ by simp [hz x hx])]
  change B.ε⁻¹*(∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) B.R, F s y) ≤ M*B.coeffSq a
  calc
    _ ≤ B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, M*‖a s‖^2 := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on H.scales.1.le
        (Regional.intervalIntegrable_nested measurableSet_ball hi)
        (((ha.norm.pow 2).const_mul M).intervalIntegrable _ _) (fun s _ ↦ hsec s)) (inv_nonneg.mpr he.le)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; unfold FilamentData.coeffSq; ring

theorem residualSource_mass_bounds {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1)
    (hlog : 1 ≤ |Real.log B.ε|) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1) :
    let R := residualSource B a
    let DR := fun x ↦ movingDeriv B.T B.Y B.θ R x t
    (∫ x, ‖R x t‖^2) ≤ (24*Real.pi*K)*B.ε^18*B.coeffSq a ∧
      (∫ x, ‖DR x‖^2) ≤ (24*Real.pi*K)*(5+77*K)^2*B.ε^14*B.coeffSq a := by
  intro R DR
  have Ht := H t ht
  have ht₀ := Ht.toIsMovingTube.positive.2.1
  have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
  have he := Ht.scales.2.2.2.1
  have hK := gram_background_K Ht
  have hs := residualSource_slab Ht ha hp
  have hf := (Moving.slab_smooth_slice ht₀ hs ht).1.continuous
  have hD := (Moving.slab_smooth_slice ht₀ (movingDeriv_sobolev ht₀ Ht.data hs) ht).1.continuous
  have hz (τ : ℝ) (hτ : τ ∈ Icc 0 B.T) (x : ℝ³) (hx : 15/64*B.R ≤ B.dist τ x) : R x τ = 0 :=
    residualSource_zero (H τ hτ) hτ hp hx
  have h₀ (x : ℝ³) (hx : B.R ≤ B.dist t x) := hz t ht x (by linarith)
  have h₁ (x : ℝ³) (hx : B.R ≤ B.dist t x) : DR x = 0 :=
    movingDeriv_zero_of_dist Ht.toIsMovingTube ht hz (by linarith)
  refine ⟨(source_uniform_mass Ht hd ha.continuous hf h₀
      (fun s _ hy ↦ residualSource_bound Ht hp s hy)).trans_eq ?_,
    (source_uniform_mass Ht hd ha.continuous hD h₁
      (fun s _ hy ↦ residual_source_rate_le H ht ha hp hd he₁ hlog hsmall s hy)).trans_eq ?_⟩ <;>
    field_simp [he.ne']

end GPFilament.LiftRate

end
