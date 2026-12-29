/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramProduct
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.DiscGeometry
import all GPFilament.Wave.FamilyIntegral

/-! # Integration of the Gram density and its parameter derivatives -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The integrable envelope used for the Gram density and its parameter derivatives. -/
def gramEnvelope (y : ℝ²) : ℝ := (max 1 ‖y‖)⁻¹ ^ 3

theorem gram_envelope_continuous : Continuous gramEnvelope :=
  ((continuous_const.max continuous_norm).inv₀ (fun y ↦
    (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne')).pow 3

theorem gram_envelope_integral {R : ℝ} (hR : 1 ≤ R) :
    (∫ y in ball 0 R, gramEnvelope y) ≤ 3 * Real.pi := by
  have hi : IntegrableOn gramEnvelope (ball 0 R) :=
    (gram_envelope_continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [DiscCoercivity.integral_ball (zero_le_one.trans hR) hi]
  have hcut : (∫ r in (0 : ℝ)..R, r * ∫ t in (0 : ℝ)..2 * Real.pi,
      gramEnvelope (EuclideanSpace.polar r t)) =
      ∫ r in (0 : ℝ)..R, (2 * Real.pi) * (r * (max 1 r)⁻¹ ^ 3) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (zero_le_one.trans hR)] at hr
    simp [gramEnvelope, EuclideanSpace.norm_polar, abs_of_nonneg hr.1]
    ring
  rw [hcut, intervalIntegral.integral_const_mul]
  have hc : Continuous (fun r : ℝ ↦ r * (max 1 r)⁻¹ ^ 3) :=
    continuous_id.mul (((continuous_const.max continuous_id).inv₀ (fun r ↦
      (zero_lt_one.trans_le (le_max_left 1 r)).ne')).pow 3)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 R)]
  have h₀ : (∫ r in (0 : ℝ)..1, r * (max 1 r)⁻¹ ^ 3) = 1 / 2 := by
    calc
      _ = ∫ r in (0 : ℝ)..1, r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le zero_le_one] at hr
        simp [max_eq_left hr.2]
      _ = _ := by simp
  have h₁ : (∫ r in (1 : ℝ)..R, r * (max 1 r)⁻¹ ^ 3) = 1 - R⁻¹ := by
    have hder (r : ℝ) (hr : r ∈ uIcc (1 : ℝ) R) :
        HasDerivAt (fun x : ℝ ↦ -x⁻¹) (r * (max 1 r)⁻¹ ^ 3) r := by
      rw [uIcc_of_le hR] at hr
      have hr₀ := zero_lt_one.trans_le hr.1
      convert ((hasDerivAt_inv hr₀.ne').neg) using 1
      rw [max_eq_right hr.1]
      field_simp [hr₀.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)]
    simp [sub_eq_add_neg, add_comm]
  rw [h₀,h₁]
  nlinarith only [mul_nonneg Real.pi_pos.le (inv_nonneg.mpr (zero_le_one.trans hR))]

theorem gram_density_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦ gramDensity B i j p.1.1 p.1.2 p.2)
      ((univ ×ˢ Icc 0 B.T) ×ˢ closedBall 0 B.R) := by
  let A (p : (ℝ × ℝ) × ℝ²) := ((p.1.1,p.2),p.1.2)
  have hA : ContDiff ℝ ∞ A := (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_fst.snd
  have hm : MapsTo A ((univ ×ˢ Icc 0 B.T) ×ˢ closedBall 0 B.R) (univ ×ˢ Icc 0 B.T) :=
    fun _ h ↦ ⟨mem_univ _,h.1.2⟩
  have harea := (LiftGeometry.area_smooth H).comp hA.contDiffOn hm
  have htr (k : Fin 2) := (LiftGeometry.translation_smooth H k).comp hA.contDiffOn hm
  exact harea.mul ((contDiffOn_const.mul (htr i)).inner ℝ (htr j))

/-- For a smooth compact disc integrand, the derivative of a section integral is the integral of the section derivative. -/
theorem gram_integral_derivative {S : Set ℝ} {R : ℝ} {f : ℝ × ℝ² → ℝ}
    (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ closedBall 0 R)) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt (fun u ↦ ∫ y in ball 0 R, f (u,y))
      (∫ y in ball 0 R, derivWithin (fun u ↦ f (u,y)) S x) S x := by
  let D (p : ℝ × ℝ²) : ℝ →L[ℝ] ℝ :=
    (fderivWithin ℝ f (S ×ˢ closedBall 0 R) p).comp (ContinuousLinearMap.inl ℝ ℝ ℝ²)
  have hball : UniqueDiffOn ℝ (closedBall (0 : ℝ²) R) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ hR.ne']
      exact ⟨0,mem_ball_self hR⟩)
  have hD : ContinuousOn D (S ×ˢ closedBall 0 R) :=
    (continuous_id.clm_comp_const (ContinuousLinearMap.inl ℝ ℝ ℝ²)).comp_continuousOn
      (hf.fderivWithin (hu.prod hball) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousOn
  have hd (u : ℝ) (hu' : u ∈ S) (y : ℝ²) (hy : y ∈ closedBall 0 R) :
      HasFDerivWithinAt (fun a ↦ f (a,y)) (D (u,y)) S u :=
    Wave.partial_hasFDeriv hf hu' hy
  have hI : IntegrableOn (fun y ↦ D (x,y)) (ball 0 R) :=
    ((hD.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ show (x,y) ∈ S ×ˢ closedBall 0 R from ⟨hx,hy⟩)).integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h := (Wave.compact_integral_derivative (μ := volume) hS (isCompact_closedBall _ _) ball_subset_closedBall
    hf.continuousOn hD hd hx).hasDerivWithinAt
  rw [ContinuousLinearMap.integral_apply hI] at h
  convert h using 1
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  exact (hd x hx y (ball_subset_closedBall hy)).hasDerivWithinAt.derivWithin (hu x hx)

theorem gram_integral_le_envelope {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) {f : ℝ² → ℝ}
    (hf : ∀ y ∈ ball (0 : ℝ²) R, |f y| ≤ M * gramEnvelope y) :
    |∫ y in ball 0 R, f y| ≤ (3 * Real.pi) * M := by
  have hh : IntegrableOn (fun y ↦ M * gramEnvelope y) (ball 0 R) :=
    ((gram_envelope_continuous.const_mul M).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h := norm_integral_le_of_norm_le (f := f) hh
    ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall fun y hy ↦
      by simpa only [Real.norm_eq_abs] using hf y hy))
  rw [Real.norm_eq_abs,integral_const_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (gram_envelope_integral hR) hM).trans_eq (mul_comm _ _))


end GPFilament.LiftSize

end
