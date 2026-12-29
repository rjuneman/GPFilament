/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseShell
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.DiscPhase

open EuclideanSpace DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem integral_cauchy {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {K S : Set X} (hK : IsCompact K) (hS : MeasurableSet S) (hSK : S ⊆ K) (hm : μ S < (⊤ : ENNReal))
    {f g : X → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K) :
    (∫ x in S, |f x| * |g x| ∂μ) ≤ √(∫ x in S, f x^2 ∂μ) * √(∫ x in S, g x^2 ∂μ) := by
  let ν := μ.restrict S
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using hm⟩
  have H (f : X → ℝ) (hf : ContinuousOn f K) : MemLp (fun x ↦ |f x|) (ENNReal.ofReal 2) ν := by
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf
    apply MemLp.of_bound ((hf.norm.mono hSK).aestronglyMeasurable hS) B
    filter_upwards [ae_restrict_mem hS (μ := μ)] with x hx
    simpa [Real.norm_eq_abs] using hB x (hSK hx)
  have hc : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hx := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hc
    (.of_forall fun x ↦ abs_nonneg (f x)) (.of_forall fun x ↦ abs_nonneg (g x)) (H f hf) (H g hg)
  simpa only [Real.sqrt_eq_rpow,Real.rpow_two,sq_abs] using hx

theorem interval_cauchy {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    (∫ x in a..b, |f x| * |g x|) ≤ √(∫ x in a..b, f x^2) * √(∫ x in a..b, g x^2) := by
  simp only [intervalIntegral.integral_of_le hab]
  exact integral_cauchy isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self (by simp) hf hg

theorem radial_diff {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {a b R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ R) :
    |zeroPhase w z b - zeroPhase w z a|^2 ≤
      (∫ r in (0:ℝ)..R, phaseMeanDensity w z r) * (∫ r in a..b, (w r^2*r)⁻¹) := by
  let f := zeroPhase w z
  let g (r : ℝ) := w r * √r * deriv f r
  let h (r : ℝ) := (w r * √r)⁻¹
  have hs : ∀ r ∈ Icc a b, 0 < r := fun r hr ↦ ha.trans_le hr.1
  have hfc : ContDiffOn ℝ 1 f (Ioi 0) := fun r hr ↦ (zeroPhase_smoothAt hw hz hr).contDiffWithinAt
  have hd : ContinuousOn (deriv f) (Icc a b) := by
    intro r hr
    exact (((zeroPhase_smoothAt hw hz (hs r hr)).derivWithin (m := 0) (by simp)).continuousAt).continuousWithinAt
  have hwc := hw.continuousOn.mono (show Icc a b ⊆ Ici 0 from fun r hr ↦ (hs r hr).le)
  have hgc : ContinuousOn g (Icc a b) := (hwc.mul Real.continuous_sqrt.continuousOn).mul hd
  have hhc : ContinuousOn h (Icc a b) := by
    intro r hr
    exact ((hwc.mul Real.continuous_sqrt.continuousOn) r hr).inv₀
      (mul_ne_zero (hw.pos (hs r hr)).ne' (Real.sqrt_pos.mpr (hs r hr)).ne')
  have hFTC : ∫ r in a..b, deriv f r = f b - f a :=
    intervalIntegral.integral_deriv_eq_sub
      (fun r hr ↦ (zeroPhase_smoothAt hw hz (hs r (by rwa [uIcc_of_le hab] at hr))).differentiableAt (by simp))
      (hd.intervalIntegrable_of_Icc hab)
  have hprod (r : ℝ) (hr : r ∈ Icc a b) : |g r| * |h r| = |deriv f r| := by
    rw [← abs_mul]
    dsimp [g,h]
    field_simp [(hw.pos (hs r hr)).ne', (Real.sqrt_pos.mpr (hs r hr)).ne']
  have hi : |f b - f a| ≤ √(∫ r in a..b, g r^2) * √(∫ r in a..b, h r^2) := by
    rw [← hFTC,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    have H := interval_cauchy hab hgc hhc
    have H' : (∫ r in a..b, |g r| * |h r|) = ∫ r in a..b, ‖deriv f r‖ :=
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le hab] at hr
        rw [hprod r hr,Real.norm_eq_abs]
    exact H'.symm.trans_le H
  have hg (r : ℝ) (hr : r ∈ Icc a b) : g r^2 = phaseMeanDensity w z r := by
    unfold g phaseMeanDensity f
    rw [mul_pow,mul_pow,Real.sq_sqrt (hs r hr).le]
    ring
  have hh (r : ℝ) (hr : r ∈ Icc a b) : h r^2 = (w r^2*r)⁻¹ := by
    unfold h
    rw [inv_pow,mul_pow,Real.sq_sqrt (hs r hr).le]
  have hgi : (∫ r in a..b, g r^2) = ∫ r in a..b, phaseMeanDensity w z r :=
    intervalIntegral.integral_congr fun r hr ↦ hg r (uIcc_of_le hab ▸ hr)
  have hhi : (∫ r in a..b, h r^2) = ∫ r in a..b, (w r^2*r)⁻¹ :=
    intervalIntegral.integral_congr fun r hr ↦ hh r (uIcc_of_le hab ▸ hr)
  have hpos : 0 < R := ha.trans_le (hab.trans hb)
  have hdom := phaseMean_integrable hw hz hpos
  have hE : (∫ r in a..b, phaseMeanDensity w z r) ≤ ∫ r in (0:ℝ)..R, phaseMeanDensity w z r := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hpos.le]
    exact setIntegral_mono_set hdom.1 ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall (fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1.le)))
      (show Ioc a b ⊆ Ioc 0 R from fun r hr ↦ ⟨ha.trans hr.1,hr.2.trans hb⟩).eventuallySubset
  have hN (u : ℝ → ℝ) : 0 ≤ ∫ r in a..b, u r^2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  calc
    _ ≤ (√(∫ r in a..b, g r^2)*√(∫ r in a..b, h r^2))^2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = (∫ r in a..b, g r^2)*(∫ r in a..b, h r^2) := by rw [mul_pow,Real.sq_sqrt (hN g),Real.sq_sqrt (hN h)]
    _ ≤ _ := by
      rw [hgi]
      exact (mul_le_mul_of_nonneg_right hE (hN h)).trans_eq (by rw [hhi])

theorem radial_diff_outer {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {c : ℝ} (hc : 0 < c) (hwc : ∀ r ≥ 1, c ≤ w r)
    {a b R : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ R) :
    |zeroPhase w z b - zeroPhase w z a|^2 ≤
      (∫ r in (0:ℝ)..R, phaseMeanDensity w z r) * (c⁻¹^2 * Real.log (b/a)) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hR : 0 ≤ R := ha₀.le.trans (hab.trans hb)
  have hE : 0 ≤ ∫ r in (0:ℝ)..R, phaseMeanDensity w z r :=
    intervalIntegral.integral_nonneg hR fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1
  refine (radial_diff hw hz ha₀ hab hb).trans (mul_le_mul_of_nonneg_left ?_ hE)
  have hw' := hw.continuousOn.mono (show Icc a b ⊆ Ici 0 from fun _ hr ↦ ha₀.le.trans hr.1)
  have hic : ContinuousOn (fun r ↦ (w r^2*r)⁻¹) (Icc a b) := fun r hr ↦
    (((hw'.pow 2).mul continuousOn_id) r hr).inv₀
      (mul_ne_zero (pow_ne_zero _ (hw.pos (ha₀.trans_le hr.1)).ne') (ha₀.trans_le hr.1).ne')
  have hjc : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc a b) := fun r hr ↦
    continuousWithinAt_id.inv₀ (ha₀.trans_le hr.1).ne'
  have hi := hic.intervalIntegrable_of_Icc (μ := volume) hab
  have hj := hjc.intervalIntegrable_of_Icc (μ := volume) hab
  rw [← integral_inv_of_pos ha₀ (ha₀.trans_le hab),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab hi (hj.const_mul _) fun r hr ↦ by
    rw [inv_pow,← mul_inv]
    exact inv_anti₀ (by have := ha₀.trans_le hr.1; positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hwc r (ha.trans hr.1)) 2) (ha₀.trans_le hr.1).le)

end GPFilament.DiscPhase
