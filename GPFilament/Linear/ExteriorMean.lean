/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Interval means, their derivatives, and their square bounds -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff Interval Topology

namespace GPFilament.Exterior

open PhaseKernel

def intervalMean (a b : ℝ) (f : ℝ → ℝ) : ℝ := (b-a)⁻¹ * ∫ t in a..b, f t

theorem intervalMean_const {a b : ℝ} (hab : a < b) (c : ℝ) :
    intervalMean a b (fun _ ↦ c) = c := by
  rw [intervalMean,intervalIntegral.integral_const,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (sub_pos.mpr hab).ne',one_mul]

theorem intervalMean_sub {a b : ℝ} {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    intervalMean a b (fun t ↦ f t-g t) = intervalMean a b f - intervalMean a b g := by
  rw [intervalMean,intervalIntegral.integral_sub hf hg,mul_sub]
  rfl

theorem intervalMean_mono {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) (h : ∀ t ∈ Icc a b, f t ≤ g t) :
    intervalMean a b f ≤ intervalMean a b g :=
  mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hab.le hf hg h) (by positivity)

theorem intervalMean_sq {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    (intervalMean a b f)^2 ≤ intervalMean a b (fun t ↦ f t^2) := by
  let m := intervalMean a b f
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hi₂ : IntervalIntegrable (fun t ↦ f t^2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab.le
  have hnon := intervalIntegral.integral_nonneg (μ := volume) hab.le (f := fun t ↦ (f t-m)^2) (fun _ _ ↦ sq_nonneg _)
  have he : (∫ t in a..b, (f t-m)^2) =
      (∫ t in a..b, f t^2) - 2*m*(∫ t in a..b, f t) + (b-a)*m^2 := by
    calc
      _ = ∫ t in a..b, f t^2 - (2*m)*f t + m^2 :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hi₂.sub (hi.const_mul _)) intervalIntegrable_const,
          intervalIntegral.integral_sub hi₂ (hi.const_mul _),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  have hm : ∫ t in a..b, f t = (b-a)*m := by
    rw [show (b-a)*m = (b-a)*((b-a)⁻¹*(∫ t in a..b, f t)) from rfl,← mul_assoc,
      mul_inv_cancel₀ (sub_pos.mpr hab).ne',one_mul]
  rw [he,hm] at hnon
  apply (le_inv_mul_iff₀ (sub_pos.mpr hab)).mpr
  change _ ≤ ∫ t in a..b, f t^2
  linarith

theorem intervalOsc_sq {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hD : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hC : ContinuousOn f' (Icc a b)) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    (f x-f y)^2 ≤ (b-a) * ∫ t in a..b, f' t^2 := by
  wlog hxy : y ≤ x generalizing x y
  · rw [← neg_sub,neg_sq]
    exact this hy hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hxy
  · simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact mul_nonneg (sub_nonneg.mpr hab.le) (intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _)
  have hsub : Icc y x ⊆ Icc a b := Icc_subset_Icc hy.1 hx.2
  have he : (∫ t in y..x, f' t) = f x - f y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun q hq ↦ hD q (hsub (by rwa [uIcc_of_le hxy.le] at hq)))
      ((hC.mono hsub).intervalIntegrable_of_Icc hxy.le)
  have hj := intervalMean_sq hxy (hC.mono hsub)
  rw [intervalMean,intervalMean, he, mul_pow, inv_pow] at hj
  have H := mul_le_mul_of_nonneg_left hj (sq_nonneg (x-y))
  have hn : x-y ≠ 0 := (sub_pos.mpr hxy).ne'
  have hrw : (x-y)^2*((x-y)⁻¹*(∫ t in y..x, f' t^2)) = (x-y)*(∫ t in y..x, f' t^2) := by
    field_simp [hn]
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn),one_mul,hrw] at H
  refine H.trans (mul_le_mul (by linarith [hx.2,hy.1]) ?_ ?_ (sub_nonneg.mpr hab.le))
  · exact intervalIntegral.integral_mono_interval hy.1 hxy.le hx.2
      (.of_forall fun _ ↦ sq_nonneg _) ((hC.pow 2).intervalIntegrable_of_Icc hab.le)
  · exact intervalIntegral.integral_nonneg hxy.le fun _ _ ↦ sq_nonneg _

theorem intervalMean_osc_sq {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hD : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hC : ContinuousOn f' (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    (f x-intervalMean a b f)^2 ≤ (b-a)*∫ t in a..b, f' t^2 := by
  have hf : ContinuousOn f (Icc a b) := fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt
  have hg := (continuousOn_const (c := f x)).sub hf
  have hi := hf.intervalIntegrable_of_Icc (μ := volume) hab.le
  have H := intervalMean_sq (f := fun t ↦ f x - f t) hab hg
  rw [intervalMean_sub intervalIntegrable_const hi,intervalMean_const hab] at H
  refine H.trans ?_
  have hi₂ : IntervalIntegrable (fun t ↦ (f x-f t)^2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab.le
  have HH := intervalMean_mono hab hi₂ intervalIntegrable_const (fun t ht ↦ intervalOsc_sq hab hD hC hx ht)
  rwa [intervalMean_const hab] at HH

theorem intervalMean_C1 {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {a b : ℝ} (hab : a < b) {F : H → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (uncurry F) (U ×ˢ Icc a b)) :
    ContDiffOn ℝ 1 (fun p ↦ intervalMean a b (F p)) U := by
  have H := interval_integral_taylor (S := univ) convex_univ hU
    (by simpa only [univ_inter] using hU.uniqueDiffOn) hab (F := F) (n := 1)
    (by simpa using hf)
  exact (contDiffOn_const (c := (b-a)⁻¹)).mul (by simpa using H.contDiffOn)

theorem intervalMean_fderiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} (hU : IsOpen U) {a b : ℝ} (hab : a < b) {F : H → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (uncurry F) (U ×ˢ Icc a b)) {p : H} (hp : p ∈ U) (v : H) :
    fderiv ℝ (fun q ↦ intervalMean a b (F q)) p v =
      intervalMean a b (fun t ↦ fderiv ℝ (F · t) p v) := by
  have hInt := interval_integral_iterated (S := univ) convex_univ hU
    (by simpa only [univ_inter] using hU.uniqueDiffOn) hab (F := F) (n := 1)
    (by simpa using hf) (x := p) (by simpa only [univ_inter] using hp)
  simp only [univ_inter] at hInt
  have hc : ContinuousOn (fun t ↦ iteratedFDerivWithin ℝ 1 (F · t) U p) (Icc a b) := by
    let B : ((H × ℝ) [×1]→L[ℝ] ℝ) →L[ℝ] (H [×1]→L[ℝ] ℝ) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ)
    have hC := (hf.continuousOn_iteratedFDerivWithin (by simp : (1:ℕ∞ω) ≤ 1)
      (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab))).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun t (ht : t ∈ Icc a b) ↦ ⟨hp,ht⟩)
    exact (B.continuous.comp_continuousOn hC).congr (fun t ht ↦
      affine_iterated (freezeRight (H := H) t) (hU.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)) hU.uniqueDiffOn
        (fun q hq ↦ ⟨hq,ht⟩) hp hf)
  let A : (H [×1]→L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ H) ℝ (fun _ ↦ v)
  have hEq := congrArg (fun u ↦ A u) hInt
  change iteratedFDerivWithin ℝ 1 (fun q ↦ ∫ t in a..b, F q t) U p (fun _ ↦ v) =
    A (∫ t in a..b, iteratedFDerivWithin ℝ 1 (F · t) U p) at hEq
  rw [← A.intervalIntegral_comp_comm (hc.intervalIntegrable_of_Icc hab.le),
    iteratedFDerivWithin_one_apply (hU.uniqueDiffOn p hp), fderivWithin_of_mem_nhds (hU.mem_nhds hp)] at hEq
  have hEq' : fderiv ℝ (fun q ↦ ∫ t in a..b, F q t) p v =
      ∫ t in a..b, fderiv ℝ (F · t) p v := by
    refine hEq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
    change iteratedFDerivWithin ℝ 1 (F · t) U p (fun _ ↦ v) = _
    rw [iteratedFDerivWithin_one_apply (hU.uniqueDiffOn p hp), fderivWithin_of_mem_nhds (hU.mem_nhds hp)]
  have hs : ContDiffOn ℝ 1 (fun q ↦ ∫ t in a..b, F q t) U := by
    have H := interval_integral_taylor (S := univ) convex_univ hU
      (by simpa only [univ_inter] using hU.uniqueDiffOn) hab (F := F) (n := 1)
      (by simpa using hf)
    simpa using H.contDiffOn
  have hd := ((hs.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.const_mul ((b-a)⁻¹)
  change fderiv ℝ (fun q ↦ (b-a)⁻¹ * ∫ t in a..b, F q t) p v = _
  rw [hd.fderiv]
  change (b-a)⁻¹ * fderiv ℝ (fun q ↦ ∫ t in a..b, F q t) p v = _
  rw [hEq']
  rfl

end GPFilament.Exterior
