/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FlatSymbol
public import GPFilament.Curve.Sequences
import GPFilament.Curve.ChartPrimitive
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.ProjIcc

/-! # The bounded part of the logarithmic symbol -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff Interval ENNReal

set_option autoImplicit false

noncomputable section

namespace GPFilament

private theorem continuous_cosIntegrand : Continuous (fun t : ℝ => (1 - Real.cos t) / t) := by
  have he (t : ℝ) : (1 - Real.cos t) / t = Real.sin (t / 2) * Real.sinc (t / 2) := by
    by_cases h : t = 0
    · simp [h]
    have hc : Real.cos t = 1 - 2 * Real.sin (t / 2)^2 := by
      have he := Real.cos_two_mul' (t / 2)
      rw [two_mul, add_halves] at he
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    rw [Real.sinc_of_ne_zero (div_ne_zero h (by norm_num)), hc]
    field_simp
    ring
  simp_rw [he]
  fun_prop

private theorem abs_cosTail_le {x : ℝ} (hx : 1 ≤ x) :
    |∫ t in (1 : ℝ)..x, Real.cos t / t| ≤ 3 := by
  have ht (t : ℝ) (hm : t ∈ Icc (1 : ℝ) x) : 0 < t := zero_lt_one.trans_le hm.1
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc 1 x) := continuousOn_id.inv₀ (fun t hm => (ht t hm).ne')
  have hci : ContinuousOn (fun t : ℝ => -1 / t^2) (Icc 1 x) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t hm => pow_ne_zero _ (ht t hm).ne')
  have hd (t : ℝ) (hm : t ∈ Icc (1 : ℝ) x) : HasDerivAt (fun r : ℝ => r⁻¹) (-1 / t^2) t := by
    change HasDerivAt (id : ℝ → ℝ)⁻¹ _ _
    simpa only [id_eq] using (hasDerivAt_id t).inv (ht t hm).ne'
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by simpa only [uIcc_of_le hx] using hc) Real.continuous_sin.continuousOn
    (fun t hm => hd t ⟨(by simpa only [min_eq_left hx] using hm.1.le), (by simpa only [max_eq_right hx] using hm.2.le)⟩)
    (fun t _ => Real.hasDerivAt_sin t) (hci.intervalIntegrable_of_Icc hx)
    (Real.continuous_cos.intervalIntegrable _ _)
  have he : (∫ t in (1 : ℝ)..x, (t^2)⁻¹) = 1 - x⁻¹ := by
    have hd' (t : ℝ) (hm : t ∈ uIcc (1 : ℝ) x) : HasDerivAt (fun r : ℝ => -r⁻¹) ((t^2)⁻¹) t := by
      rw [uIcc_of_le hx] at hm
      change HasDerivAt (-(fun r : ℝ => r⁻¹)) _ _
      simpa only [neg_div, neg_neg, one_div] using (hd t hm).neg
    have hi : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (Icc 1 x) := (continuousOn_id.pow 2).inv₀
      (fun t hm => pow_ne_zero _ (ht t hm).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd' (hi.intervalIntegrable_of_Icc hx)]
    simp [sub_eq_add_neg, add_comm]
  have hbnd : |∫ t in (1 : ℝ)..x, (-1 / t^2) * Real.sin t| ≤ 1 - x⁻¹ := by
    rw [← Real.norm_eq_abs, ← he]
    refine (intervalIntegral.norm_integral_le_integral_norm hx).trans ?_
    apply intervalIntegral.integral_mono_on hx
      ((hci.mul Real.continuous_sin.continuousOn).intervalIntegrable_of_Icc hx).norm
      (((continuousOn_id.pow 2).inv₀ (fun t hm => pow_ne_zero _ (ht t hm).ne')).intervalIntegrable_of_Icc hx)
    intro t ht'
    change ‖(-1 / t ^ 2) * Real.sin t‖ ≤ (t^2)⁻¹
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_pow,
      abs_of_pos (ht t ht'), one_div]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hxinv : 0 ≤ x⁻¹ := inv_nonneg.mpr (zero_le_one.trans hx)
  rw [show (fun t : ℝ => Real.cos t / t) = fun t => t⁻¹ * Real.cos t by funext t; ring, hb]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) hbnd).trans ?_)
  rw [abs_mul, abs_of_nonneg hxinv, inv_one, one_mul]
  have hm := mul_le_of_le_one_right hxinv (Real.abs_sin_le_one x)
  linarith [Real.abs_sin_le_one 1]

private theorem cosIntegral_sub_log {x : ℝ} (hx : 1 ≤ x) :
    cosIntegral x - Real.log x = cosIntegral 1 - ∫ t in (1 : ℝ)..x, Real.cos t / t := by
  have hi := continuous_cosIntegrand.intervalIntegrable (μ := volume)
  have ha : ContinuousOn (fun t : ℝ => 1 / t) (Icc 1 x) :=
    continuousOn_const.div continuousOn_id (fun t ht => (zero_lt_one.trans_le ht.1).ne')
  have hb : ContinuousOn (fun t : ℝ => Real.cos t / t) (Icc 1 x) :=
    Real.continuous_cos.continuousOn.div continuousOn_id (fun t ht => (zero_lt_one.trans_le ht.1).ne')
  have he : cosIntegral x = cosIntegral 1 + ∫ t in (1 : ℝ)..x, (1 / t - Real.cos t / t) := by
    unfold cosIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 x)]
    simp only [sub_div]
  rw [he, intervalIntegral.integral_sub (ha.intervalIntegrable_of_Icc hx) (hb.intervalIntegrable_of_Icc hx)]
  simp_rw [one_div]
  rw [integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx), div_one]
  ring

/-- Subtracting the Sobolev logarithm from the unshifted logarithmic multiplier leaves
a uniformly bounded sequence. -/
theorem cosIntegral_freqWeight_bounded : ∃ C : ℝ, ∀ n : ℤ,
    |cosIntegral (|2 * Real.pi * n| / 2) - Real.log (freqWeight n)| ≤ C := by
  refine ⟨|cosIntegral 1| + 3 + Real.log 3, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    have hc : 0 ≤ |cosIntegral 1| + 3 + Real.log 3 := by
      linarith [abs_nonneg (cosIntegral 1), Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    simpa [freqWeight, cosIntegral] using hc
  let x := |2 * Real.pi * n| / 2
  change |cosIntegral x - Real.log (freqWeight n)| ≤ _
  have hx : 1 ≤ x := by
    have hn' : 1 ≤ |(n : ℝ)| := by
      have hz : (1 : ℤ) ≤ |n| := Int.add_one_le_iff.mpr (abs_pos.mpr hn)
      exact_mod_cast hz
    have hx' : x = Real.pi * |(n : ℝ)| := by dsimp [x]; rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]; ring
    rw [hx']
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hn') (Real.pi_pos.le)]
  have hsq : freqWeight n ^ 2 = 1 + 4 * x^2 := by
    rw [freqWeight_sq]
    dsimp [x]
    rw [div_pow, sq_abs]
    ring
  have h₁ : x ≤ freqWeight n := (sq_le_sq₀ (zero_le_one.trans hx) (freqWeight_pos n).le).mp (by rw [hsq]; nlinarith)
  have h₂ : freqWeight n ≤ 3 * x := (sq_le_sq₀ (freqWeight_pos n).le (by positivity)).mp (by rw [hsq]; nlinarith)
  have hz : |Real.log (freqWeight n) - Real.log x| ≤ Real.log 3 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (zero_lt_one.trans_le hx) h₁)),
      ← Real.log_div (freqWeight_pos n).ne' (zero_lt_one.trans_le hx).ne']
    exact Real.log_le_log (div_pos (freqWeight_pos n) (zero_lt_one.trans_le hx))
      ((div_le_iff₀ (zero_lt_one.trans_le hx)).mpr h₂)
  rw [show cosIntegral x - Real.log (freqWeight n) =
      (cosIntegral x - Real.log x) - (Real.log (freqWeight n) - Real.log x) by ring]
  refine (abs_sub _ _).trans (add_le_add ?_ hz)
  rw [cosIntegral_sub_log hx]
  exact (abs_sub _ _).trans (add_le_add_right (abs_cosTail_le hx) _)

private theorem sinc_eq_cosAverage (x : ℝ) : Real.sinc x = ∫ t : ℝ in 0..1, Real.cos (x * t) := by
  by_cases hx : x = 0
  · simp [hx]
  have hd (t : ℝ) : HasDerivAt (fun r => Real.sin (x * r) / x) (Real.cos (x * t)) t := by
    have hh := (((Real.hasDerivAt_sin (x * t)).comp t ((hasDerivAt_id t).const_mul x)).div_const x)
    convert hh using 1
    · rfl
    · field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous (fun t => Real.cos (x * t))).intervalIntegrable _ _)]
  simp [Real.sinc_of_ne_zero hx]

private theorem smooth_sinc : ContDiff ℝ ∞ Real.sinc := by
  rw [show Real.sinc = _ from funext sinc_eq_cosAverage]
  exact ContDiff.parametric_intervalIntegral
    (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos (p.1 * p.2)))

private def logWindow (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * (Real.sin (p.1 * p.2 / 2) * Real.sinc (p.1 * p.2 / 2)), p.1 * Real.sinc (p.1 * p.2))

private theorem logWindow_apply (θ t : ℝ) (ht : t ≠ 0) :
    logWindow (θ, t) = ((1 - Real.cos (θ * t)) / t, Real.sin (θ * t) / t) := by
  by_cases hθ : θ = 0
  · simp [hθ, logWindow]
  have h := mul_ne_zero hθ ht
  have hc : Real.cos (θ * t) = 1 - 2 * Real.sin (θ * t / 2)^2 := by
    have he := Real.cos_two_mul' (θ * t / 2)
    rw [two_mul, add_halves] at he
    linarith [Real.sin_sq_add_cos_sq (θ * t / 2)]
  have hhalf : θ * t / 2 ≠ 0 := div_ne_zero h (by norm_num)
  refine Prod.ext ?_ ?_
  · change θ * (Real.sin (θ * t / 2) * Real.sinc (θ * t / 2)) = (1 - Real.cos (θ * t)) / t
    rw [hc, Real.sinc_of_ne_zero hhalf]
    field_simp [hθ, ht]
    ring
  · change θ * Real.sinc (θ * t) = Real.sin (θ * t) / t
    rw [Real.sinc_of_ne_zero h]
    field_simp [hθ, ht]

private abbrev HalfInterval := Icc (0 : ℝ) (1 / 2)

private def windowFunction (θ : ℝ) : C(HalfInterval, ℝ × ℝ) :=
  ⟨fun t => logWindow (θ, t), by
    have hs := smooth_sinc.continuous
    unfold logWindow
    fun_prop⟩

private theorem windowFunction_smooth : ContDiff ℝ ∞ windowFunction := by
  have hg : ContDiff ℝ ∞ logWindow := by
    have hs := smooth_sinc
    unfold logWindow
    fun_prop
  let r : C(HalfInterval, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  let w (θ : ℝ) : C(HalfInterval, ℝ × ℝ) := ChartPrimitive.pair (ContinuousLinearMap.const ℝ HalfInterval θ, r)
  have hw : ContDiff ℝ ∞ w := by
    let P : C(HalfInterval, ℝ) × C(HalfInterval, ℝ) →L[ℝ] C(HalfInterval, ℝ × ℝ) := ChartPrimitive.pair
    exact P.contDiff.comp ((ContinuousLinearMap.const ℝ HalfInterval : ℝ →L[ℝ] C(HalfInterval, ℝ)).contDiff.prodMk
      (contDiff_const (c := r)))
  have hsuper : ContDiff ℝ ∞ (superposition (K := HalfInterval) univ logWindow) := by
    rw [← contDiffOn_univ]
    have hh := contDiffOn_superposition (K := HalfInterval) isOpen_univ hg.contDiffOn
      (fun u hu t => superposition_apply hg.continuous.continuousOn hu t)
    simpa only [mem_univ, implies_true, Set.ofPred_true] using hh
  have he : windowFunction = superposition univ logWindow ∘ w := by
    funext θ
    apply ContinuousMap.ext
    intro t
    exact (superposition_apply hg.continuous.continuousOn (u := w θ) (fun _ => mem_univ _) t).symm
  rw [he]
  exact hsuper.comp hw

private def extendWindow (u : C(HalfInterval, ℝ × ℝ)) (t : ℝ) : ℝ × ℝ :=
  u (projIcc 0 (1 / 2) (by norm_num) t)

private def windowIntegrand (n : ℤ) (u : C(HalfInterval, ℝ × ℝ)) (t : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * n * t) * (extendWindow u t).1 + Real.sin (2 * Real.pi * n * t) * (extendWindow u t).2

private theorem windowIntegrand_continuous (n : ℤ) (u : C(HalfInterval, ℝ × ℝ)) :
    Continuous (windowIntegrand n u) := by
  have h : Continuous (extendWindow u) := u.continuous.comp continuous_projIcc
  unfold windowIntegrand extendWindow
  unfold extendWindow at h
  fun_prop

private def windowIntegral (u : C(HalfInterval, ℝ × ℝ)) (n : ℤ) : ℝ :=
  ∫ t : ℝ in 0..(1 / 2), windowIntegrand n u t

private theorem norm_windowIntegral_le (u : C(HalfInterval, ℝ × ℝ)) (n : ℤ) :
    ‖windowIntegral u n‖ ≤ ‖u‖ := by
  have hN (t : ℝ) : ‖windowIntegrand n u t‖ ≤ 2 * ‖u‖ := by
    have hu := u.norm_coe_le_norm (projIcc 0 (1 / 2) (by norm_num) t)
    have h₁ : ‖(extendWindow u t).1‖ ≤ ‖u‖ := (le_max_left _ _).trans hu
    have h₂ : ‖(extendWindow u t).2‖ ≤ ‖u‖ := (le_max_right _ _).trans hu
    unfold windowIntegrand
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Real.norm_eq_abs]
    conv_rhs => rw [two_mul]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans h₁
    · exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans h₂
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1 / 2) (fun t _ => hN t)
  rw [sub_zero, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), show 2 * ‖u‖ * (1 / 2) = ‖u‖ by ring] at he
  exact he

private def windowMultiplier : C(HalfInterval, ℝ × ℝ) →L[ℝ] lp (fun _ : ℤ => ℝ) (⊤ : ℝ≥0∞) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨windowIntegral u, memℓp_infty ⟨‖u‖, fun _ ⟨n, hn⟩ => hn ▸ norm_windowIntegral_le u n⟩⟩
      map_add' := fun u v => by
        ext n
        change windowIntegral (u + v) n = windowIntegral u n + windowIntegral v n
        unfold windowIntegral
        rw [← intervalIntegral.integral_add ((windowIntegrand_continuous n u).intervalIntegrable _ _)
          ((windowIntegrand_continuous n v).intervalIntegrable _ _)]
        apply intervalIntegral.integral_congr
        intro t _
        simp only [windowIntegrand, extendWindow, add_apply, Prod.fst_add, Prod.snd_add]
        ring
      map_smul' := fun r u => by
        ext n
        change windowIntegral (r • u) n = r * windowIntegral u n
        unfold windowIntegral
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        simp only [windowIntegrand, extendWindow, smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring }
    1 fun u => by
      rw [one_mul]
      exact lp.norm_le_of_forall_le' ‖u‖ (norm_windowIntegral_le u)

private theorem cosIntegral_eq_scale (z : ℝ) :
    cosIntegral (|z| / 2) = ∫ t : ℝ in 0..(1 / 2), (1 - Real.cos (z * t)) / t := by
  have hc (t : ℝ) : Real.cos (z * t) = Real.cos (|z| * t) := by
    rcases le_total z 0 with hz | hz
    · rw [abs_of_nonpos hz, neg_mul, Real.cos_neg]
    · rw [abs_of_nonneg hz]
  simp_rw [hc]
  unfold cosIntegral
  have he := intervalIntegral.smul_integral_comp_mul_left
    (f := fun t => (1 - Real.cos t) / t) (a := 0) (b := 1 / 2) |z|
  rw [smul_eq_mul, mul_zero, mul_one_div] at he
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases hz : z = 0
  · simp [hz]
  by_cases ht : t = 0
  · simp [ht]
  field_simp [abs_ne_zero.mpr hz, ht]

private theorem windowMultiplier_eval (θ : ℝ) (n : ℤ) :
    windowMultiplier (windowFunction θ) n =
      cosIntegral (|2 * Real.pi * n + θ| / 2) - cosIntegral (|2 * Real.pi * n| / 2) := by
  have hi (z : ℝ) : IntervalIntegrable (fun t : ℝ => (1 - Real.cos (z * t)) / t) volume 0 (1 / 2) := by
    have hf : Continuous (fun t => (logWindow (z, t)).1) := by
      have hs := smooth_sinc.continuous
      unfold logWindow
      fun_prop
    refine (hf.intervalIntegrable (μ := volume) 0 (1 / 2)).congr_ae ?_
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht
    rw [logWindow_apply z t ht]
  change windowIntegral (windowFunction θ) n = _
  rw [cosIntegral_eq_scale, cosIntegral_eq_scale, ← intervalIntegral.integral_sub (hi _) (hi _)]
  apply intervalIntegral.integral_congr_ae
  refine .of_forall fun t ht => ?_
  rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
  simp only [windowIntegrand, extendWindow, projIcc_of_mem _ ⟨ht.1.le, ht.2⟩, windowFunction,
    ContinuousMap.coe_mk, logWindow_apply θ t ht.1.ne',
    add_mul, Real.cos_add]
  ring

/-- The two connection shifts differ from the unshifted symbol by a smooth curve of
bounded multipliers. -/
theorem cosIntegral_log_smooth : ∃ m : ℝ → lp (fun _ : ℤ => ℝ) (⊤ : ℝ≥0∞),
    ContDiff ℝ ∞ m ∧ ∀ θ n, m θ n = cosIntegral (|2 * Real.pi * n + θ| / 2) - Real.log (freqWeight n) := by
  obtain ⟨C, hC⟩ := cosIntegral_freqWeight_bounded
  let b : lp (fun _ : ℤ => ℝ) (⊤ : ℝ≥0∞) :=
    ⟨fun n => cosIntegral (|2 * Real.pi * n| / 2) - Real.log (freqWeight n),
      memℓp_infty ⟨C, fun _ ⟨n, hn⟩ => hn ▸ hC n⟩⟩
  refine ⟨fun θ => windowMultiplier (windowFunction θ) + b,
    (windowMultiplier.contDiff.comp windowFunction_smooth).add contDiff_const, fun θ n => ?_⟩
  change windowMultiplier (windowFunction θ) n +
    (cosIntegral (|2 * Real.pi * n| / 2) - Real.log (freqWeight n)) = _
  rw [windowMultiplier_eval]
  ring

end GPFilament
