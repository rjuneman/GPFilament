/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Flow
public import GPFilament.Basic.ProfileInfinity
import GLSolvability.Proof.Profile.Monotone
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The vortex-core constant

Node P6 of `BLUEPRINT.md`: the integrand of the core constant is integrable on `(0, ∞)`, and `coreConstant w R` converges to `coreLimit w`
with the rate `log R / R²`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The limit `𝔠₀ = ∫₀^∞ ((w')² r - 2 w w' log r) dr - 1/2` of the core constants. -/
def coreLimit (w : ℝ → ℝ) : ℝ := (∫ r in Ioi (0 : ℝ), coreIntegrand w r) - 1 / 2

variable {w : ℝ → ℝ}

/-- On `(0, ∞)` the profile is the restriction of a smooth function on the line. -/
private theorem exists_smooth_profile (hw : IsVortexProfile w) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn w g (Ioi 0) := by
  refine ⟨fun r ↦ (vortex w (r • EuclideanSpace.single 0 1)).re,
    Complex.reCLM.contDiff.comp (hw.contDiff_vortex.comp (contDiff_id.smul contDiff_const)), fun r hr ↦ ?_⟩
  have hr' : (0 : ℝ) < r := hr
  have h0 : r • (EuclideanSpace.single 0 1 : ℝ²) ≠ 0 := smul_ne_zero hr'.ne' (by simp)
  have hn : ‖r • (EuclideanSpace.single 0 1 : ℝ²)‖ = r := by simp [norm_smul, abs_of_pos hr']
  simp only [vortex, h0, ite_false, hn]
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have : (w r : ℂ) * (((r • (EuclideanSpace.single 0 1 : ℝ²)) 0 : ℝ) + ((r • (EuclideanSpace.single 0 1 : ℝ²)) 1 : ℝ) * Complex.I) / (r : ℂ) = w r := by
    simp [hc]
  rw [this, Complex.ofReal_re]

private theorem continuousOn_coreIntegrand (hw : IsVortexProfile w) : ContinuousOn (coreIntegrand w) (Ioi 0) := by
  have h1 : ContinuousOn (deriv w) (Ioi 0) := hw.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)
  have h2 : ContinuousOn w (Ioi 0) := hw.contDiffOn.continuousOn
  have h3 : ContinuousOn Real.log (Ioi 0) := Real.continuousOn_log.mono fun r hr ↦ ne_of_gt hr
  exact ((h1.pow 2).mul continuousOn_id).sub (((continuousOn_const.mul h2).mul h1).mul h3)

private theorem integrableOn_zero_one (hw : IsVortexProfile w) : IntegrableOn (coreIntegrand w) (Ioc 0 1) := by
  obtain ⟨g, hg, he⟩ := exists_smooth_profile hw
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) (hg.continuous_deriv (by simp)).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hlog : IntegrableOn (fun r ↦ |Real.log r|) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 intervalIntegral.intervalIntegrable_log').abs
  have hdom : IntegrableOn (fun r ↦ B ^ 2 + 2 * B * |Real.log r|) (Ioc 0 1) :=
    (integrableOn_const (by simp)).add (hlog.const_mul _)
  refine hdom.mono' (((continuousOn_coreIntegrand hw).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hd : |deriv w r| ≤ B := by
    have : deriv w r = deriv g r := (he.eventuallyEq_of_mem (Ioi_mem_nhds hr.1)).deriv_eq
    rw [this]; exact hB r ⟨hr.1.le, hr.2⟩
  have hw1 : |w r| ≤ 1 := by rw [abs_of_pos (hw.pos hr.1)]; exact (hw.lt_one hr.1).le
  rw [coreIntegrand, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_pow, abs_of_pos hr.1]
    exact (mul_le_of_le_one_right (by positivity) hr.2).trans (pow_le_pow_left₀ (abs_nonneg _) hd 2)
  · rw [abs_mul, abs_mul, abs_mul, abs_two]
    have : |w r| * |deriv w r| ≤ 1 * B := mul_le_mul hw1 hd (abs_nonneg _) zero_le_one
    nlinarith [abs_nonneg (Real.log r)]

/-- An antiderivative of `(1 + log r) / r³`. -/
private theorem hasDerivAt_tail {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r ↦ -((Real.log r / 2 + 3 / 4) / r ^ 2)) ((1 + Real.log r) / r ^ 3) r := by
  have h := ((((Real.hasDerivAt_log hr.ne').div_const 2).add_const (3 / 4)).div (hasDerivAt_pow 2 r) (by positivity)).neg
  convert h using 1
  field_simp
  ring

private theorem tendsto_tail : Tendsto (fun r : ℝ ↦ -((Real.log r / 2 + 3 / 4) / r ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ Real.log r / r ^ 2) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_atTop (r := 2) (by norm_num)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun r : ℝ ↦ 1 / r ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_pow_neg_atTop (𝕜 := ℝ) (n := 2) (by norm_num)
  have := ((h1.const_mul (1 / 2)).add (h2.const_mul (3 / 4))).neg
  simp only [mul_zero, add_zero, neg_zero] at this
  exact this.congr fun r ↦ by ring

private theorem exists_majorant (hw : IsVortexProfile w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r, 1 ≤ r → |coreIntegrand w r| ≤ K * ((1 + Real.log r) / r ^ 3) := by
  obtain ⟨C, hC⟩ := hw.exists_iteratedDeriv_bound (n := 1) le_rfl
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 1 le_rfl)
  refine ⟨C ^ 2 + 2 * C, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hd : |deriv w r| ≤ C / r ^ 3 := by simpa [iteratedDeriv_one] using hC r hr
  have hw1 : |w r| ≤ 1 := by rw [abs_of_pos (hw.pos hr0)]; exact (hw.lt_one hr0).le
  have hl : 0 ≤ Real.log r := Real.log_nonneg hr
  have h1 : |deriv w r| ^ 2 * r ≤ C ^ 2 / r ^ 3 := by
    calc _ ≤ (C / r ^ 3) ^ 2 * r := by gcongr
      _ = C ^ 2 / r ^ 5 := by field_simp
      _ ≤ _ := by gcongr; norm_num
  have h2 : |w r| * |deriv w r| ≤ C / r ^ 3 := by simpa using mul_le_mul hw1 hd (abs_nonneg _) zero_le_one
  rw [coreIntegrand]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_pow, abs_of_pos hr0, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hl]
  calc _ ≤ C ^ 2 / r ^ 3 + 2 * (C / r ^ 3) * Real.log r := by nlinarith
    _ ≤ C ^ 2 / r ^ 3 + 2 * (C / r ^ 3) * Real.log r + (C ^ 2 / r ^ 3 * Real.log r + 2 * (C / r ^ 3)) := by
      have : 0 ≤ C ^ 2 / r ^ 3 * Real.log r + 2 * (C / r ^ 3) := by positivity
      linarith
    _ = _ := by ring

private theorem integrableOn_tail {R : ℝ} (hR : 1 ≤ R) : IntegrableOn (fun r ↦ (1 + Real.log r) / r ^ 3) (Ioi R) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun r hr ↦ hasDerivAt_tail (by linarith [mem_Ici.1 hr]))
    (fun r hr ↦ by
      have h1 : 1 < r := hR.trans_lt hr
      have := Real.log_nonneg h1.le
      positivity) tendsto_tail

private theorem integrableOn_coreIntegrand_Ioi (hw : IsVortexProfile w) {R : ℝ} (hR : 1 ≤ R) :
    IntegrableOn (coreIntegrand w) (Ioi R) := by
  obtain ⟨K, -, hK⟩ := exists_majorant hw
  refine ((integrableOn_tail hR).const_mul K).mono'
    (((continuousOn_coreIntegrand hw).mono (Ioi_subset_Ioi (by linarith))).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact hK r (hR.trans (le_of_lt hr))

/-- The integrand of the core constant is integrable on `(0, ∞)`. -/
theorem integrableOn_coreIntegrand (hw : IsVortexProfile w) : IntegrableOn (coreIntegrand w) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  exact (integrableOn_zero_one hw).union (integrableOn_coreIntegrand_Ioi hw le_rfl)

theorem intervalIntegrable_coreIntegrand (hw : IsVortexProfile w) {R : ℝ} (hR : 0 ≤ R) :
    IntervalIntegrable (coreIntegrand w) volume 0 R :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).2 ((integrableOn_coreIntegrand hw).mono_set Ioc_subset_Ioi_self)

/-- P6: the core constant converges with the rate `log R / R²`. -/
theorem coreConstant_limit (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |coreConstant w R - coreLimit w| ≤ C * (Real.log R / R ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_majorant hw
  obtain ⟨D, hD⟩ := hw.exists_iteratedDeriv_one_sub_bound 0
  have hint := integrableOn_coreIntegrand hw
  set A := ∫ r in Ioi (0 : ℝ), |coreIntegrand w r| with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ abs_nonneg _
  -- the profile has a positive lower bound on `[2, ∞)`
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ r, 2 ≤ r → m ≤ w r :=
    ⟨w 2, hw.pos (by norm_num), fun r hr ↦ (GLSolvability.IsVortexProfile.strictMonoOn hw.toGL).monotoneOn (show (0 : ℝ) ≤ 2 by norm_num)
      (show (0 : ℝ) ≤ r by linarith) hr⟩
  have hl2 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨A * (2 * |D| / m ^ 2 * 2) + K * 2, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have hlR : 1 / 2 ≤ Real.log R := hl2.trans (Real.log_le_log (by norm_num) hR)
  have hone : 1 / R ^ 2 ≤ 2 * (Real.log R / R ^ 2) := by
    rw [← mul_div_assoc]; gcongr; linarith
  have hsplit : (∫ r in (0 : ℝ)..R, coreIntegrand w r) = (∫ r in Ioi (0 : ℝ), coreIntegrand w r) - ∫ r in Ioi R, coreIntegrand w r := by
    rw [intervalIntegral.integral_of_le hR0.le, ← Ioc_union_Ioi_eq_Ioi hR0.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
        (integrableOn_coreIntegrand_Ioi hw (by linarith)), add_sub_cancel_right]
  have hhead : |∫ r in (0 : ℝ)..R, coreIntegrand w r| ≤ A := by
    rw [intervalIntegral.integral_of_le hR0.le]
    exact (abs_integral_le_integral_abs).trans
      (setIntegral_mono_set hint.abs (.of_forall fun _ ↦ abs_nonneg _) (.of_forall fun _ hr ↦ hr.1))
  have htail : |∫ r in Ioi R, coreIntegrand w r| ≤ K * (2 * (Real.log R / R ^ 2)) := by
    calc _ ≤ ∫ r in Ioi R, K * ((1 + Real.log r) / r ^ 3) :=
          norm_integral_le_of_norm_le ((integrableOn_tail (by linarith)).const_mul K)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
                rw [Real.norm_eq_abs]
                exact hK r (by linarith [mem_Ioi.1 hr]))
      _ = K * ((Real.log R / 2 + 3 / 4) / R ^ 2) := by
          rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg'
            (fun r hr ↦ hasDerivAt_tail (by linarith [mem_Ici.1 hr]))
            (fun r hr ↦ by
              have h1 : 1 < r := by linarith [mem_Ioi.1 hr]
              have := Real.log_nonneg h1.le
              positivity) tendsto_tail, zero_sub, neg_neg]
      _ ≤ K * (2 * (Real.log R / R ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hK0
          rw [← mul_div_assoc]
          gcongr
          linarith
  have hwR := hw.pos hR0
  have hinv : |1 / w R ^ 2 - 1| ≤ 2 * |D| / m ^ 2 * (2 * (Real.log R / R ^ 2)) := by
    have h1 : 0 < 1 - w R := sub_pos.2 (hw.lt_one hR0)
    have h2 : 1 - w R ≤ |D| * (1 / R ^ 2) := by
      have := hD R (by linarith)
      simp only [iteratedDeriv_zero, zero_add, abs_of_pos h1] at this
      exact this.trans (by rw [mul_one_div]; gcongr; exact le_abs_self D)
    have h3 : 1 / w R ^ 2 - 1 = (1 - w R) * (1 + w R) / w R ^ 2 := by field_simp; ring
    rw [h3, abs_of_nonneg (by positivity)]
    calc _ ≤ (|D| * (1 / R ^ 2)) * 2 / m ^ 2 := by
          have := hm R hR
          have := (hw.lt_one hR0).le
          gcongr
          linarith
      _ = 2 * |D| / m ^ 2 * (1 / R ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hid : coreConstant w R - coreLimit w =
      (∫ r in (0 : ℝ)..R, coreIntegrand w r) * (1 / w R ^ 2 - 1) - ∫ r in Ioi R, coreIntegrand w r := by
    rw [coreConstant, coreLimit]
    linear_combination hsplit
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  calc _ ≤ A * (2 * |D| / m ^ 2 * (2 * (Real.log R / R ^ 2))) + K * (2 * (Real.log R / R ^ 2)) :=
        add_le_add (mul_le_mul hhead hinv (abs_nonneg _) hA0) htail
    _ = _ := by ring

/-- The core constants are bounded. -/
theorem coreConstant_bounded (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |coreConstant w R| ≤ C := by
  obtain ⟨C, hC⟩ := coreConstant_limit hw
  refine ⟨|C| + |coreLimit w|, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 : Real.log R / R ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.log_le_sub_one_of_pos hR0]
  have h2 : 0 ≤ Real.log R / R ^ 2 := div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have h3 : C * (Real.log R / R ^ 2) ≤ |C| := by
    calc _ ≤ |C| * (Real.log R / R ^ 2) := by gcongr; exact le_abs_self C
      _ ≤ |C| * 1 := by gcongr
      _ = _ := mul_one _
  calc |coreConstant w R| = |(coreConstant w R - coreLimit w) + coreLimit w| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by linarith [hC R hR])

end GPFilament

end
