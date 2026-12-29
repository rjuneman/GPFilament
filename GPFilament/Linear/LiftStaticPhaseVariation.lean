/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! # Radial transport of the axial phase bounds -/

@[expose] public noncomputable section

open Set Real MeasureTheory
open scoped ContDiff

namespace GPFilament.LiftStatic

theorem physical_log_integral_le {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a) (hab : a ≤ b)
    (hb : ε * b ≤ 1) :
    (∫ r in a..b, ε * (1 + |Real.log (ε * r)|)) ≤ 3 := by
  let F (r : ℝ) := 2 * (ε * r) - (ε * r) * Real.log (ε * r)
  have he (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivAt F (ε * (1 + |Real.log (ε * r)|)) r := by
    have hr₀ := ha.trans_le hr.1
    have hεr := mul_pos hε hr₀
    have hεr' := (mul_le_mul_of_nonneg_left hr.2 hε.le).trans hb
    have hd : HasDerivAt (fun r : ℝ ↦ ε * r) ε r := by
      simpa only [mul_one,id_eq] using (hasDerivAt_id r).const_mul ε
    have hl := (Real.hasDerivAt_log hεr.ne').comp r hd
    have hF := (hd.const_mul 2).sub (hd.mul hl)
    have h : 2 * ε - (ε * Real.log (ε * r) + (ε * r) * ((ε * r)⁻¹ * ε)) =
        ε * (1 + |Real.log (ε * r)|) := by
      rw [abs_of_nonpos (Real.log_nonpos hεr.le hεr')]
      field_simp [hεr.ne']; ring
    exact h ▸ hF
  have hc : ContinuousOn (fun r : ℝ ↦ ε * (1 + |Real.log (ε * r)|)) (Icc a b) :=
    ((Real.continuousOn_log.comp (continuous_const.mul continuous_id).continuousOn
      (show MapsTo (fun r : ℝ ↦ ε * r) (Icc a b) {0}ᶜ from
        fun r hr ↦ (mul_pos hε (ha.trans_le hr.1)).ne')).abs.const_add 1).const_mul ε
  have hh : (∫ r in a..b, ε * (1 + |Real.log (ε * r)|)) = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (fun r hr ↦ (he r hr).continuousAt.continuousWithinAt)
      (fun r hr ↦ he r (Ioo_subset_Icc_self hr)) (hc.intervalIntegrable_of_Icc hab)
  rw [hh]
  have hFa : 0 ≤ F a := by
    unfold F
    exact sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hε.le ha.le)
        (Real.log_nonpos (mul_nonneg hε.le ha.le) ((mul_le_mul_of_nonneg_left hab hε.le).trans hb)))
      (by positivity))
  have hFb : F b ≤ 3 := by
    let x := ε * b
    have hx : 0 < x := mul_pos hε (ha.trans_le hab)
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at hlog
    have hh := mul_le_mul_of_nonneg_left hlog hx.le
    rw [mul_sub,mul_inv_cancel₀ hx.ne',mul_one] at hh
    change x ≤ 1 at hb
    change 2 * x - x * Real.log x ≤ 3
    nlinarith only [hh,hb]
  linarith only [hFa,hFb]

theorem radial_variation {ε a b M : ℝ} (hε : 0 < ε) (ha : 0 < a) (hab : a ≤ b)
    (hb : ε * b ≤ 1) (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hd : ∀ r ∈ Ioo a b,
      |deriv f r| ≤ M * (ε * (1 + |Real.log (ε * r)|))) :
    |f b - f a| ≤ 3 * M := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [sub_self,abs_zero]; positivity
  have hc : ContinuousOn (deriv f) (Ioo a b) :=
    (hf.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hderiv (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt f (deriv f r) r :=
    (((hf.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
      (by norm_num)).hasDerivAt
  have hmajor : ContinuousOn (fun r : ℝ ↦ M * (ε * (1 + |Real.log (ε * r)|))) (Icc a b) :=
    (((Real.continuousOn_log.comp (continuous_const.mul continuous_id).continuousOn
      (show MapsTo (fun r : ℝ ↦ ε * r) (Icc a b) {0}ᶜ from
        fun r hr ↦ (mul_pos hε (ha.trans_le hr.1)).ne')).abs.const_add 1).const_mul ε).const_mul M
  have hI : IntervalIntegrable (deriv f) volume a b := by
    have hii := (hmajor.intervalIntegrable_of_Icc (μ := volume) hab).def'
    rw [uIoc_of_le hab] at hii
    have hI' := hii.mono_set Ioo_subset_Ioc_self
    have hi : IntegrableOn (deriv f) (Ioo a b) :=
      hI'.mono' (hc.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ by
          rw [Real.norm_eq_abs]
          exact hd r hr)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hi
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf.continuousOn hderiv hI]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hab hI.abs
    (hmajor.intervalIntegrable_of_Icc hab) hd
  refine hi.trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (physical_log_integral_le hε ha hab hb) hM).trans_eq (mul_comm _ _)

theorem phase_variation_along_ray {ε a b M : ℝ} (hε : 0 < ε) (ha : 0 < a) (hab : a ≤ b)
    (hb : ε * b ≤ 1) (hM : 0 ≤ M) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs : ∀ r ∈ Icc a b, ContDiffAt ℝ 1 ψ (r • v))
    (hd : ∀ r ∈ Ioo a b, ‖fderiv ℝ ψ (r • v)‖ ≤ M * (ε * (1 + |Real.log (ε * r)|))) :
    |ψ (b • v) - ψ (a • v)| ≤ 3 * M := by
  let f (r : ℝ) := ψ (r • v)
  have hc : ContDiff ℝ 1 (fun r : ℝ ↦ r • v) := contDiff_id.smul contDiff_const
  have hf : ContDiffOn ℝ 1 f (Icc a b) :=
    fun r hr ↦ ((hs r hr).comp r hc.contDiffAt).contDiffWithinAt
  refine radial_variation hε ha hab hb hM hf ?_
  intro r hr
  have hline : HasDerivAt (fun r : ℝ ↦ r • v) v r := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id r).smul_const v
  have hF : deriv f r = fderiv ℝ ψ (r • v) v :=
    (((hs r (Ioo_subset_Icc_self hr)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hline).deriv
  rw [hF,← Real.norm_eq_abs]
  exact ((fderiv ℝ ψ (r • v)).le_opNorm v).trans (by rw [hv,mul_one]; exact hd r hr)

end GPFilament.LiftStatic

end
