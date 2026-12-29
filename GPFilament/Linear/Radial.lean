/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Profile
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import GLSolvability.Proof.Profile.Estimates
import GLSolvability.Proof.Profile.Monotone

/-!
# The radial form bound L3 (Lemma 8.3)

Node L3 of `BLUEPRINT.md`. The constant is `C_η = 1 / η`, and the bound holds for every radius `R > 0`.
-/

@[expose] public section

open MeasureTheory Set

set_option autoImplicit false

noncomputable section

namespace GPFilament

/-- L3: Lemma 8.3. Here `f'` is the derivative of `f` inside the interval; it only has to have finite weighted energy. -/
theorem radial_trace {w : ℝ → ℝ} (hw : IsVortexProfile w) {R c η : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hη : 0 < η) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hd : ∀ r ∈ Ioo 0 R, HasDerivAt f (f' r) r)
    (hi : IntervalIntegrable (fun r ↦ w r ^ 2 * f' r ^ 2 * r) volume 0 R) :
    c * ∫ r in (0 : ℝ)..R, w r ^ 2 / √(1 + r ^ 2) * f r ^ 2 * r ≤
      η * (∫ r in (0 : ℝ)..R, w r ^ 2 * f' r ^ 2 * r) + c ^ 2 / η * (∫ r in (0 : ℝ)..R, w r ^ 2 * f r ^ 2 * r)
        + c * (R * w R ^ 2 * f R ^ 2) := by
  have hwc : ContinuousOn w (Icc 0 R) := hw.continuousOn.mono Icc_subset_Ici_self
  have hu : uIcc 0 R = Icc 0 R := uIcc_of_le hR.le
  have hI {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) : IntervalIntegrable g volume 0 R := (hu ▸ hg).intervalIntegrable
  have hsq : ∀ r : ℝ, √(1 + r ^ 2) ≠ 0 := fun r ↦ by positivity
  have h1 : IntervalIntegrable (fun r ↦ w r ^ 2 * f r ^ 2 * r) volume 0 R := hI (by fun_prop)
  have h2 : IntervalIntegrable (fun r ↦ w r ^ 2 / √(1 + r ^ 2) * f r ^ 2 * r) volume 0 R :=
    hI ((((hwc.pow 2).div (by fun_prop) fun r _ ↦ hsq r).mul (hf.pow 2)).mul continuousOn_id)
  have h3 : IntervalIntegrable (fun r ↦ w r ^ 2 * f r ^ 2) volume 0 R := hI (by fun_prop)
  -- the mixed term is integrable, by the inequality between the two means
  have h4 : IntervalIntegrable (fun r ↦ 2 * (r * w r ^ 2 * (f r * f' r))) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le] at h1 hi ⊢
    refine (h1.add hi).mono' ?_ ?_
    · have hf' : AEStronglyMeasurable f' (volume.restrict (Ioo 0 R)) :=
        (measurable_deriv f).aestronglyMeasurable.congr
          ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun r hr ↦ (hd r hr).deriv))
      have hm : AEStronglyMeasurable (fun r ↦ r * w r ^ 2) (volume.restrict (Ioo 0 R)) :=
        ((continuousOn_id.mul (hwc.pow 2)).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
      exact ((hm.mul (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul hf')).const_mul 2)
    · refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun r hr ↦ ?_)
      have hp : 0 ≤ r * w r ^ 2 := mul_nonneg hr.1.le (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_le, Pi.add_apply]
      constructor <;> nlinarith [mul_nonneg hp (sq_nonneg (f r + f' r)), mul_nonneg hp (sq_nonneg (f r - f' r))]
  -- `(r w²)' ≥ w²`
  have key : ∫ r in (0 : ℝ)..R, (w r ^ 2 * f r ^ 2 + 2 * (r * w r ^ 2 * (f r * f' r))) ≤ R * w R ^ 2 * f R ^ 2 := by
    have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := fun r ↦ r * w r ^ 2 * f r ^ 2)
      (g' := fun r ↦ (1 * w r ^ 2 + r * (2 * w r * deriv w r)) * f r ^ 2 + r * w r ^ 2 * (2 * f r * f' r)) hR.le (by fun_prop)
      (fun r hr ↦ ((((hasDerivAt_id r).mul (((hw.toGL.hasDerivAt hr.1).pow 2).congr_deriv (by norm_num))).mul
        (((hd r hr).pow 2).congr_deriv (by norm_num)))).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).1 (h3.add h4)) fun r hr ↦ by
        have hw0 := hw.pos hr.1
        have hw' : 0 ≤ deriv w r := by
          have := hw.toGL.logDeriv_pos hr.1
          exact ((div_pos_iff_of_pos_right hw0).1 this).le
        have : 0 ≤ r * (2 * w r * deriv w r) * f r ^ 2 := by have := hr.1.le; positivity
        nlinarith
    simpa using h
  calc c * ∫ r in (0 : ℝ)..R, w r ^ 2 / √(1 + r ^ 2) * f r ^ 2 * r
      = ∫ r in (0 : ℝ)..R, c * (w r ^ 2 / √(1 + r ^ 2) * f r ^ 2 * r) := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ r in (0 : ℝ)..R, (η * (w r ^ 2 * f' r ^ 2 * r) + c ^ 2 / η * (w r ^ 2 * f r ^ 2 * r)
          + c * (w r ^ 2 * f r ^ 2 + 2 * (r * w r ^ 2 * (f r * f' r)))) := by
        refine intervalIntegral.integral_mono_on hR.le (h2.const_mul c)
          (((hi.const_mul η).add (h1.const_mul _)).add ((h3.add h4).const_mul c)) fun r hr ↦ ?_
        have hr0 : 0 ≤ r := hr.1
        have hq : r / √(1 + r ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le (by linarith))
        have e1 : c * (w r ^ 2 / √(1 + r ^ 2) * f r ^ 2 * r) ≤ c * (w r ^ 2 * f r ^ 2) := by
          have : w r ^ 2 / √(1 + r ^ 2) * f r ^ 2 * r = (w r ^ 2 * f r ^ 2) * (r / √(1 + r ^ 2)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hq) hc
        have e2 : 0 ≤ r * w r ^ 2 * (η * f' r + c * f r) ^ 2 / η := by positivity
        have e3 : r * w r ^ 2 * (η * f' r + c * f r) ^ 2 / η =
            η * (w r ^ 2 * f' r ^ 2 * r) + c ^ 2 / η * (w r ^ 2 * f r ^ 2 * r) + c * (2 * (r * w r ^ 2 * (f r * f' r))) := by
          field_simp; ring
        linarith
    _ = η * (∫ r in (0 : ℝ)..R, w r ^ 2 * f' r ^ 2 * r) + c ^ 2 / η * (∫ r in (0 : ℝ)..R, w r ^ 2 * f r ^ 2 * r)
          + c * ∫ r in (0 : ℝ)..R, (w r ^ 2 * f r ^ 2 + 2 * (r * w r ^ 2 * (f r * f' r))) := by
        rw [intervalIntegral.integral_add ((hi.const_mul η).add (h1.const_mul _)) ((h3.add h4).const_mul c),
          intervalIntegral.integral_add (hi.const_mul η) (h1.const_mul _), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ _ := by gcongr

end GPFilament
