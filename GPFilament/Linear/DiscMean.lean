/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscIntegration

/-! # The zero angular mode and its boundary term -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Real Set
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.DiscCoercivity

theorem mean_derivatives {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    deriv (meanPhase u) r = (deriv (radialCoeff u 0) r).re ∧
      deriv (meanAmplitude u) r = (deriv (radialCoeff u 0) r).im := by
  have h := ((contDiff_radialCoeff hu 0).1.differentiable (by simp) r).hasDerivAt
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h).deriv⟩

theorem mean_mass (u : ℝ × ℝ → ℂ) (r : ℝ) :
    modeMass u 0 r = meanPhase u r ^ 2 + meanAmplitude u r ^ 2 := norm_square _

theorem mean_amplitude (u : ℝ × ℝ → ℂ) (r : ℝ) : modeAmplitude u 0 r = meanAmplitude u r ^ 2 := by
  simp only [modeAmplitude,meanAmplitude,neg_zero,norm_square,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

theorem mean_kinetic {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (r : ℝ) :
    modeKinetic u 0 r = deriv (meanPhase u) r ^ 2 + deriv (meanAmplitude u) r ^ 2 +
      (meanPhase u r ^ 2 + meanAmplitude u r ^ 2) / r ^ 2 := by
  simp only [modeKinetic,mean_mass,norm_square,Int.cast_zero,zero_add,one_pow,one_mul,(mean_derivatives hu r).1,(mean_derivatives hu r).2]

theorem mean_remove {u : ℝ × ℝ → ℂ} (hu : Continuous u) :
    meanPhase (removeMean u) = (fun _ ↦ 0) ∧ meanAmplitude (removeMean u) = meanAmplitude u := by
  constructor <;> ext r <;> simp [meanPhase,meanAmplitude,coeff_removeMean u hu]

theorem mean_energy_remove_le {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u) (w : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    modeEnergy w (removeMean u) 0 r ≤ modeEnergy w u 0 r := by
  have h := mean_remove hu.continuous
  unfold modeEnergy
  rw [mean_kinetic (removeMean_smooth hu),mean_kinetic hu,mean_mass,mean_mass,mean_amplitude,mean_amplitude,h.1,h.2,deriv_const]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add,add_div]
  apply mul_le_mul_of_nonneg_right _ hr
  nlinarith [sq_nonneg (deriv (meanPhase u) r),div_nonneg (sq_nonneg (meanPhase u r)) (sq_nonneg r),
    div_nonneg (sq_nonneg (meanPhase u r)) (by positivity : 0 ≤ 1 + r ^ 2)]

theorem mean_energy_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    {r : ℝ} (hr : 0 < r) :
    modeEnergy w (removeMean u) 0 r ≤
      2 * ((deriv (meanAmplitude u) r ^ 2 + meanAmplitude u r ^ 2 / r ^ 2 + meanAmplitude u r ^ 2 / w r ^ 2) * r) := by
  have h := mean_remove hu.continuous
  unfold modeEnergy
  rw [mean_kinetic (removeMean_smooth hu),mean_mass,mean_amplitude,h.1,h.2,deriv_const]
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add]
  rw [← mul_assoc (2 : ℝ)]
  apply mul_le_mul_of_nonneg_right _ hr.le
  have hW : 0 < w r ^ 2 := sq_pos_of_pos (hw.pos hr)
  have hW' : w r ^ 2 ≤ 1 := by nlinarith [hw.lt_one hr,hw.pos hr]
  have hM : meanAmplitude u r ^ 2 ≤ meanAmplitude u r ^ 2 / w r ^ 2 :=
    (le_div_iff₀ hW).2 (mul_le_of_le_one_right (sq_nonneg _) hW')
  nlinarith [div_le_self (sq_nonneg (meanAmplitude u r)) (show 1 ≤ 1 + r ^ 2 by linarith [sq_nonneg r]),
    mul_le_of_le_one_left (sq_nonneg (meanAmplitude u r)) hW',sq_nonneg (deriv (meanAmplitude u) r),
    div_nonneg (sq_nonneg (meanAmplitude u r)) (sq_nonneg r)]

end GPFilament.DiscCoercivity
