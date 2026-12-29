/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Regional
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Analysis.SobolevEmbedding

/-! # The mass and the first Sobolev norm in the auxiliary energy -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.EnergyParts

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev mass (h : ℝ³ → ℂ) : ℝ := ∫ x, ‖h x‖ ^ 2

abbrev derivativeEnergy (h : ℝ³ → ℂ) : ℝ := ∫ x, ‖fderiv ℝ h x‖ ^ 2

theorem hNorm_one_sq (h : ℝ³ → ℂ) : hNorm 1 h ^ 2 = mass h + derivativeEnergy h := by
  rw [hNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,norm_iteratedFDeriv_zero,norm_iteratedFDeriv_one]

theorem mass_integrable {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    Integrable (fun x ↦ ‖h x‖ ^ 2) := by
  simpa only [norm_iteratedFDeriv_zero] using hh.2 0

theorem derivative_integrable {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    Integrable (fun x ↦ ‖fderiv ℝ h x‖ ^ 2) := by
  simpa only [norm_iteratedFDeriv_one] using hh.2 1

theorem mass_le_hNorm (h : ℝ³ → ℂ) : mass h ≤ hNorm 1 h ^ 2 := by
  rw [hNorm_one_sq]
  exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)

theorem mass_le_aux {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) :
    B.c ^ 2 * mass h ≤ B.auxEnergy t w h :=
  le_add_of_nonneg_left (add_nonneg (Regional.transverseEnergy_nonneg H h) (Regional.longForm_nonneg H h))

theorem sqrt_mass_le_hNorm (h : ℝ³ → ℂ) : √(mass h) ≤ hNorm 1 h :=
  (Real.sqrt_le_sqrt (mass_le_hNorm h)).trans_eq (Real.sqrt_sq (Sobolev.hNorm_nonneg _ _))

theorem scaled_sqrt_mass_le_aux {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsStaticBackground w K B t) (hc : 0 ≤ B.c) (h : ℝ³ → ℂ) :
    B.c * √(mass h) ≤ √(B.auxEnergy t w h) := by
  simpa only [Real.sqrt_mul (sq_nonneg B.c),Real.sqrt_sq hc] using Real.sqrt_le_sqrt (mass_le_aux H h)

private theorem norm_jet_I_mul {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun x ↦ Complex.I * h x) x‖ = ‖iteratedFDeriv ℝ m h x‖ := by
  change ‖iteratedFDeriv ℝ m (Complex.I • h) x‖ = _
  rw [iteratedFDeriv_const_smul_apply ((hh.of_le (show (m : ℕ∞ω) ≤ ∞ by simp)).contDiffAt),
    norm_smul,Complex.norm_I,one_mul]

theorem sobolev_I_mul {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    IsSobolevSmooth (fun x ↦ Complex.I * h x) :=
  ⟨contDiff_const.mul hh.1,fun m ↦ by simpa only [norm_jet_I_mul hh.1] using hh.2 m⟩

theorem hNorm_I_mul {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (m : ℕ) :
    hNorm m (fun x ↦ Complex.I * h x) = hNorm m h := by
  simp only [hNorm,norm_jet_I_mul hh.1]

theorem forcing_pair_le {h f : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hf : IsSobolevSmooth f) :
    |∫ x, ⟪f x,Complex.I * h x⟫_ℝ| ≤ √(mass f)*√(mass h) := by
  have hi := SobolevEmbedding.integrable_mul_of_sq hf.1.continuous.norm.aestronglyMeasurable
    hh.1.continuous.norm.aestronglyMeasurable (mass_integrable hf) (mass_integrable hh)
  have he (x : ℝ³) : ‖⟪f x,Complex.I*h x⟫_ℝ‖ ≤ ‖f x‖*‖h x‖ := by
    simpa only [Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul] using
      abs_real_inner_le_norm (f x) (Complex.I*h x)
  have ha := SobolevEmbedding.integral_mul_le_sqrt hf.1.continuous.norm.aestronglyMeasurable
    hh.1.continuous.norm.aestronglyMeasurable (mass_integrable hf) (mass_integrable hh)
  have hm : Integrable (fun x ↦ ⟪f x,Complex.I * h x⟫_ℝ) :=
    hi.mono' (hf.1.continuous.inner (continuous_const.mul hh.1.continuous)).aestronglyMeasurable
      (.of_forall he)
  have habs : (∫ x, |‖f x‖ * ‖h x‖|) = ∫ x, ‖f x‖ * ‖h x‖ := by
    apply integral_congr_ae
    exact .of_forall fun x ↦ abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [habs] at ha
  exact (norm_integral_le_integral_norm _).trans ((integral_mono hm.norm hi he).trans ha)

end GPFilament.EnergyParts
