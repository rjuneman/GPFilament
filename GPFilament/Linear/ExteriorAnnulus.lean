/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorGeometry
public import GPFilament.Linear.ExteriorMean
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.PolarRepresentation
import GLSolvability.Preliminaries.MeasureTheory.Integral.EuclideanPolar

/-! # Annular coordinates and integration for a controlled tube -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric EuclideanSpace
open scoped ContDiff Interval Topology Real InnerProductSpace Matrix

namespace GPFilament.Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def annulus (a b : ℝ) : Set ℝ² := {z | a < ‖z‖ ∧ ‖z‖ < b}

theorem isOpen_annulus (a b : ℝ) : IsOpen (annulus a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem integral_annulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {f : ℝ² → ℝ}
    (hi : IntegrableOn f (annulus a b)) :
    (∫ z in annulus a b, f z) = ∫ t in a..b, t * ∫ θ in -π..π, f (polar t θ) := by
  let G (t : ℝ) := t * ∫ θ in -π..π, f (polar t θ)
  have han := (isOpen_annulus a b).measurableSet
  rw [← integral_indicator han, EuclideanSpace.integral_eq_integral_polar_iterated (hi.integrable_indicator han)]
  have he : (∫ t in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, t • (annulus a b).indicator f
      !₂[t * Real.cos θ,t * Real.sin θ]) = ∫ t in Ioi (0:ℝ), (Ioo a b).indicator G t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have H (θ : ℝ) : polar t θ ∈ annulus a b ↔ t ∈ Ioo a b := by
      change (a < ‖polar t θ‖ ∧ ‖polar t θ‖ < b) ↔ _
      rw [norm_polar_of_pos ht]
      rfl
    by_cases h : t ∈ Ioo a b
    · rw [indicator_of_mem h]
      change _ = t * ∫ θ in -π..π, f (polar t θ)
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo,← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo (fun θ _ ↦ by
        change t * (annulus a b).indicator f (polar t θ) = _
        rw [indicator_of_mem ((H θ).mpr h)])
    · rw [indicator_of_notMem h]
      calc
        _ = ∫ θ in Ioo (-π) π, (0:ℝ) :=
          setIntegral_congr_fun measurableSet_Ioo (fun θ _ ↦ by
            change t * (annulus a b).indicator f (polar t θ) = _
            rw [indicator_of_notMem (fun hy ↦ h ((H θ).mp hy)),mul_zero])
        _ = _ := integral_zero _ _
  rw [he,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha)),← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab.le]

theorem intervalIntegrable_theta {a b : ℝ} {f : ℝ² → ℝ}
    (hf : ContinuousOn f {z | a ≤ ‖z‖ ∧ ‖z‖ ≤ b}) {t : ℝ} (ht : t ∈ Icc a b) (ht₀ : 0 < t) :
    IntervalIntegrable (fun θ ↦ f (polar t θ)) volume (-π) π := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by linarith [Real.pi_pos])
  apply hf.comp (EuclideanSpace.contDiff_polar_angular t).continuous.continuousOn
  intro θ _
  change a ≤ ‖polar t θ‖ ∧ ‖polar t θ‖ ≤ b
  rwa [norm_polar_of_pos ht₀]

theorem norm_polar_direction (θ : ℝ) : ‖(!₂[Real.cos θ,Real.sin θ] : ℝ²)‖ = 1 := by
  simpa only [polar,one_mul] using norm_polar_of_pos one_pos θ

theorem norm_polar_angular {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖(!₂[-(t*Real.sin θ),t*Real.cos θ] : ℝ²)‖ = t := by
  rw [← sq_eq_sq₀ (norm_nonneg _) ht.le,real_norm_sq_eq,Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,neg_sq,mul_pow,← mul_add,Real.sin_sq_add_cos_sq,mul_one]

theorem contDiff_uncurry_polar : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ polar q.1 q.2) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_fst.mul contDiff_snd.cos
  · exact contDiff_fst.mul contDiff_snd.sin

end GPFilament.Exterior
