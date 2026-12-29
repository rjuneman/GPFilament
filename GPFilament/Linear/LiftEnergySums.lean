/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyChartJet

/-! # Bounds for combining the two normal translation fields -/

@[expose] public noncomputable section

open scoped ContDiff

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A finite sum of the two translations preserves the normal and axial jet bounds. -/
theorem lift_sum_chart_jet {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a)
    {f : Fin 2 → ℝ → ℝ² → ℂ} {s : ℝ} {y : ℝ²} {A B C : ℝ}
    (hf : ∀ j, EnergyChartJet (f j) s y A B C) :
    EnergyChartJet (fun u z ↦ ∑ j : Fin 2, (a u j : ℂ) * f j u z) s y
      (2 * ‖a s‖ * A) (2 * ‖a s‖ * B) (2 * (‖a s‖ * C + A * ‖deriv a s‖)) := by
  have hc (j : Fin 2) : EnergyJet (fun u ↦ a u j) s ‖a s‖ ‖deriv a s‖ := by
    let L : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj j
    have hh := L.hasFDerivAt.comp_hasDerivAt s (ha.differentiable (by simp) s).hasDerivAt
    change HasDerivAt (fun u ↦ a u j) (deriv a s j) s at hh
    refine ⟨hh.differentiableAt,?_ ,?_⟩
    · simpa only [Real.norm_eq_abs] using EuclideanSpace.abs_apply_le_norm (a s) j
    · rw [← norm_deriv_eq_norm_fderiv,hh.deriv,Real.norm_eq_abs]
      exact EuclideanSpace.abs_apply_le_norm (deriv a s) j
  have h (j : Fin 2) := (EnergyChartJet.axial_only (y := y) (hc j).ofReal).mul (hf j)
  simp only [Fin.sum_univ_two]
  refine ((h 0).add (h 1)).mono ?_ ?_ ?_ <;> ring_nf <;> exact le_rfl

end GPFilament.LiftSize

end
