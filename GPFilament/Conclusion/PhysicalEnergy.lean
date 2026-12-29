/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.SobolevCutoff

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ContDiff

namespace GPFilament

open Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- F5: a correction in the smooth Sobolev class keeps the energy finite. -/
theorem finite_energy {u η : ℝ³ → ℂ} {C : ℝ} (hu : ContDiff ℝ ∞ u) (hb : ∀ x, ‖u x‖ ≤ C) (h : MemLp (fderiv ℝ u) 2 ∧ MemLp (fun x ↦ 1 - ‖u x‖ ^ 2) 2)
    (hη : IsSobolevSmooth η) : MemLp (fderiv ℝ (u + η)) 2 ∧ MemLp (fun x ↦ 1 - ‖(u + η) x‖ ^ 2) 2 := by
  have hηd : MemLp (fderiv ℝ η) 2 := by
    refine (memLp_two_iff_integrable_sq_norm
      (hη.1.continuous_fderiv (by simp)).aestronglyMeasurable).mpr ?_
    have H := hη.2 1
    simpa only [norm_iteratedFDeriv_one] using H
  have hηp : MemLp η 2 := (memLp_two_iff_integrable_sq_norm
    hη.1.continuous.aestronglyMeasurable).mpr (by simpa only [norm_iteratedFDeriv_zero] using hη.2 0)
  obtain ⟨D,hD⟩ := sobolev_sup
  refine ⟨?_,?_⟩
  · have H : fderiv ℝ (u+η) = fderiv ℝ u + fderiv ℝ η := by
      funext x
      exact fderiv_add (hu.differentiable (by simp) x) (hη.1.differentiable (by simp) x)
    rw [H]
    exact h.1.add hηd
  · let d (x : ℝ³) := ‖(u+η) x‖^2 - ‖u x‖^2
    have hdc : Continuous d := ((hu.continuous.add hη.1.continuous).norm.pow 2).sub (hu.continuous.norm.pow 2)
    have hd : MemLp d 2 := hηp.of_le_mul (c := 2*C+D*hNorm 2 η) hdc.aestronglyMeasurable
      (.of_forall fun x ↦ by
        change |‖u x+η x‖^2 - ‖u x‖^2| ≤ _
        rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have h₁ := abs_norm_sub_norm_le (u x+η x) (u x)
        rw [add_sub_cancel_left] at h₁
        have h₂ : ‖u x+η x‖ + ‖u x‖ ≤ 2*C+D*hNorm 2 η := by
          linarith [norm_add_le (u x) (η x),hb x,hD hη x]
        exact mul_le_mul h₂ h₁ (abs_nonneg _) (by linarith [add_nonneg (norm_nonneg (u x+η x)) (norm_nonneg (u x))]))
    have he : (fun x ↦ 1 - ‖(u+η) x‖^2) = (fun x ↦ 1 - ‖u x‖^2) - d := by
      funext x
      dsimp [d]
      ring
    rw [he]
    exact h.2.sub hd

end GPFilament
