/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LinearEstimate
public import GPFilament.Conclusion.Assembly
import GPFilament.Linear.LiftRate

/-! # Filament existence with the refined motion law -/

@[expose] public noncomputable section

open Set

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The refined motion law, given uniform growth for the linear estimates. -/
theorem vortex_filament_refined_of_growth (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : IsAdmissibleFlow L T γ₀) (ρ₀ : ℝ) (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) (q : ℕ)
    (hGrowth : UniformGrowthBounds w) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧ HasFilament L T γ₀ ρ₀ w C ε₀ F ∧
      ∃ (δ Cq bq : ℝ) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < Cq ∧ 0 ≤ bq ∧ ∀ ε ∈ Ioo 0 ε₀,
        SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧ ∀ t ∈ Icc 0 T, sobolevNorm L q (fun s ↦ F.γ ε s t - γ₁ ε s t) ≤ Cq * ε * |Real.log ε| ^ bq := by
  obtain ⟨Λ, hΛ, hLinear⟩ := linear_estimate_of_growth hγ₀ hw (half_pos hρ₀.1) hGrowth
  exact filament_of_construction hγ₀ hρ₀ hw hΛ hLinear q

/-- F10: the refined motion law. -/
theorem vortex_filament_refined (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : IsAdmissibleFlow L T γ₀) (ρ₀ : ℝ) (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) (q : ℕ) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧ HasFilament L T γ₀ ρ₀ w C ε₀ F ∧
      ∃ (δ Cq bq : ℝ) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < Cq ∧ 0 ≤ bq ∧ ∀ ε ∈ Ioo 0 ε₀,
        SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧ ∀ t ∈ Icc 0 T, sobolevNorm L q (fun s ↦ F.γ ε s t - γ₁ ε s t) ≤ Cq * ε * |Real.log ε| ^ bq :=
  vortex_filament_refined_of_growth L T γ₀ hγ₀ ρ₀ hρ₀ w hw q (uniform_growth hw)

end GPFilament
