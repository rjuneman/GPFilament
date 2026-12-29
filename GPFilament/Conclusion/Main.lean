/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Refinement
import GPFilament.Linear.LiftRate

/-! # Existence of a Gross–Pitaevskii vortex filament -/

@[expose] public noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Vortex filament existence, given uniform growth for the linear estimates. -/
theorem vortex_filament_of_growth (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : IsAdmissibleFlow L T γ₀)
    (ρ₀ : ℝ) (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w)
    (hGrowth : UniformGrowthBounds w) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧
      HasFilament L T γ₀ ρ₀ w C ε₀ F := by
  obtain ⟨C, ε₀, F, hC, hε₀, hε₂, hFilament, _⟩ :=
    vortex_filament_refined_of_growth L T γ₀ hγ₀ ρ₀ hρ₀ w hw 1 hGrowth
  exact ⟨C, ε₀, F, hC, hε₀, hε₂, hFilament⟩

/-- **Theorem 1** of the paper. Let `γ₀` be an admissible flow, `ρ₀` a uniform tube
radius for `γ₀`, and `w` the degree-one profile. Then there are constants `C > 0` and
`0 < ε₀ < e⁻²` and, for each `0 < ε < ε₀`, a finite-energy solution `u_ε`, a filament `γ_ε`, a
normal frame along it and a phase `β_ε`, with the properties listed in `HasFilament`. -/
theorem vortex_filament (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : IsAdmissibleFlow L T γ₀)
    (ρ₀ : ℝ) (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧
      HasFilament L T γ₀ ρ₀ w C ε₀ F :=
  vortex_filament_of_growth L T γ₀ hγ₀ ρ₀ hρ₀ w hw (uniform_growth hw)

end GPFilament
