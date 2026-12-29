/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseSource
import GPFilament.Planar.InverseCorrection
import GPFilament.Planar.InverseFamilies

/-! # A normalized polynomial inverse for the planar linearized Ginzburg–Landau operator -/

@[expose] public section

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace

set_option autoImplicit false

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- I4: one normalized linear inverse with polynomial bounds, radial bounds, and smooth parameter dependence. -/
theorem polynomial_inverse {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) : ∃ 𝒦 : planarSource →ₗ[ℝ] (ℝ² → ℂ),
    (∀ h, ContDiff ℝ ∞ (𝒦 h) ∧ (∀ y, GLSolvability.linearizedOp w (𝒦 h) y = (h : ℝ² → ℂ) y) ∧ 𝒦 h 0 = 0 ∧
      ∫ y in ball 0 2, ⟪𝒦 h y, Complex.I * GLSolvability.vortex w y⟫_ℝ = 0) ∧
    (∀ q : ℝ, q ≤ p → ∀ m : ℕ, ∃ (C : ℝ) (L : ℕ), ∀ (h : planarSource) (A : ℝ), HasOrder w (4 * m + 20) A (p - 2) q 0 h →
      (1 ≤ p ∨ GLSolvability.SatisfiesOrthogonality w h) → HasOrder w m (C * A) p (max q (p - 2)) L (𝒦 h)) ∧
    (∀ (q : ℝ) (m : ℕ), ∃ C : ℝ, ∀ (h : planarSource) (g : ℝ → ℝ) (A : ℝ), (∀ y, (h : ℝ² → ℂ) y = Complex.I * GLSolvability.vortex w y * (Complex.I * g ‖y‖)) →
      HasOrder w (4 * m + 20) A 0 q 0 h → HasOrder w m (C * A) 0 q 0 (𝒦 h) ∧
        ∃ g' : ℝ → ℝ, ∀ y, 𝒦 h y = Complex.I * GLSolvability.vortex w y * (Complex.I * g' ‖y‖)) ∧
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {R : ℝ} {H : P → planarSource}, Convex ℝ U → UniqueDiffOn ℝ U →
      ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ (H z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ) → (∀ a ∈ U, ∀ y, R ≤ ‖y‖ → (H a : ℝ² → ℂ) y = 0) →
      ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ 𝒦 (H z.1) z.2) (U ×ˢ univ) ∧
        ∀ a ∈ U, ∀ (v : P) (H' : planarSource), (∀ y, (H' : ℝ² → ℂ) y = fderivWithin ℝ (fun a ↦ (H a : ℝ² → ℂ) y) U a v) →
          ∀ y, fderivWithin ℝ (fun a ↦ 𝒦 (H a) y) U a v = 𝒦 H' y := by
  obtain ⟨K, hK, horder, hr, hlocal⟩ := exists_corrected_inverse hw p
  refine ⟨K, hK, ?_, ?_, fun hU hu hh hR => planarInverse_smooth_family (fun h => (hK h).1) hlocal hU hu hh hR⟩
  · intro q hq m
    obtain ⟨C, hC⟩ := horder q hq m
    exact ⟨C, 2, hC⟩
  · intro q m
    obtain ⟨C, hC⟩ := normalizedLowInverse_radial hw q m
    exact ⟨C, fun h g A hg ho => (hr h g hg).symm ▸ hC h g A hg ho⟩

end GPFilament
