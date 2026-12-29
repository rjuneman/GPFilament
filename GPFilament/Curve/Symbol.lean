/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalSymbolIdentity

/-! # The Fourier symbol of the linearised normal field -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- C6: the linearised normal field on the side of Fourier coefficients. After the flat operator, the transport along the tangent and
the logarithmic term with the matrix `M`, the remainder is a smooth function of the jet with values in the bounded operators. -/
theorem curvature_log {L : ℝ} [Fact (0 < L)] : IsOpen (symbolDomain L) ∧ ∃ ℛ : C(AddCircle L, SymbolJet) → OpMatrix ℂ²,
    ContDiffOn ℝ ∞ ℛ (symbolDomain L) ∧
    (∀ a : ℝ, ∀ u ∈ symbolDomain L, translateCircle a u ∈ symbolDomain L ∧ OpMatrix.IsTranslate L a (ℛ u) (ℛ (translateCircle a u))) ∧
    ∀ {lam 𝔞 : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}, IsFramedLoop L lam 𝔞 Γ e₁ e₂ → (∀ s h, h ∈ Icc (-(L / 2)) (L / 2) → dividedDiff Γ s h ≠ 0) →
      toCircle L (symbolJet 𝔞 Γ e₁) ∈ symbolDomain L ∧
      ∀ {y : ℝ → ℝ²}, ContDiff ℝ ∞ y → Periodic y L → ∀ n : ℤ,
        let Y := frameField e₁ e₂ y
        let ŷ := AddCircle.fourierCoeff (toCircle L (frameComponents e₁ e₂ Y))
        AddCircle.fourierCoeff (toCircle L (frameComponents e₁ e₂ (normalFieldVariation L lam Γ (constantSpeedLift L lam Γ Y)))) n =
          rotSymbol (flatSymbol (L * lam) (L * 𝔞) n) (flatSymbol (L * lam) (-(L * 𝔞)) n) (ŷ n)
          + ∑' k : ℤ, (AddCircle.fourierCoeff (toCircle L fun s ↦ ((-(tangentialField L lam Γ s / (L * lam)) : ℝ) : ℂ)) (n - k) •
                (2 * Real.pi * Complex.I * k) • ŷ k
              + (Real.log (freqWeight k) : ℂ) • AddCircle.fourierCoeff (toCircle L fun s ↦ curvatureLog (normalCurvature lam Γ e₁ e₂ s)) (n - k) (ŷ k))
          + (ℛ (toCircle L (symbolJet 𝔞 Γ e₁))).apply ŷ n := by
  refine ⟨isOpen_symbolDomain, NormalKernel.normalRemainder, NormalKernel.normalRemainder_smooth, ?_, ?_⟩
  · intro a u hu
    exact ⟨translate_mem_symbolDomain a hu, NormalKernel.normalRemainder_translate a hu⟩
  · intro lam a Γ e₁ e₂ F hne
    exact ⟨symbolJet_mem_symbolDomain F hne,
      fun hy hp n => NormalKernel.normalField_fourier_identity F hne ⟨hy,hp⟩ n⟩

end GPFilament
