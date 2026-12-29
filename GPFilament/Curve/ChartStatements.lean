/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Evolution

/-! # The hypotheses of the linear curve inverse -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

/-- The conclusion of C8 (`linear_chart_equation`): in the coordinates of the loop the linearised curve equation is a system of the form of C9. -/
def HasChartEquation (L R ρ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) : Prop :=
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, LinearJet)) (𝒮 𝒮' 𝒬 : C(AddCircle L, LinearJet) → OpMatrix ℂ³), IsOpen W ∧
      F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒮 W ∧ ContDiffOn ℝ ∞ 𝒮' W ∧ ContDiffOn ℝ ∞ 𝒬 W ∧
      (∀ a : ℝ, ∀ u ∈ W, translateCircle a u ∈ W ∧ OpMatrix.IsTranslate L a (𝒮 u) (𝒮 (translateCircle a u)) ∧
        OpMatrix.IsTranslate L a (𝒮' u) (𝒮' (translateCircle a u)) ∧ OpMatrix.IsTranslate L a (𝒬 u) (𝒬 (translateCircle a u))) ∧
      (∀ u ∈ W, ∀ V : ℤ → ℂ³, IsRapid V → HasMeanMode V → HasMeanMode ((𝒮 u).apply V) ∧ HasMeanMode ((𝒮' u).apply V) ∧
        HasMeanMode ((𝒬 u).apply V) ∧ (𝒮 u).apply ((𝒮' u).apply V) = V ∧ (𝒮' u).apply ((𝒮 u).apply V) = V) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < δ →
        IsBackgroundPath L T R 𝔞 δ 𝔠 b → IsGraphPath L T ρ₂ ρ₁ b f β g lam →
        let u := fun t ↦ toCircle L (linearJet T δ 𝔠 b f β t)
        (∀ t ∈ Icc 0 T, u t ∈ F ∧ ∀ {y : ℝ → ℝ²} {βy : ℝ} {η : ℝ → ℝ}, ContDiff ℝ ∞ y → Periodic y L →
          (b t).IsChartVariation L (f · t) (g · t) y βy η →
          (b t).loopCoeff L (lam t) (f · t) (g · t) y η = (𝒮 (u t)).apply (directionCoeff L y βy)) ∧
        ∀ {y r : ℝ → ℝ → ℝ²} {βy βr : ℝ → ℝ}, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2, βy p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Periodic (y · t) L) → ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (r p.1 p.2, βr p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Periodic (r · t) L) →
          (∀ t ∈ Icc 0 T, toCircle L (fun s ↦ (derivWithin (y s) (Icc 0 T) t, derivWithin βy (Icc 0 T) t)) =
            fderiv ℝ 𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ 𝔠 s)) (toCircle L fun s ↦ (stateJet (y · t) (βy t) s, 0))
              + toCircle L fun s ↦ (r s t, βr t)) →
          ∀ t ∈ Icc 0 T, ∀ n : ℤ,
            HasDerivWithinAt (fun τ ↦ (𝒮 (u τ)).apply (directionCoeff L (y · τ) (βy τ)) n)
              ((chartSystem L δ 𝔠 b f g lam fun τ ↦ 𝒬 (u τ)).apply δ⁻¹ t ((𝒮 (u t)).apply (directionCoeff L (y · t) (βy t))) n
                + (𝒮 (u t)).apply (directionCoeff L (r · t) (βr t)) n) (Icc 0 T) t

/-- The conclusion of C19 (`chart_coefficients`): the other coefficients of the system are smooth maps of the jet. -/
def HasChartCoefficients (L R ρ ρ₁ : ℝ) [Fact (0 < L)] : Prop :=
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, LinearJet)) (𝒜 ℳ : C(AddCircle L, LinearJet) → OpMatrix ℂ³) (ℓ ϑ : C(AddCircle L, LinearJet) → ℝ),
      IsOpen W ∧ F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒜 W ∧ ContDiffOn ℝ ∞ ℳ W ∧ ContDiffOn ℝ ∞ ℓ W ∧ ContDiffOn ℝ ∞ ϑ W ∧ (∀ u ∈ W, 0 < ℓ u) ∧
      (∀ a : ℝ, ∀ u ∈ W, translateCircle a u ∈ W ∧ OpMatrix.IsTranslate L a (𝒜 u) (𝒜 (translateCircle a u)) ∧
        OpMatrix.IsTranslate L a (ℳ u) (ℳ (translateCircle a u)) ∧ ℓ (translateCircle a u) = ℓ u ∧ ϑ (translateCircle a u) = ϑ u) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Q : ℝ → OpMatrix ℂ³}, 0 < T → 0 < δ →
        IsBackgroundPath L T R 𝔞 δ 𝔠 b → IsGraphPath L T ρ₂ ρ₁ b f β g lam → ∀ t ∈ Icc 0 T,
          let u := toCircle L (linearJet T δ 𝔠 b f β t)
          u ∈ F ∧ ℓ u = L * lam t ∧
          ϑ u = L * frameConnection ((b t).loopFrame L (lam t) (f · t) (g · t)).1 ((b t).loopFrame L (lam t) (f · t) (g · t)).2 0 ∧
          ∀ j k, 𝒜 u j k = (chartSystem L δ 𝔠 b f g lam Q).A t j ∧ ℳ u j k = (chartSystem L δ 𝔠 b f g lam Q).M t j

end GPFilament

end
