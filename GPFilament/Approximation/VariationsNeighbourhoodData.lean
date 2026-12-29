/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationData
public import GPFilament.Linear.MovingDensity
import GPFilament.Approximation.CurveStepBounds
public import GPFilament.Analysis.SobolevBasic

/-! # The conclusion of the fixed-neighbourhood approximation theorem -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff BigOperators

namespace GPFilament.VariationsNeighbourhood

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The approximation sequence and residual estimates with a specified bound `H`. -/
def Conclusion (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (w : ℝ → ℝ) (N : ℕ) (M κ : ℝ) (K : ℕ)
    (δ ε H : ℝ) (V' : Set P) (h : ℝ → P → ℝ³) : Prop :=
  let V : Set P := {p | ε • p ∈ V'}
  ∃ (D : ℕ → P → TerminalStage) (a : P → ℝ → ℝ → ℝ),
    (∀ p ∈ V, SolvesRefinedLaw L T δ ε w (fun s _ ↦ (D 0 p).Γ s 0) (D 0 p).Γ (a p)) ∧
    (∀ k ≤ K, IsSmoothStageFamily V T (D k) ∧ HasPhysicalJets V T N ε H (fun p ↦ (D k p).U) ∧ HasProfileBound w V T (δ / 5) N ε (H * ε) (D k) ∧
      (∀ t ∈ Icc 0 T, IsBoundedFamily N (fun _ ↦ H * ε) V (fun s p ↦ (D k p).Γ s t - (D 0 p).Γ s t)) ∧
      ∀ p ∈ V, IsConstantSpeedFamily L T (D k p).Γ ∧ IsOrientedNormalFrame L T (D k p).Γ (D k p).e₁ (D k p).e₂ ∧ (∀ s, (D k p).Γ s 0 = (D 0 p).Γ s 0) ∧
        IsReparametrisation L (fun s ↦ γ₀ s 0 + h s (ε • p)) ((D k p).Γ · 0) ∧ ∀ t ∈ Icc 0 T, ∀ s, (D k p).U ((D k p).Γ s t) t = 0) ∧
    HasPhysicalJets V T N ε (H * ε ^ 2) (fun p ↦ gpResidual ε T (D 0 p).U) ∧ (∀ p ∈ V, ∀ t ∈ Icc 0 T, ∀ x, (D K p).U x t = 0 ↔ x ∈ range ((D K p).Γ · t)) ∧
    ∀ Y : P → ℝ³ → ℝ → ℝ³, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ Y z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T) →
      (∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ l ≤ N + 1, ∀ x, ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ Y q x t) V p v) x‖ ≤ κ ∧
        ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ derivWithin (Y q x) (Icc 0 T) t) V p v) x‖ ≤ κ) →
      ∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ 2,
        let F : ℝ³ → ℂ := fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ (fun f : ℝ³ → ℝ → ℂ ↦ backgroundDefect T f (Y q) 0)^[j] (gpResidual ε T (D K q).U) x t) V p v
        ContDiff ℝ ∞ F ∧ (∀ l ≤ N, Integrable fun x ↦ ‖iteratedFDeriv ℝ l F x‖ ^ 2) ∧ hNorm N F ≤ ε ^ M

theorem Conclusion.mono {L T δ ε H H' : ℝ} {γ₀ : ℝ → ℝ → ℝ³} {w : ℝ → ℝ}
    {N K : ℕ} {M κ : ℝ} {V' : Set P} {h : ℝ → P → ℝ³}
    (hε : 0 ≤ ε) (hH : H ≤ H') (hs : Conclusion L T γ₀ w N M κ K δ ε H V' h) :
    Conclusion L T γ₀ w N M κ K δ ε H' V' h := by
  obtain ⟨D,a,hLaw,hStages,hFirst,hZero,hReserve⟩ := hs
  have hεH := mul_le_mul_of_nonneg_right hH hε
  refine ⟨D,a,hLaw,?_,?_,hZero,hReserve⟩
  · intro k hk
    obtain ⟨hSmooth,hField,hProfile,hCurve,hGeometry⟩ := hStages k hk
    refine ⟨hSmooth,?_,?_,?_,hGeometry⟩
    · intro i hi p hp v hv t ht j hj x
      exact (hField i hi p hp v hv t ht j hj x).trans
        (div_le_div_of_nonneg_right hH (pow_nonneg hε j))
    · intro t ht s p hp y hy i hi
      exact (hProfile t ht s p hp y hy i hi).trans
        (mul_le_mul_of_nonneg_right hεH (by positivity))
    · intro t ht
      exact CurveStep.finite_family_mono (hCurve t ht) le_rfl (fun _ _ ↦ hεH)
  · intro i hi p hp v hv t ht j hj x
    exact (hFirst i hi p hp v hv t ht j hj x).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH (sq_nonneg ε)) (pow_nonneg hε j))


end GPFilament.VariationsNeighbourhood

end
