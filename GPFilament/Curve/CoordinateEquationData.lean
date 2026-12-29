/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRemainderReserve
public import GPFilament.Curve.CoordinateEvolution

/-! # The common domain and closed reserve of the linear equation coefficients -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L R r σ K : ℝ} [Fact (0 < L)]
variable (S : Solver L r σ (R+1) K)

/-- The three coefficient maps have a common translation-invariant domain. -/
theorem linearRemainder_coordinate_data :
    let W := linearRemainderDomain S
    let A := toLoop S ∘ coordinatePathInput (L := L)
    let B := toBackground S ∘ coordinatePathInput (L := L)
    let Q := linearRemainder S (NormalKernel.normalRemainder (L := L))
    IsOpen W ∧ ContDiffOn ℝ ∞ A W ∧ ContDiffOn ℝ ∞ B W ∧ ContDiffOn ℝ ∞ Q W ∧
      (∀ a u, u ∈ W → translateCircle a u ∈ W ∧ IsTranslate L a (A u) (A (translateCircle a u)) ∧
        IsTranslate L a (B u) (B (translateCircle a u)) ∧ IsTranslate L a (Q u) (Q (translateCircle a u))) ∧
      ∀ u ∈ W, ∀ V, IsRapid V → HasMeanMode V →
        HasMeanMode ((A u).apply V) ∧ HasMeanMode ((B u).apply V) ∧ HasMeanMode ((Q u).apply V) ∧
          (A u).apply ((B u).apply V) = V ∧ (B u).apply ((A u).apply V) = V := by
  intro W A B Q
  have hp : MapsTo (coordinatePathInput (L := L)) W (coordinateDomain S) := fun _ h ↦ h.1.1.2.1
  refine ⟨linearRemainderDomain_open S,(toLoop_smooth S).comp coordinatePathInput_smooth.contDiffOn hp,
    (toBackground_smooth S).comp coordinatePathInput_smooth.contDiffOn hp,
    linearRemainder_smooth S NormalKernel.normalRemainder_smooth,?_,?_⟩
  · intro a u hu
    have h := hp hu
    have hℛ (b : ℝ) (v : Path L SymbolJet) (hv : v ∈ symbolDomain L) :
        IsTranslate L b (NormalKernel.normalRemainder v) (NormalKernel.normalRemainder (translateCircle b v)) :=
      NormalKernel.normalRemainder_translate b hv
    have hQ := linearRemainder_translate S (ℛ := NormalKernel.normalRemainder (L := L)) hℛ a hu
    refine ⟨linearRemainderDomain_translate S a hu,?_,?_,
      hQ⟩
    · change IsTranslate L a (toLoop S (coordinatePathInput u)) (toLoop S (coordinatePathInput (translateCircle a u)))
      rw [coordinatePathInput_translate]
      exact toLoop_translate S a h
    · change IsTranslate L a (toBackground S (coordinatePathInput u))
        (toBackground S (coordinatePathInput (translateCircle a u)))
      rw [coordinatePathInput_translate]
      exact toBackground_translate S a h
  · intro u hu V hV hmean
    have ⟨h₁,h₂,h₃,h₄⟩ := coordinates_inverse S (hp hu) hmean hV
    have hs : Summable (fun n ↦ ‖V n‖) := by simpa using hV 0
    let P := equationRemainderBlocks S (NormalKernel.normalRemainder (L := L)) u
    have hB (n : ℤ) : ‖V n‖ ≤ ∑' k, ‖V k‖ := hs.le_tsum n (fun _ _ ↦ norm_nonneg _)
    have hQ : HasMeanMode ((assembleRemainder L P).apply V) := assembleRemainder_meanMode P hB
    exact ⟨h₁,h₂,hQ,h₃,h₄⟩

end GPFilament.Coordinate
