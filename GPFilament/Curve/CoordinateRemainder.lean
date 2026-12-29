/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLiftOperators

/-! # Assembly of the bounded terms of the transformed equation -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open OpMatrix

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

/-- Convert the local normal terms, the tangential correction, and the varying coordinates to one matrix. -/
structure RemainderBlocks where
  localNormal : Mat
  localPrimitive : Mat
  meanTangentNormal : Mat
  speedNormal : Mat
  liftRow : Mat
  fieldRemainder : Mat
  tangentOutput : Mat
  constraintCorrection : Mat
  drift : Mat
  loopCoordinates : Mat
  coordinateRate : Mat

omit [Fact (0 < L)] in
/-- The remainder expressed on the space with a single tangential mean mode. -/
def assembleRemainder (L : ℝ) (P : RemainderBlocks) : Mat :=
  let J := composition (tangentialPrimitive L) P.liftRow
  let X := loopLiftMatrix L P.liftRow
  meanBlock
    (P.localNormal + composition P.localPrimitive J + composition P.meanTangentNormal tangentMean -
      composition P.speedNormal (composition tangentMean P.liftRow) + P.fieldRemainder +
      composition tangentMean (composition P.tangentOutput X) + P.constraintCorrection -
      composition P.loopCoordinates (composition meanProjection (composition P.drift X)) + P.coordinateRate)

omit [Fact (0 < L)] in
theorem assembleRemainder_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {P : X → RemainderBlocks}
    (hlocal : ContDiffOn ℝ ∞ (fun u ↦ (P u).localNormal) U)
    (hprimitive : ContDiffOn ℝ ∞ (fun u ↦ (P u).localPrimitive) U)
    (htangent : ContDiffOn ℝ ∞ (fun u ↦ (P u).meanTangentNormal) U)
    (hspeed : ContDiffOn ℝ ∞ (fun u ↦ (P u).speedNormal) U)
    (hlift : ContDiffOn ℝ ∞ (fun u ↦ (P u).liftRow) U)
    (hfield : ContDiffOn ℝ ∞ (fun u ↦ (P u).fieldRemainder) U)
    (hout : ContDiffOn ℝ ∞ (fun u ↦ (P u).tangentOutput) U)
    (hconstraint : ContDiffOn ℝ ∞ (fun u ↦ (P u).constraintCorrection) U)
    (hdrift : ContDiffOn ℝ ∞ (fun u ↦ (P u).drift) U)
    (hloop : ContDiffOn ℝ ∞ (fun u ↦ (P u).loopCoordinates) U)
    (hrate : ContDiffOn ℝ ∞ (fun u ↦ (P u).coordinateRate) U) :
    ContDiffOn ℝ ∞ (assembleRemainder L ∘ P) U := by
  let J (u : X) := composition (tangentialPrimitive L) (P u).liftRow
  let V (u : X) := loopLiftMatrix L (P u).liftRow
  have hJ : ContDiffOn ℝ ∞ J U := composition_smooth contDiffOn_const hlift
  have hV : ContDiffOn ℝ ∞ V U := loopLiftMatrix_smooth hlift
  have hM : ContDiffOn ℝ ∞ (fun _ : X ↦ tangentMean) U := contDiffOn_const
  have hP : ContDiffOn ℝ ∞ (fun _ : X ↦ meanProjection) U := contDiffOn_const
  have h₀ := hlocal.add (composition_smooth hprimitive hJ)
  have h₁ := (h₀.add (composition_smooth htangent hM)).sub
    (composition_smooth hspeed (composition_smooth hM hlift))
  have h₂ := ((h₁.add hfield).add (composition_smooth hM (composition_smooth hout hV))).add hconstraint
  have h₃ := h₂.sub (composition_smooth hloop (composition_smooth hP (composition_smooth hdrift hV)))
  exact meanBlock_smooth.comp_contDiffOn (h₃.add hrate)

omit [Fact (0 < L)] in
theorem assembleRemainder_meanMode (P : RemainderBlocks) {V : ℤ → ℂ³} {B : ℝ}
    (hV : ∀ n, ‖V n‖ ≤ B) :
    HasMeanMode ((assembleRemainder L P).apply V) := by
  unfold assembleRemainder meanBlock
  rw [composition_action _ _ hV]
  exact hasMeanMode_meanProjection _

omit [Fact (0 < L)] in
theorem assembleRemainder_translate {a : ℝ} {P P' : RemainderBlocks}
    (hlocal : IsTranslate L a P.localNormal P'.localNormal)
    (hprimitive : IsTranslate L a P.localPrimitive P'.localPrimitive)
    (htangent : IsTranslate L a P.meanTangentNormal P'.meanTangentNormal)
    (hspeed : IsTranslate L a P.speedNormal P'.speedNormal)
    (hlift : IsTranslate L a P.liftRow P'.liftRow)
    (hfield : IsTranslate L a P.fieldRemainder P'.fieldRemainder)
    (hout : IsTranslate L a P.tangentOutput P'.tangentOutput)
    (hconstraint : IsTranslate L a P.constraintCorrection P'.constraintCorrection)
    (hdrift : IsTranslate L a P.drift P'.drift)
    (hloop : IsTranslate L a P.loopCoordinates P'.loopCoordinates)
    (hrate : IsTranslate L a P.coordinateRate P'.coordinateRate) :
    IsTranslate L a (assembleRemainder L P) (assembleRemainder L P') := by
  let τ : Mat →L[ℝ] Mat := translateCLM L a
  have hadd {A A' B B' : Mat} (hA : IsTranslate L a A A') (hB : IsTranslate L a B B') :
      IsTranslate L a (A+B) (A'+B') := by
    have he : A'+B' = τ (A+B) := by
      rw [map_add,show A' = τ A from eq_translate hA,show B' = τ B from eq_translate hB]
    rw [he]
    exact isTranslate_translate _ _ _
  have hsub {A A' B B' : Mat} (hA : IsTranslate L a A A') (hB : IsTranslate L a B B') :
      IsTranslate L a (A-B) (A'-B') := by
    have he : A'-B' = τ (A-B) := by
      rw [map_sub,show A' = τ A from eq_translate hA,show B' = τ B from eq_translate hB]
    rw [he]
    exact isTranslate_translate _ _ _
  have hJ := composition_translate (tangentialPrimitive_translate (L := L) a) hlift
  have hX := loopLiftMatrix_translate hlift
  have hM := tangentMean_translate L a
  have hP := meanProjection_translate L a
  exact meanBlock_translate (hadd (hsub
    (hadd (hadd (hadd (hsub (hadd (hadd hlocal (composition_translate hprimitive hJ))
      (composition_translate htangent hM)) (composition_translate hspeed (composition_translate hM hlift))) hfield)
      (composition_translate hM (composition_translate hout hX))) hconstraint)
    (composition_translate hloop (composition_translate hP (composition_translate hdrift hX)))) hrate)

end GPFilament.Coordinate
