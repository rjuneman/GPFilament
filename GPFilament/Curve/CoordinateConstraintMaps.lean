/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRemainderFields

/-! # The forcing coefficients of the off-solution tangential solve -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

def tangentForcingDomain : Set (Path L InputJet) :=
  localVelocityDomain S ∩ tangentRatioDomain S

theorem tangentForcingDomain_open : IsOpen (tangentForcingDomain S) :=
  (localVelocityDomain_open S).inter (tangentRatioDomain_open S)

theorem tangentForcingDomain_translate (a : ℝ) :
    MapsTo (translateCircle a) (tangentForcingDomain S) (tangentForcingDomain S) :=
  fun _ hu ↦ ⟨localVelocityDomain_translate S a hu.1,tangentRatioDomain_translate S a hu.2⟩

/-- Multiply the ambient velocity derivative by the reciprocal tangent coefficient. -/
def tangentForcingVector (u : Path L InputJet) : Path L ℝ³ :=
  reciprocalTangent S u • ambientVelocitySpatial S u

theorem tangentForcingVector_built : Built (tangentForcingDomain S) (tangentForcingVector S) :=
  built_smul ((reciprocalTangent_built S).mono inter_subset_right)
    ((ambientVelocitySpatial_built S).mono fun _ hu ↦ hu.1.1)

/-- The spatial derivative of the force coefficient uses one additional spatial row. -/
def tangentForcingDerivative (u : Path L InputJet) : Path L ℝ³ :=
  fderiv ℝ (tangentForcingVector S) (retainedField 5 u) (shiftedField 5 (by decide) u)

def tangentForcingDerivativeDomain : Set (Path L InputJet) :=
  tangentForcingDomain S ∩ retainedField 5 ⁻¹' tangentForcingDomain S

theorem tangentForcingDerivativeDomain_open : IsOpen (tangentForcingDerivativeDomain S) :=
  (tangentForcingDomain_open S).inter ((tangentForcingDomain_open S).preimage
    (contDiffOn_univ.mp (retainedField_built 5).1).continuous)

theorem tangentForcingDerivativeDomain_translate (a : ℝ) :
    MapsTo (translateCircle a) (tangentForcingDerivativeDomain S) (tangentForcingDerivativeDomain S) := by
  intro u hu
  refine ⟨tangentForcingDomain_translate S a hu.1,?_⟩
  change retainedField 5 (translateCircle a u) ∈ tangentForcingDomain S
  rw [(retainedField_built 5).2 a u (mem_univ _)]
  exact tangentForcingDomain_translate S a hu.2

theorem tangentForcingDerivative_built : Built (tangentForcingDerivativeDomain S) (tangentForcingDerivative S) := by
  have h := tangentForcingVector_built S
  have hmap : MapsTo (retainedField 5) (tangentForcingDerivativeDomain S) (tangentForcingDomain S) := fun _ hu ↦ hu.2
  refine ⟨((h.1.fderiv_of_isOpen (m := ∞) (tangentForcingDomain_open S) (by simp)).comp
    ((retainedField_built 5).1.mono (subset_univ _)) hmap).clm_apply
    ((shiftedField_built 5 (by decide)).1.mono (subset_univ _)),fun a u hu ↦ ?_⟩
  unfold tangentForcingDerivative
  rw [(retainedField_built 5).2 a u (mem_univ _),(shiftedField_built 5 (by decide)).2 a u (mem_univ _)]
  exact fderiv_translate (tangentForcingDomain_open S) h.1
    (fun a z hz ↦ ⟨tangentForcingDomain_translate S a hz,h.2 a z hz⟩) a (hmap hu) _

/-- The integrated force consists of the derivative of the coefficient and the tangent ratio term. -/
def tangentIntegratedVector (u : Path L InputJet) : Path L ℝ³ :=
  tangentForcingDerivative S u + tangentRatio S u • tangentForcingVector S u

theorem tangentIntegratedVector_built : Built (tangentForcingDerivativeDomain S) (tangentIntegratedVector S) :=
  built_add_fields (tangentForcingDerivative_built S) (built_smul
    ((tangentRatio_built S).mono fun _ hu ↦ hu.1.2) ((tangentForcingVector_built S).mono inter_subset_left))

def tangentForceCoefficient (u : Path L InputJet) : Path L EndC :=
  ambientScalarCoefficient S (tangentForcingVector S) u

theorem tangentForceCoefficient_built : Built (tangentForcingDomain S) (tangentForceCoefficient S) := by
  have h : tangentForcingDomain S ⊆ loopFrameDomain S := fun _ hu ↦ hu.1.2
  exact ambientScalarCoefficient_built S h (tangentForcingVector_built S)

def tangentIntegratedCoefficient (u : Path L InputJet) : Path L EndC :=
  ambientScalarCoefficient S (tangentIntegratedVector S) u

theorem tangentIntegratedCoefficient_built : Built (tangentForcingDerivativeDomain S) (tangentIntegratedCoefficient S) := by
  have h : tangentForcingDerivativeDomain S ⊆ loopFrameDomain S := fun _ hu ↦ hu.1.1.2
  exact ambientScalarCoefficient_built S h (tangentIntegratedVector_built S)

/-- The background tangent expressed as the third column in the loop frame. -/
def tangentCorrectionCoefficient (u : Path L InputJet) : Path L EndC :=
  superposition univ (fun p : (Fin 3 → ℝ³) × ℝ³ ↦ columns 0 0 (dotTriple p.1 p.2))
    ((loopFrameRows S u).prodMk (backgroundRow 0 0 u))

theorem tangentCorrectionCoefficient_built : Built (loopFrameDomain S) (tangentCorrectionCoefficient S) :=
  (Built.global (tangentColumn_smooth.comp dotTriple_smooth)).comp
    ((loopFrameRows_built S).pair (backgroundRow_built 0 0)) (mapsTo_univ _ _)

/-- The value and spatial derivative of the six rows needed for the nonlocal coefficients. -/
def remainderInput (u : Path L InputJet) : CoordinateInput L :=
  (retainedField 6 u,shiftedField 6 (by decide) u)

theorem remainderInput_smooth : ContDiff ℝ ∞ (remainderInput (L := L)) :=
  contDiffOn_univ.mp ((retainedField_built 6).1.prodMk (shiftedField_built 6 (by decide)).1)

theorem remainderInput_translate (a : ℝ) (u : Path L InputJet) :
    remainderInput (translateCircle a u) = translateCoordinateInput a (remainderInput u) :=
  Prod.ext ((retainedField_built 6).2 a u (mem_univ _)) ((shiftedField_built 6 (by decide)).2 a u (mem_univ _))

/-- The zero-order part added by the tangential correction to the chart derivative. -/
def constraintRemainder (u p : CoordinateInput L) (X : Mat) : Mat :=
  let D := multiplierMatrix (tangentDensityCoefficient S) p
  let E := multiplierMatrix (tangentRatioCoefficient S) p
  let F := composition (multiplierMatrix (tangentForceCoefficient S) u) X
  let G := composition (multiplierMatrix (tangentIntegratedCoefficient S) u) X
  composition (multiplierMatrix (tangentCorrectionCoefficient S) p) (tangentDefectMatrix L D E F G)

theorem constraintRemainder_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {u p : X → CoordinateInput L} {M : X → Mat}
    (hu : ContDiffOn ℝ ∞ u U) (hp : ContDiffOn ℝ ∞ p U) (hM : ContDiffOn ℝ ∞ M U)
    (huD : MapsTo u U (Prod.fst ⁻¹' tangentForcingDerivativeDomain S))
    (hpD : MapsTo p U (Prod.fst ⁻¹' (tangentDensityDomain S ∩ loopFrameDomain S)))
    (hsmall : ∀ x ∈ U, ‖tangentConstraintCorrection S (p x)‖ < 1) :
    ContDiffOn ℝ ∞ (fun x ↦ constraintRemainder S (u x) (p x) (M x)) U := by
  have hD := (multiplierMatrix_smooth (tangentDensityDomain_open S) (tangentDensityCoefficient_built S)).comp hp
    (fun _ hx ↦ (hpD hx).1)
  have hE := (multiplierMatrix_smooth (tangentDensityDomain_open S) (tangentRatioCoefficient_built S)).comp hp
    (fun _ hx ↦ (hpD hx).1)
  have hF := (multiplierMatrix_smooth (tangentForcingDomain_open S) (tangentForceCoefficient_built S)).comp hu
    (fun _ hx ↦ (huD hx).1)
  have hG := (multiplierMatrix_smooth (tangentForcingDerivativeDomain_open S)
    (tangentIntegratedCoefficient_built S)).comp hu huD
  have hT := (multiplierMatrix_smooth (loopFrameDomain_open S) (tangentCorrectionCoefficient_built S)).comp hp
    (fun _ hx ↦ (hpD hx).2)
  exact composition_smooth hT
    (tangentDefectMatrix_smooth hD hE (composition_smooth hF hM) (composition_smooth hG hM) hsmall)

theorem constraintRemainder_translate (a : ℝ) {u p : CoordinateInput L} {M M' : Mat}
    (hu : u.1 ∈ tangentForcingDerivativeDomain S) (hp : p.1 ∈ tangentDensityDomain S ∩ loopFrameDomain S)
    (hM : IsTranslate L a M M') (hsmall : ‖tangentConstraintCorrection S p‖ < 1) :
    IsTranslate L a (constraintRemainder S u p M)
      (constraintRemainder S (translateCoordinateInput a u) (translateCoordinateInput a p) M') := by
  have hD := multiplierMatrix_translate (tangentDensityDomain_open S) (tangentDensityCoefficient_built S)
    (fun a _ h ↦ tangentDensityDomain_translate S a h) a hp.1
  have hE := multiplierMatrix_translate (tangentDensityDomain_open S) (tangentRatioCoefficient_built S)
    (fun a _ h ↦ tangentDensityDomain_translate S a h) a hp.1
  have hF := multiplierMatrix_translate (tangentForcingDomain_open S) (tangentForceCoefficient_built S)
    (tangentForcingDomain_translate S) a hu.1
  have hG := multiplierMatrix_translate (tangentForcingDerivativeDomain_open S) (tangentIntegratedCoefficient_built S)
    (tangentForcingDerivativeDomain_translate S) a hu
  have hT := multiplierMatrix_translate (loopFrameDomain_open S) (tangentCorrectionCoefficient_built S)
    (fun a _ h ↦ loopFrameDomain_translate S a h) a hp.2
  exact composition_translate hT
    (tangentDefectMatrix_translate hD hE (composition_translate hF hM) (composition_translate hG hM) hsmall)

end GPFilament.Coordinate
