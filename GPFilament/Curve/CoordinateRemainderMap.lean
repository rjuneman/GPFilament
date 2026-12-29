/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateConstraintMaps
public import GPFilament.Curve.CoordinateSymbol

/-! # The bounded part as a smooth function of the linear jets -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Read the constant coefficient from arbitrary continuous linear jets by taking its mean. -/
def linearDelta : Path L LinearJet →L[ℝ] ℝ :=
  ChartPrimitive.mean ∘L graphDelta ∘L stateBackground L

theorem linearDelta_translate (a : ℝ) (u : Path L LinearJet) :
    linearDelta (translateCircle a u) = linearDelta u := by
  have h : graphDelta (stateBackground L (translateCircle a u)) =
      translateCircle a (graphDelta (stateBackground L u)) := rfl
  change ChartPrimitive.mean (graphDelta (stateBackground L (translateCircle a u))) =
    ChartPrimitive.mean (graphDelta (stateBackground L u))
  rw [h,ChartPrimitive.mean_translateCircle]

def remainderDomainBase : Set (Path L LinearJet) :=
  (stateBackground L ⁻¹' localVelocityDomain S) ∩
    (coordinatePathInput ⁻¹' (coordinateDomain S ∩ Prod.fst ⁻¹' tangentDensityDomain S)) ∩
    ((remainderInput ∘ stateBackground L) ⁻¹' (Prod.fst ⁻¹' tangentForcingDerivativeDomain S))

theorem remainderDomainBase_open : IsOpen (remainderDomainBase S) :=
  (((localVelocityDomain_open S).preimage (stateBackground L).continuous).inter
    (((coordinateDomain_open S).inter ((tangentDensityDomain_open S).preimage continuous_fst)).preimage
      coordinatePathInput_smooth.continuous)).inter
    (((tangentForcingDerivativeDomain_open S).preimage continuous_fst).preimage
      (remainderInput_smooth.continuous.comp (stateBackground L).continuous))

/-- The chart speed, transversality, nonlocal chord and tangent inverse conditions are open. -/
def linearRemainderDomain : Set (Path L LinearJet) :=
  {u ∈ remainderDomainBase S | graphSymbolInput S (stateBackground L u) ∈ symbolDomain L ∧
    ‖tangentConstraintCorrection S (coordinatePathInput u)‖ < 1}

theorem linearRemainderDomain_open : IsOpen (linearRemainderDomain S) := by
  have h₀ : IsOpen (remainderDomainBase S) := remainderDomainBase_open S
  have hJ : ContinuousOn (graphSymbolInput S ∘ stateBackground L) (remainderDomainBase S) :=
    ((graphSymbolInput_built S).1.continuousOn).comp (stateBackground L).continuous.continuousOn
      (fun _ hu ↦ hu.1.1.2)
  have hK : ContinuousOn (tangentConstraintCorrection S ∘ coordinatePathInput) (remainderDomainBase S) :=
    (tangentConstraintCorrection_smooth S).continuousOn.comp coordinatePathInput_smooth.continuous.continuousOn
      (fun _ hu ↦ hu.1.2.2)
  have hF := hJ.isOpen_inter_preimage h₀ isOpen_symbolDomain
  have ho := (hK.mono inter_subset_left).norm.isOpen_inter_preimage hF (isOpen_Iio (a := (1 : ℝ)))
  convert ho using 1
  exact Set.ext fun _ ↦ ⟨fun h ↦ ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h ↦ ⟨h.1.1,h.1.2,h.2⟩⟩

theorem tangentConstraintCorrection_translate (a : ℝ) {p : CoordinateInput L}
    (hp : p.1 ∈ tangentDensityDomain S) :
    IsTranslate L a (tangentConstraintCorrection S p)
      (tangentConstraintCorrection S (translateCoordinateInput a p)) := by
  have he (a : ℝ) : MapsTo (translateCircle a) (tangentDensityDomain S) (tangentDensityDomain S) :=
    fun _ hu ↦ tangentDensityDomain_translate S a hu
  have hD := multiplierMatrix_translate (tangentDensityDomain_open S) (tangentDensityCoefficient_built S) he a hp
  have hE := multiplierMatrix_translate (tangentDensityDomain_open S) (tangentRatioCoefficient_built S) he a hp
  have hI : IsTranslate L a (identity : Mat) identity := diagonal_translate _ _ L a
  have hD' := composition_translate hD (tangentMean_translate L a)
  have hC : IsTranslate L a
      (centeredMatrix (multiplierMatrix (tangentDensityCoefficient S) p))
      (centeredMatrix (multiplierMatrix (tangentDensityCoefficient S) (translateCoordinateInput a p))) := by
    intro j k
    change identity j k - composition _ tangentMean j k =
      _ • (identity j k - composition _ tangentMean j k)
    rw [smul_sub]
    exact congrArg₂ (· - ·) (hI j k) (hD' j k)
  exact composition_translate (tangentialPrimitive_translate (L := L) a) (composition_translate hC hE)

theorem linearRemainderDomain_translate (a : ℝ) :
    MapsTo (translateCircle a) (linearRemainderDomain S) (linearRemainderDomain S) := by
  intro u hu
  have hu₀ := hu.1.1.1
  have hp := hu.1.1.2
  have h₆ := hu.1.2
  have hs : stateBackground L (translateCircle a u) = translateCircle a (stateBackground L u) :=
    stateBackground_translate a u
  have h₀ : stateBackground L (translateCircle a u) ∈ localVelocityDomain S := hs ▸ localVelocityDomain_translate S a hu₀
  have hψ := coordinatePathInput_translate a u
  have hp' : coordinatePathInput (translateCircle a u) ∈
      coordinateDomain S ∩ Prod.fst ⁻¹' tangentDensityDomain S := by
    rw [hψ]
    exact ⟨coordinateDomain_translate S a hp.1,tangentDensityDomain_translate S a hp.2⟩
  have h₆' : (remainderInput (stateBackground L (translateCircle a u))).1 ∈ tangentForcingDerivativeDomain S := by
    rw [hs,remainderInput_translate]
    exact tangentForcingDerivativeDomain_translate S a h₆
  refine ⟨⟨⟨h₀,hp'⟩,h₆'⟩,?_⟩
  refine ⟨?_,?_⟩
  · rw [hs,(graphSymbolInput_built S).2 a _ hu₀.2]
    exact translate_mem_symbolDomain a hu.2.1
  · rw [hψ,eq_translate (tangentConstraintCorrection_translate S a hp.2),norm_translate]
    exact hu.2.2

/-- The C6 remainder sampled on the actual graph jet and embedded in the normal block. -/
def fieldRemainderBlock (ℛ : Path L SymbolJet → OpMatrix ℂ²) (u : Path L LinearJet) : Mat :=
  linearDelta u • embedNormalMatrix (ℛ (graphSymbolInput S (stateBackground L u)))

def equationRemainderBlocks (ℛ : Path L SymbolJet → OpMatrix ℂ²) (u : Path L LinearJet) : RemainderBlocks :=
  let p := coordinatePathInput u
  let v := remainderInput (stateBackground L u)
  let lift := multiplierMatrix (coefficientValue S 2) p
  { localNormal := multiplierMatrix (normalMultiplicationCoefficient S) v
    localPrimitive := multiplierMatrix (normalPrimitiveCoefficient S) v
    meanTangentNormal := multiplierMatrix (meanTangentNormalCoefficient S) v
    speedNormal := multiplierMatrix (speedNormalCoefficient S) v
    liftRow := lift
    fieldRemainder := fieldRemainderBlock S ℛ u
    tangentOutput := multiplierMatrix (tangentOutputCoefficient S) v
    constraintCorrection := constraintRemainder S v p (loopLiftMatrix L lift)
    drift := multiplierMatrix (driftCoefficient S) v
    loopCoordinates := toLoop S p
    coordinateRate := timeCoordinateTerm S p (coordinatePathRate u) }

/-- The bounded part of the linear equation, extended to the open domain of continuous jets. -/
def linearRemainder (ℛ : Path L SymbolJet → OpMatrix ℂ²) (u : Path L LinearJet) : Mat :=
  assembleRemainder L (equationRemainderBlocks S ℛ u)

theorem linearRemainder_smooth {ℛ : Path L SymbolJet → OpMatrix ℂ²}
    (hℛ : ContDiffOn ℝ ∞ ℛ (symbolDomain L)) :
    ContDiffOn ℝ ∞ (linearRemainder S ℛ) (linearRemainderDomain S) := by
  let W := linearRemainderDomain S
  let p := coordinatePathInput (L := L)
  let v := remainderInput ∘ stateBackground L
  have hp : ContDiffOn ℝ ∞ p W := coordinatePathInput_smooth.contDiffOn
  have hv : ContDiffOn ℝ ∞ v W := (remainderInput_smooth.comp (stateBackground L).contDiff).contDiffOn
  have hpD : MapsTo p W (coordinateDomain S ∩ Prod.fst ⁻¹' tangentDensityDomain S) := fun _ hu ↦ hu.1.1.2
  have hvD : MapsTo v W (Prod.fst ⁻¹' tangentForcingDerivativeDomain S) := fun _ hu ↦ hu.1.2
  have hvloc : MapsTo v W (Prod.fst ⁻¹' localVelocityDomain S) := fun _ hu ↦ (hvD hu).1.1
  have hvl : MapsTo v W (Prod.fst ⁻¹' loopFrameDomain S) := fun _ hu ↦ (hvloc hu).2
  have hpl : MapsTo p W (Prod.fst ⁻¹' loopFrameDomain S) := fun _ hu ↦ (hpD hu).1.1
  have hJ : ContDiffOn ℝ ∞ (fun u ↦ graphSymbolInput S (stateBackground L u)) W :=
    (graphSymbolInput_built S).1.comp (stateBackground L).contDiff.contDiffOn (fun _ hu ↦ hu.1.1.1.2)
  have hL : ContDiffOn ℝ ∞ (fun u ↦ multiplierMatrix (coefficientValue S 2) (p u)) W :=
    (multiplierMatrix_smooth (loopFrameDomain_open S) (coefficientValue_built S 2)).comp hp hpl
  change ContDiffOn ℝ ∞ (assembleRemainder L ∘ equationRemainderBlocks S ℛ) W
  refine assembleRemainder_smooth
    ((multiplierMatrix_smooth (localVelocityDomain_open S) (normalMultiplicationCoefficient_built S)).comp hv hvloc)
    ((multiplierMatrix_smooth (localVelocityDomain_open S) (normalPrimitiveCoefficient_built S)).comp hv hvloc)
    ((multiplierMatrix_smooth (localVelocityDomain_open S) (meanTangentNormalCoefficient_built S)).comp hv hvloc)
    ((multiplierMatrix_smooth (localVelocityDomain_open S) (speedNormalCoefficient_built S)).comp hv hvloc)
    hL ?_
    ((multiplierMatrix_smooth (localVelocityDomain_open S) (tangentOutputCoefficient_built S)).comp hv hvloc)
    (constraintRemainder_smooth S hv hp (loopLiftMatrix_smooth hL) hvD
      (fun _ hu ↦ ⟨(hpD hu).2,hpl hu⟩) (fun _ hu ↦ hu.2.2))
    ((multiplierMatrix_smooth (loopFrameDomain_open S) (driftCoefficient_built S)).comp hv hvl)
    ((toLoop_smooth S).comp hp fun _ hu ↦ (hpD hu).1)
    (timeCoordinateTerm_smooth S hp coordinatePathRate_smooth.contDiffOn (fun _ hu ↦ (hpD hu).1))
  change ContDiffOn ℝ ∞ (fieldRemainderBlock S ℛ) W
  let D : Path L LinearJet →L[ℝ] ℝ := linearDelta
  exact D.contDiff.contDiffOn.smul (embedNormalMatrixCLM.contDiff.comp_contDiffOn
    (hℛ.comp hJ fun _ hu ↦ hu.2.1))

/-- The off-solution bounded coefficient map is translation equivariant on its domain. -/
theorem linearRemainder_translate {ℛ : Path L SymbolJet → OpMatrix ℂ²}
    (hℛ : ∀ a u, u ∈ symbolDomain L → IsTranslate L a (ℛ u) (ℛ (translateCircle a u)))
    (a : ℝ) {u : Path L LinearJet} (hu : u ∈ linearRemainderDomain S) :
    IsTranslate L a (linearRemainder S ℛ u) (linearRemainder S ℛ (translateCircle a u)) := by
  let p := coordinatePathInput u
  let v := remainderInput (stateBackground L u)
  let p' := coordinatePathInput (translateCircle a u)
  let v' := remainderInput (stateBackground L (translateCircle a u))
  have hp : p ∈ coordinateDomain S ∩ Prod.fst ⁻¹' tangentDensityDomain S := hu.1.1.2
  have hv : v.1 ∈ tangentForcingDerivativeDomain S := hu.1.2
  have hloc : v.1 ∈ localVelocityDomain S := hv.1.1
  have hframe (a : ℝ) : MapsTo (translateCircle a) (loopFrameDomain S) (loopFrameDomain S) :=
    fun _ h ↦ loopFrameDomain_translate S a h
  have hp' : p' = translateCoordinateInput a p := coordinatePathInput_translate a u
  have hv' : v' = translateCoordinateInput a v := by
    change remainderInput (stateBackground L (translateCircle a u)) = _
    rw [stateBackground_translate,remainderInput_translate]
  have hMul {A : Path L InputJet → Path L (ℂ³ →L[ℂ] ℂ³)} (hA : Built (localVelocityDomain S) A) :
      IsTranslate L a (multiplierMatrix A v) (multiplierMatrix A v') := by
    rw [hv']
    exact multiplierMatrix_translate (localVelocityDomain_open S) hA (localVelocityDomain_translate S) a hloc
  have hl : IsTranslate L a (multiplierMatrix (coefficientValue S 2) p) (multiplierMatrix (coefficientValue S 2) p') := by
    rw [hp']
    exact multiplierMatrix_translate (loopFrameDomain_open S) (coefficientValue_built S 2) hframe a hp.1.1
  have hdr : IsTranslate L a (multiplierMatrix (driftCoefficient S) v) (multiplierMatrix (driftCoefficient S) v') := by
    rw [hv']
    exact multiplierMatrix_translate (loopFrameDomain_open S) (driftCoefficient_built S) hframe a hloc.2
  have hcons : IsTranslate L a
      (constraintRemainder S v p (loopLiftMatrix L (multiplierMatrix (coefficientValue S 2) p)))
      (constraintRemainder S v' p' (loopLiftMatrix L (multiplierMatrix (coefficientValue S 2) p'))) := by
    rw [hp'] at hl
    rw [hv',hp']
    exact constraintRemainder_translate S a hv ⟨hp.2,hp.1.1⟩ (loopLiftMatrix_translate hl) hu.2.2
  have hfield : IsTranslate L a (fieldRemainderBlock S ℛ u) (fieldRemainderBlock S ℛ (translateCircle a u)) := by
    have h := embedNormalMatrix_translate (hℛ a _ hu.2.1)
    have he : graphSymbolInput S (stateBackground L (translateCircle a u)) =
        translateCircle a (graphSymbolInput S (stateBackground L u)) := by
      rw [stateBackground_translate,(graphSymbolInput_built S).2 a _ hu.1.1.1.2]
    unfold fieldRemainderBlock
    rw [linearDelta_translate,he]
    let c := linearDelta u
    let τ : Mat →L[ℝ] Mat := translateCLM L a
    have h' : c • embedNormalMatrix (ℛ (translateCircle a (graphSymbolInput S (stateBackground L u)))) =
        τ (c • embedNormalMatrix (ℛ (graphSymbolInput S (stateBackground L u)))) := by
      rw [map_smul]
      exact congrArg (c • ·) (eq_translate h)
    rw [h']
    exact isTranslate_translate _ _ _
  have hloop : IsTranslate L a (toLoop S p) (toLoop S p') := by
    rw [hp']
    exact toLoop_translate S a hp.1
  have hrate : IsTranslate L a (timeCoordinateTerm S p (coordinatePathRate u))
      (timeCoordinateTerm S p' (coordinatePathRate (translateCircle a u))) := by
    rw [hp',coordinatePathRate_translate]
    exact timeCoordinateTerm_translate S a hp.1 _
  exact assembleRemainder_translate (hMul (normalMultiplicationCoefficient_built S))
    (hMul (normalPrimitiveCoefficient_built S)) (hMul (meanTangentNormalCoefficient_built S))
    (hMul (speedNormalCoefficient_built S)) hl hfield (hMul (tangentOutputCoefficient_built S))
    hcons hdr hloop hrate

end GPFilament.Coordinate
