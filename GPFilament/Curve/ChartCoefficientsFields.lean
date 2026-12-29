/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocalAction
public import GPFilament.Curve.CoordinateRemainderReserve
public import GPFilament.Curve.NormalKernelAction

/-! # The transport and logarithmic coefficient fields of the chart system -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.ChartCoefficients

open Coordinate FieldChart FieldRecovery FieldMaps
open NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "End₂" => (ℂ² →L[ℂ] ℂ²)
local notation "End₃" => (ℂ³ →L[ℂ] ℂ³)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Embed a complex normal operator as the normal block of a three-component operator. -/
def normalBlock : End₂ →L[ℂ] End₃ :=
  (ContinuousLinearMap.compL ℂ ℂ³ ℂ² ℂ³).flip normalProj ∘L
    ContinuousLinearMap.compL ℂ ℂ² ℂ² ℂ³ normalIncl

/-- Multiply only the normal components by a complex scalar. -/
def normalScalar : ℂ →L[ℂ] End₃ :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (normalIncl ∘L normalProj)

def transportPoint (L : ℝ) (p : ℝ × ℝ × ℝ × ℝ) : End₃ :=
  normalScalar ((p.1 - p.2.1 * p.2.2.1) / (L * p.2.2.2) : ℝ)

theorem transportPoint_smooth :
    ContDiffOn ℝ ∞ (transportPoint L) {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.2} := by
  let D : Set (ℝ × ℝ × ℝ × ℝ) := {p | 0 < p.2.2.2}
  have hnum : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1 - p.2.1 * p.2.2.1) :=
    contDiff_fst.sub (contDiff_snd.fst.mul contDiff_snd.snd.fst)
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ ↦ L * p.2.2.2) :=
    contDiff_const.mul contDiff_snd.snd.snd
  have hq : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.1 - p.2.1 * p.2.2.1) / (L * p.2.2.2)) D :=
    hnum.contDiffOn.div hden.contDiffOn fun p hp ↦
      mul_ne_zero (Fact.out : 0 < L).ne' (show 0 < p.2.2.2 from hp).ne'
  exact ((normalScalar.restrictScalars ℝ).contDiff.comp Complex.ofRealCLM.contDiff).comp_contDiffOn hq

/-- Read the tangential component of the finite-part field before its normal projection. -/
def tangentialFinitePart (u : Path L InputJet) : Path L ℝ :=
  innerField (Coordinate.finitePart L (jets S u)) (graphTangent S u)

theorem tangentialFinitePart_built : Built (ready S) (tangentialFinitePart S) := by
  have hJ : Built (ready S) (jets S) := (jets_built S).mono fun _ h ↦ h.1
  have hN : Built (ready S) (fun u ↦ Coordinate.finitePart L (jets S u)) :=
    (show Built (fieldDomain L) (Coordinate.finitePart L) from
      ⟨finitePart_smooth,fun a u hu ↦ (finitePart_translate a u hu).2⟩).comp hJ fun _ h ↦ h.2
  exact innerField_built hN ((graphTangent_built S).mono fun _ h ↦ h.1)

def transportInput (u : Path L InputJet) : Path L (ℝ × ℝ × ℝ × ℝ) :=
  (tangentVelocityField S u).prodMk ((graphDelta u).prodMk
    ((tangentialFinitePart S u).prodMk (graphSpeedField S u)))

def transportField (u : Path L InputJet) : Path L End₃ :=
  superposition {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.2} (transportPoint L) (transportInput S u)

theorem transportField_built : Built (ready S) (transportField S) := by
  let D : Set (ℝ × ℝ × ℝ × ℝ) := {p | 0 < p.2.2.2}
  have ho : IsOpen D := isOpen_lt continuous_const continuous_snd.snd.snd
  have hspeed : Built (ready S) (graphSpeedField S) := (graphSpeedField_built S).mono fun _ h ↦ h.1
  have hB := (tangentVelocityField_built S).pair
    (graphDelta_built.pair ((tangentialFinitePart_built S).pair hspeed))
  exact (Built.pointwise ho transportPoint_smooth).comp hB (fun _ hu _ ↦ hu.1.2.1)

theorem curvatureLog_smooth : ContDiff ℝ ∞ curvatureLog := by
  rw [← funext KernelFamily.complexLogCoefficient]
  have h₁ : ContDiff ℝ ∞ (fun k : ℝ² ↦ (innerSL ℝ k).smulRight (rotR k)) :=
    ((StrongDual.smulRightL ℝ ℝ² ℝ²).contDiff.comp
      (innerSL ℝ : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ).contDiff).clm_apply rotR.contDiff
  have hn : ContDiff ℝ ∞ (fun k : ℝ² ↦ ‖k‖ ^ 2) := contDiff_norm_sq ℝ
  have h₂ : ContDiff ℝ ∞ (fun k : ℝ² ↦ (3/8 * ‖k‖ ^ 2 : ℝ) • rotR) :=
    (contDiff_const.mul hn).smul contDiff_const
  exact complexEnd.contDiff.comp (((h₁.const_smul (1/4 : ℝ)).sub h₂).const_smul (2 : ℝ))

def logarithmicField (u : Path L InputJet) : Path L End₃ :=
  superposition univ (normalBlock ∘ curvatureLog) (loopCurvature S u)

theorem logarithmicField_built : Built (loopFrameDomain S) (logarithmicField S) :=
  (Built.global ((normalBlock.restrictScalars ℝ).contDiff.comp curvatureLog_smooth)).comp
    (loopCurvature_built S) (mapsTo_univ _ _)

/-- C5 recovers the Fourier row from a retained physical jet and its spatial derivative. -/
theorem retainedMultiplier_entries {D : Set (Path L InputJet)} (hD : IsOpen D)
    {G : Path L InputJet → Path L End₃} (hG : Built D G)
    (htr : ∀ a, MapsTo (translateCircle a) D D)
    {a δ 𝔠 β : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : IsSmoothPeriodic L f) {m : ℕ} (hm : m < 9)
    (hu : retainedField m (input L b f β δ 𝔠) ∈ D)
    {C : ℝ → End₃} (he : ∀ s : ℝ, G (retainedField m (input L b f β δ 𝔠)) (s : AddCircle L) = C s)
    (j k : ℤ) :
    multiplierMatrix G (retainedField m (input L b f β δ 𝔠),shiftedField m hm (input L b f β δ 𝔠)) j k =
      AddCircle.fourierCoeff (toCircle L C) j := by
  obtain ⟨hp,hp₀,hp₁⟩ := retainedField_actual (β := β) (δ := δ) (𝔠 := 𝔠) hb hf m hm
  let p (s : ℝ) := truncateFieldRows m (stateJet f β s,backgroundJet b δ 𝔠 s)
  have hE : TranslationEquivariant D G := fun a u hu ↦ ⟨htr a hu,hG.2 a u hu⟩
  have hpD : toCircle L p ∈ D := hp₀ ▸ hu
  have hC (s : ℝ) : G (toCircle L p) (s : AddCircle L) = C s := by
    change G (toCircle L (fun x ↦ truncateFieldRows m (stateJet f β x,backgroundJet b δ 𝔠 x)))
      (s : AddCircle L) = C s
    rw [← hp₀]
    exact he s
  have hs : IsSmoothPeriodic L C := by
    rw [← funext hC]
    exact smooth_periodic_evaluation hG.1 hE hp hpD
  rw [multiplierMatrix,hp₀,hp₁,coefficientJet_actual hD hG.1 hE hp hpD hC]
  exact ((OpMatrix.exists_multiplication (L := L) (F := ℂ³)).choose_spec.2
    (hs.smooth.of_le (by simp)) hs.periodic).1 j k

end GPFilament.ChartCoefficients
