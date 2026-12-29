/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateDefectMatrix
public import GPFilament.Curve.CoordinateDomain
public import GPFilament.Curve.CoordinateVelocity

/-! # The tangent coefficients and their closed reserve -/

@[expose] public noncomputable section

open Function Set Metric
open scoped ContDiff InnerProductSpace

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

/-- Read one vector directly from the background jet. -/
def backgroundRow (i : Fin 11) (j : Fin 6) : Path L InputJet →L[ℝ] Path L ℝ³ :=
  let e : (Fin 11 → Fin 6 → ℝ³) →L[ℝ] (Fin 6 → ℝ³) := ContinuousLinearMap.proj i
  let p : (Fin 6 → ℝ³) →L[ℝ] ℝ³ := ContinuousLinearMap.proj j
  let q : BackgroundJet →L[ℝ] (Fin 11 → Fin 6 → ℝ³) := ContinuousLinearMap.fst ℝ _ _
  ContinuousLinearMap.compLeftContinuous ℝ _ (p ∘L e ∘L q ∘L ContinuousLinearMap.snd ℝ StateJet BackgroundJet)

theorem backgroundRow_built {U : Set (Path L InputJet)} (i : Fin 11) (j : Fin 6) :
    Built U (backgroundRow i j) := by
  let e : Path L InputJet →L[ℝ] Path L ℝ³ := backgroundRow i j
  exact ⟨e.contDiff.contDiffOn,fun _ _ _ ↦ rfl⟩

/-- Take the pointwise scalar product of two fields on the circle. -/
def innerField (p q : Path L ℝ³) : Path L ℝ :=
  superposition univ (fun z : ℝ³ × ℝ³ ↦ ⟪z.1,z.2⟫_ℝ) (p.prodMk q)

omit [Fact (0 < L)] in
theorem innerField_apply (p q : Path L ℝ³) (x : AddCircle L) : innerField p q x = ⟪p x,q x⟫_ℝ :=
  superposition_apply (continuous_fst.inner continuous_snd).continuousOn (fun _ ↦ mem_univ _) _

theorem innerField_built {U : Set (Path L InputJet)} {A B : Path L InputJet → Path L ℝ³}
    (hA : Built U A) (hB : Built U B) : Built U (fun u ↦ innerField (A u) (B u)) :=
  (Built.global (contDiff_fst.inner ℝ contDiff_snd)).comp (hA.pair hB) (mapsTo_univ _ _)

def tangentConstraintA (u : Path L InputJet) : Path L ℝ :=
  innerField (graphRows S 0 (by decide) u) (backgroundRow 0 0 u)

def tangentConstraintB (u : Path L InputJet) : Path L ℝ :=
  innerField (graphRows S 0 (by decide) u) (backgroundRow 1 0 u)

theorem tangentConstraintA_built : Built (chartReady S) (tangentConstraintA S) :=
  innerField_built (graphRows_built S 0 (by decide)) (backgroundRow_built 0 0)

theorem tangentConstraintB_built : Built (chartReady S) (tangentConstraintB S) :=
  innerField_built (graphRows_built S 0 (by decide)) (backgroundRow_built 1 0)

def tangentRatioDomain : Set (Path L InputJet) :=
  {u ∈ chartReady S | ∀ x, 0 < tangentConstraintA S u x}

theorem tangentRatioDomain_open : IsOpen (tangentRatioDomain S) :=
  (tangentConstraintA_built S).1.continuousOn.isOpen_inter_preimage (chartReady_open S)
    (isOpen_forall_mem (isOpen_Ioi (a := (0 : ℝ))))

theorem tangentRatioDomain_translate (a : ℝ) {u : Path L InputJet} (hu : u ∈ tangentRatioDomain S) :
    translateCircle a u ∈ tangentRatioDomain S := by
  refine ⟨chartReady_translate S a hu.1,fun x ↦ ?_⟩
  rw [(tangentConstraintA_built S).2 a u hu.1,translateCircle_apply]
  exact hu.2 _

def reciprocalTangent (u : Path L InputJet) : Path L ℝ :=
  superposition (Ioi 0) Inv.inv (tangentConstraintA S u)

theorem reciprocalTangent_built : Built (tangentRatioDomain S) (reciprocalTangent S) :=
  (Built.pointwise isOpen_Ioi (contDiff_id.contDiffOn.inv fun _ hx ↦ hx.ne')).comp
    ((tangentConstraintA_built S).mono fun _ hu ↦ hu.1) fun _ hu ↦ hu.2

def tangentRatio (u : Path L InputJet) : Path L ℝ := tangentConstraintB S u * reciprocalTangent S u

theorem tangentRatio_built : Built (tangentRatioDomain S) (tangentRatio S) := by
  exact built_smul ((tangentConstraintB_built S).mono fun _ hu ↦ hu.1) (reciprocalTangent_built S)

def tangentDensityDomain : Set (Path L InputJet) :=
  {u ∈ tangentRatioDomain S | ChartPrimitive.mean (reciprocalTangent S u) ≠ 0}

theorem tangentDensityDomain_open : IsOpen (tangentDensityDomain S) :=
  (ChartPrimitive.mean.continuous.comp_continuousOn (reciprocalTangent_built S).1.continuousOn).isOpen_inter_preimage
    (tangentRatioDomain_open S) (isOpen_ne_fun continuous_id continuous_const)

theorem tangentDensityDomain_translate (a : ℝ) {u : Path L InputJet} (hu : u ∈ tangentDensityDomain S) :
    translateCircle a u ∈ tangentDensityDomain S := by
  refine ⟨tangentRatioDomain_translate S a hu.1,?_⟩
  change ChartPrimitive.mean (reciprocalTangent S (translateCircle a u)) ≠ 0
  rw [(reciprocalTangent_built S).2 a u hu.1,ChartPrimitive.mean_translateCircle]
  exact hu.2

def tangentDensity (u : Path L InputJet) : Path L ℝ :=
  (ChartPrimitive.mean (reciprocalTangent S u))⁻¹ • reciprocalTangent S u

theorem tangentDensity_built : Built (tangentDensityDomain S) (tangentDensity S) := by
  have h := (reciprocalTangent_built S).mono (V := tangentDensityDomain S) fun _ hu ↦ hu.1
  let M : Path L ℝ →L[ℝ] ℝ := ChartPrimitive.mean
  have hm : ContDiffOn ℝ ∞ (fun u ↦ ChartPrimitive.mean (reciprocalTangent S u)) (tangentDensityDomain S) :=
    M.contDiff.comp_contDiffOn h.1
  refine ⟨(hm.inv fun _ hu ↦ hu.2).smul h.1,fun a u hu ↦ ?_⟩
  rw [tangentDensity,h.2 a u hu,ChartPrimitive.mean_translateCircle]
  rfl

def tangentRatioCoefficient (u : Path L InputJet) : Path L EndC :=
  superposition univ scalarTangential (tangentRatio S u)

def tangentDensityCoefficient (u : Path L InputJet) : Path L EndC :=
  superposition univ scalarTangential (tangentDensity S u)

theorem tangentRatioCoefficient_built : Built (tangentDensityDomain S) (tangentRatioCoefficient S) :=
  (Built.global scalarTangential_smooth).comp ((tangentRatio_built S).mono fun _ hu ↦ hu.1) (mapsTo_univ _ _)

theorem tangentDensityCoefficient_built : Built (tangentDensityDomain S) (tangentDensityCoefficient S) :=
  (Built.global scalarTangential_smooth).comp (tangentDensity_built S) (mapsTo_univ _ _)

/-- Form the bounded operator of a multiplier whose spatial derivative is read from the jet. -/
def multiplierMatrix (G : Path L InputJet → Path L EndC) (p : CoordinateInput L) : Mat :=
  multiplication L (coefficientJet G p.1 p.2)

theorem multiplierMatrix_smooth {U : Set (Path L InputJet)} (hU : IsOpen U)
    {G : Path L InputJet → Path L EndC} (hG : Built U G) :
    ContDiffOn ℝ ∞ (multiplierMatrix G) (Prod.fst ⁻¹' U) := by
  let A : Path L (EndC × EndC) →L[ℝ] Mat := multiplication L
  exact A.contDiff.comp_contDiffOn
    (coefficientJet_smooth hU hG.1 contDiff_fst.contDiffOn contDiff_snd.contDiffOn (mapsTo_preimage _ _))

theorem multiplierMatrix_translate {U : Set (Path L InputJet)} (hU : IsOpen U)
    {G : Path L InputJet → Path L EndC} (hG : Built U G) (he : ∀ a, MapsTo (translateCircle a) U U)
    (a : ℝ) {p : CoordinateInput L} (hp : p.1 ∈ U) :
    IsTranslate L a (multiplierMatrix G p) (multiplierMatrix G (translateCoordinateInput a p)) := by
  unfold multiplierMatrix translateCoordinateInput
  rw [coefficientJet_translate hU hG.1 (fun a z hz ↦ ⟨he a hz,hG.2 a z hz⟩) a hp p.2]
  exact multiplication_translate _ _

def tangentConstraintCorrection (p : CoordinateInput L) : Mat :=
  tangentConstraintMatrix L (multiplierMatrix (tangentDensityCoefficient S) p)
    (multiplierMatrix (tangentRatioCoefficient S) p)

theorem tangentConstraintCorrection_smooth :
    ContDiffOn ℝ ∞ (tangentConstraintCorrection S) (Prod.fst ⁻¹' tangentDensityDomain S) := by
  have h₁ := multiplierMatrix_smooth (tangentDensityDomain_open S) (tangentDensityCoefficient_built S)
  have h₂ := multiplierMatrix_smooth (tangentDensityDomain_open S) (tangentRatioCoefficient_built S)
  unfold tangentConstraintCorrection tangentConstraintMatrix centeredMatrix
  exact composition_smooth contDiffOn_const
    (composition_smooth (contDiffOn_const.sub (composition_smooth h₁ contDiffOn_const)) h₂)

end GPFilament.Coordinate
