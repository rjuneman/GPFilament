/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocalCoefficients

/-! # Smooth maps of the local graph coefficients -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

def graphDelta : Path L InputJet →L[ℝ] Path L ℝ :=
  let e : InputJet →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L
    ContinuousLinearMap.snd ℝ (Fin 11 → Fin 6 → ℝ³) (ℝ × ℝ) ∘L
      ContinuousLinearMap.snd ℝ StateJet BackgroundJet
  ContinuousLinearMap.compLeftContinuous ℝ _ e

def graphCoreConstant : Path L InputJet →L[ℝ] Path L ℝ :=
  let e : InputJet →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L
    ContinuousLinearMap.snd ℝ (Fin 11 → Fin 6 → ℝ³) (ℝ × ℝ) ∘L
      ContinuousLinearMap.snd ℝ StateJet BackgroundJet
  ContinuousLinearMap.compLeftContinuous ℝ _ e

theorem graphDelta_built {U : Set (Path L InputJet)} : Built U (graphDelta (L := L)) := by
  let e : Path L InputJet →L[ℝ] Path L ℝ := graphDelta
  exact ⟨e.contDiff.contDiffOn,fun _ _ _ ↦ rfl⟩

theorem graphCoreConstant_built {U : Set (Path L InputJet)} : Built U (graphCoreConstant (L := L)) := by
  let e : Path L InputJet →L[ℝ] Path L ℝ := graphCoreConstant
  exact ⟨e.contDiff.contDiffOn,fun _ _ _ ↦ rfl⟩

def binormalFactorAt (p : ℝ × ℝ × ℝ) : ℝ := 1 + p.1 * (Real.log (L*p.2.1) + p.2.2)

/-- The local binormal coefficient is smooth at positive speed. -/
theorem binormalFactorAt_smooth :
    ContDiffOn ℝ ∞ (binormalFactorAt (L := L)) {p : ℝ × ℝ × ℝ | 0 < p.2.1} := by
  let D : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1}
  have hlog : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ Real.log (L*p.2.1)) D :=
    ((contDiff_const.mul contDiff_snd.fst).contDiffOn).log fun p hp ↦
      mul_ne_zero (Fact.out : 0 < L).ne' (show 0 < p.2.1 from hp).ne'
  exact contDiffOn_const.add (contDiff_fst.contDiffOn.mul (hlog.add contDiff_snd.snd.contDiffOn))

def binormalFactor (u : Path L InputJet) : Path L ℝ :=
  superposition {p : ℝ × ℝ × ℝ | 0 < p.2.1} (binormalFactorAt (L := L))
    ((graphDelta u).prodMk ((graphSpeedField S u).prodMk (graphCoreConstant u)))

theorem binormalFactor_built : Built (chartReady S) (binormalFactor S) := by
  let D : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1}
  have ho : IsOpen D := isOpen_lt continuous_const continuous_snd.fst
  refine (Built.pointwise ho binormalFactorAt_smooth).comp (graphDelta_built.pair
    ((graphSpeedField_built S).pair graphCoreConstant_built)) fun u hu x ↦ ?_
  exact hu.2.1

abbrev LocalNormalPoint := (Fin 4 → ℝ) × (ℝ² × ℝ²)

theorem complexNormal_smooth : ContDiff ℝ ∞ (fun y : ℝ² ↦ complexTriple y 0) := by
  let E := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℂ)).symm.toContinuousLinearEquiv
  refine E.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff
  · exact Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).contDiff
  · exact contDiff_const

def localNormalDomain : Set LocalNormalPoint := {p | 0 < p.1 3}

theorem localNormalDomain_open : IsOpen localNormalDomain :=
  isOpen_lt continuous_const ((continuous_apply 3).comp continuous_fst)

theorem localNormalAt_smooth : ContDiffOn ℝ ∞
    (fun p : LocalNormalPoint ↦ localNormalAt (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2.1) localNormalDomain := by
  let c (i : Fin 4) (p : LocalNormalPoint) := p.1 i
  let k (p : LocalNormalPoint) : ℝ² := p.2.1
  let m (p : LocalNormalPoint) := c 2 p * c 1 p / c 3 p
  let v (i : Fin 2) : ℝ² := rotR (EuclideanSpace.single i 1)
  let col (i : Fin 2) (p : LocalNormalPoint) : ℝ² :=
    (c 0 p * k p i) • rotR (k p) + m p • v i
  have hc (i : Fin 4) : ContDiff ℝ ∞ (c i) := (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i).comp contDiff_fst
  have hk : ContDiff ℝ ∞ k := contDiff_snd.fst
  have hm : ContDiffOn ℝ ∞ m localNormalDomain :=
    ((hc 2).mul (hc 1)).contDiffOn.div (hc 3).contDiffOn
      fun p hp ↦ (show 0 < c 3 p from hp).ne'
  have hr : ContDiff ℝ ∞ (rotR ∘ k) := rotR.contDiff.comp hk
  have hd (i : Fin 2) : ContDiffOn ℝ ∞ (col i) localNormalDomain := by
    let P : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    have h₁ : ContDiff ℝ ∞ (fun p ↦ c 0 p * P (k p)) := (hc 0).mul (P.contDiff.comp hk)
    have h₂ : ContDiffOn ℝ ∞ (fun p ↦ m p • v i) localNormalDomain := hm.smul contDiffOn_const
    exact (h₁.smul hr).contDiffOn.add h₂
  let H : LocalNormalPoint → ℂ³ × ℂ³ × ℂ³ :=
    fun p ↦ (complexTriple (col 0 p) 0,complexTriple (col 1 p) 0,0)
  have hH : ContDiffOn ℝ ∞ H localNormalDomain :=
    (complexNormal_smooth.comp_contDiffOn (hd 0)).prodMk
      ((complexNormal_smooth.comp_contDiffOn (hd 1)).prodMk contDiffOn_const)
  refine (columns_smooth.comp_contDiffOn hH).congr ?_
  intro p _
  rfl

theorem localPrimitiveAt_smooth : ContDiffOn ℝ ∞
    (fun p : LocalNormalPoint ↦ localPrimitiveAt (p.1 0) (p.1 2) (p.1 3) p.2.1 p.2.2) localNormalDomain := by
  let c (i : Fin 4) (p : LocalNormalPoint) := p.1 i
  let k (p : LocalNormalPoint) : ℝ² := p.2.1
  let dk (p : LocalNormalPoint) : ℝ² := p.2.2
  let m (p : LocalNormalPoint) := c 0 p / c 3 p
  let col (p : LocalNormalPoint) := m p • rotR (dk p) + c 2 p • k p
  have hc (i : Fin 4) : ContDiff ℝ ∞ (c i) := (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i).comp contDiff_fst
  have hm : ContDiffOn ℝ ∞ m localNormalDomain :=
    (hc 0).contDiffOn.div (hc 3).contDiffOn fun p hp ↦ (show 0 < c 3 p from hp).ne'
  have hd : ContDiff ℝ ∞ (rotR ∘ dk) := rotR.contDiff.comp contDiff_snd.snd
  have hk : ContDiff ℝ ∞ k := contDiff_snd.fst
  have hcol : ContDiffOn ℝ ∞ col localNormalDomain :=
    (hm.smul hd.contDiffOn).add ((hc 2).smul hk).contDiffOn
  let H : LocalNormalPoint → ℂ³ × ℂ³ × ℂ³ := fun p ↦ (0,0,complexTriple (col p) 0)
  have hH : ContDiffOn ℝ ∞ H localNormalDomain :=
    contDiffOn_const.prodMk (contDiffOn_const.prodMk (complexNormal_smooth.comp_contDiffOn hcol))
  refine (columns_smooth.comp_contDiffOn hH).congr ?_
  intro p _
  rfl

def normalCoefficientInput (u : Path L InputJet) : Path L LocalNormalPoint :=
  (fieldsPi (fun i : Fin 4 ↦
    ![binormalFactor S,graphConnection S,tangentVelocityField S,graphSpeedField S] i u)).prodMk
    ((loopCurvature S u).prodMk (curvatureCovariant S u))

theorem normalCoefficientInput_built : Built (localVelocityDomain S) (normalCoefficientInput S) := by
  have h (i : Fin 4) : Built (localVelocityDomain S)
      (![binormalFactor S,graphConnection S,tangentVelocityField S,graphSpeedField S] i) := by
    fin_cases i
    · exact (binormalFactor_built S).mono fun _ hz ↦ hz.1.1
    · exact (graphConnection_built S).mono inter_subset_right
    · exact (tangentVelocityField_built S).mono inter_subset_left
    · exact (graphSpeedField_built S).mono fun _ hz ↦ hz.1.1
  exact (built_fieldsPi h).pair
    (((loopCurvature_built S).mono inter_subset_right).pair ((curvatureCovariant_built S).mono inter_subset_right))

theorem normalCoefficientInput_mem {u : Path L InputJet} (hu : u ∈ localVelocityDomain S) (x : AddCircle L) :
    normalCoefficientInput S u x ∈ localNormalDomain := hu.1.1.2.1

def normalMultiplicationCoefficient (u : Path L InputJet) : Path L EndC :=
  superposition localNormalDomain (fun p ↦ localNormalAt (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2.1)
    (normalCoefficientInput S u)

theorem normalMultiplicationCoefficient_built : Built (localVelocityDomain S) (normalMultiplicationCoefficient S) :=
  (Built.pointwise localNormalDomain_open localNormalAt_smooth).comp (normalCoefficientInput_built S)
    fun _ hu ↦ normalCoefficientInput_mem S hu

def normalPrimitiveCoefficient (u : Path L InputJet) : Path L EndC :=
  superposition localNormalDomain (fun p ↦ localPrimitiveAt (p.1 0) (p.1 2) (p.1 3) p.2.1 p.2.2)
    (normalCoefficientInput S u)

theorem normalPrimitiveCoefficient_built : Built (localVelocityDomain S) (normalPrimitiveCoefficient S) :=
  (Built.pointwise localNormalDomain_open localPrimitiveAt_smooth).comp (normalCoefficientInput_built S)
    fun _ hu ↦ normalCoefficientInput_mem S hu

end GPFilament.Coordinate
