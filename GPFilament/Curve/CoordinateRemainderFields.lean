/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocalMaps

/-! # The finite-rank and background coefficients of the bounded remainder -/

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

theorem built_add_fields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (Path L InputJet)} {f g : Path L InputJet → Path L E} (hf : Built U f) (hg : Built U g) :
    Built U (fun u ↦ f u + g u) := by
  refine ⟨hf.1.add hg.1,fun a u hu ↦ ?_⟩
  dsimp only
  rw [hf.2 a u hu,hg.2 a u hu]
  rfl

theorem tangentColumn_smooth : ContDiff ℝ ∞ (fun w : ℂ³ ↦ columns 0 0 w) := by
  have h : ContDiff ℝ ∞ (fun w : ℂ³ ↦ ((0,0,w) : ℂ³ × ℂ³ × ℂ³)) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have h' : ContDiffOn ℝ ∞ ((fun p : ℂ³ × ℂ³ × ℂ³ ↦ columns p.1 p.2.1 p.2.2) ∘
      (fun w : ℂ³ ↦ ((0,0,w) : ℂ³ × ℂ³ × ℂ³))) univ := (columns_smooth.comp h).contDiffOn
  apply contDiffOn_univ.mp
  refine h'.congr ?_
  intro w _
  rfl

def speedNormalCoefficient (u : Path L InputJet) : Path L EndC :=
  superposition {p : ℝ × ℝ × ℝ² | 0 < p.2.1} (fun p ↦ speedNormalAt p.1 p.2.1 p.2.2)
    ((graphDelta u).prodMk ((graphSpeedField S u).prodMk (loopCurvature S u)))

theorem speedNormalCoefficient_built : Built (localVelocityDomain S) (speedNormalCoefficient S) := by
  let D : Set (ℝ × ℝ × ℝ²) := {p | 0 < p.2.1}
  have ho : IsOpen D := isOpen_lt continuous_const continuous_snd.fst
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ² ↦ speedNormalAt p.1 p.2.1 p.2.2) D := by
    have hdiv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ² ↦ p.1 / p.2.1) D :=
      contDiff_fst.contDiffOn.div contDiff_snd.fst.contDiffOn fun p hp ↦ (show 0 < p.2.1 from hp).ne'
    have hcol : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ² ↦ complexTriple ((p.1 / p.2.1) • rotR p.2.2) 0) D :=
      complexNormal_smooth.comp_contDiffOn (hdiv.smul (rotR.contDiff.comp contDiff_snd.snd).contDiffOn)
    exact tangentColumn_smooth.comp_contDiffOn hcol
  have hspeed : Built (localVelocityDomain S) (graphSpeedField S) :=
    (graphSpeedField_built S).mono fun _ hu ↦ hu.1.1
  exact (Built.pointwise ho hs).comp (graphDelta_built.pair
    (hspeed.pair ((loopCurvature_built S).mono inter_subset_right)))
    (fun _ hu _ ↦ hu.1.1.2.1)

def meanTangentNormalCoefficient (u : Path L InputJet) : Path L EndC :=
  superposition {p : ℝ × ℝ² | 0 < p.1} (fun p ↦ meanTangentNormalAt p.1 p.2)
    ((graphSpeedField S u).prodMk (graphNormalRead S (ambientVelocitySpatial S) u))

theorem meanTangentNormalCoefficient_built : Built (localVelocityDomain S) (meanTangentNormalCoefficient S) := by
  let D : Set (ℝ × ℝ²) := {p | 0 < p.1}
  have ho : IsOpen D := isOpen_lt continuous_const continuous_fst
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ meanTangentNormalAt p.1 p.2) D := by
    have hinv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ p.1⁻¹) D :=
      contDiff_fst.contDiffOn.inv fun p hp ↦ (show 0 < p.1 from hp).ne'
    exact tangentColumn_smooth.comp_contDiffOn
      (complexNormal_smooth.comp_contDiffOn (hinv.smul contDiff_snd.contDiffOn))
  have hspeed : Built (localVelocityDomain S) (graphSpeedField S) :=
    (graphSpeedField_built S).mono fun _ hu ↦ hu.1.1
  exact (Built.pointwise ho hs).comp (hspeed.pair
    (graphNormalRead_built S inter_subset_right ((ambientVelocitySpatial_built S).mono inter_subset_left)))
    (fun _ hu _ ↦ hu.1.1.2.1)

def tangentOutputCoefficient (u : Path L InputJet) : Path L EndC :=
  ambientScalarCoefficient S (fun u ↦ (S.speed (read L u))⁻¹ • ambientVelocitySpatial S u) u

theorem tangentOutputCoefficient_built : Built (localVelocityDomain S) (tangentOutputCoefficient S) := by
  have h : ContDiffOn ℝ ∞ (fun u : Path L InputJet ↦ S.speed (read L u)) (localVelocityDomain S) :=
    S.speed_smooth.comp (read_smooth L).contDiffOn (fun _ hu ↦ hu.1.1.1)
  have hi := h.inv (fun _ hu ↦ hu.1.1.2.1.ne')
  have hv := (ambientVelocitySpatial_built S).mono (V := localVelocityDomain S) inter_subset_left
  refine ambientScalarCoefficient_built S inter_subset_right ⟨hi.smul hv.1,fun a u hu ↦ ?_⟩
  dsimp only
  rw [read_translate,S.speed_translate a _ hu.1.1.1,hv.2 a u hu]
  rfl

abbrev DriftPoint := (Fin 3 → ℝ³) × (Fin 3 → ℝ³) × (Fin 3 → ℝ³)

/-- The derivative of the moving-background drift, read from loop columns and returned in background coordinates. -/
def driftCoefficientAt (p : DriftPoint) : EndC :=
  let col (i : Fin 3) := dotTriple p.2.1
    (⟪p.2.2 i,p.2.1 0⟫_ℝ • p.1 0 + ⟪p.2.2 i,p.2.1 1⟫_ℝ • p.1 1 + ⟪p.2.2 i,p.2.1 2⟫_ℝ • p.1 2)
  columns (col 0) (col 1) (col 2)

theorem driftCoefficientAt_smooth : ContDiff ℝ ∞ driftCoefficientAt := by
  have h₁ (i : Fin 3) : ContDiff ℝ ∞ (fun p : DriftPoint ↦ p.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ³) i).comp contDiff_fst
  have h₂ (i : Fin 3) : ContDiff ℝ ∞ (fun p : DriftPoint ↦ p.2.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ³) i).comp contDiff_snd.fst
  have h₃ (i : Fin 3) : ContDiff ℝ ∞ (fun p : DriftPoint ↦ p.2.2 i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ³) i).comp contDiff_snd.snd
  have h (i j : Fin 3) : ContDiff ℝ ∞ (fun p : DriftPoint ↦ ⟪p.2.2 i,p.2.1 j⟫_ℝ • p.1 j) :=
    ((h₃ i).inner ℝ (h₂ j)).smul (h₁ j)
  have hc (i : Fin 3) : ContDiff ℝ ∞ (fun p : DriftPoint ↦ dotTriple p.2.1
      (⟪p.2.2 i,p.2.1 0⟫_ℝ • p.1 0 + ⟪p.2.2 i,p.2.1 1⟫_ℝ • p.1 1 + ⟪p.2.2 i,p.2.1 2⟫_ℝ • p.1 2)) :=
    dotTriple_smooth.comp (contDiff_snd.fst.prodMk (((h i 0).add (h i 1)).add (h i 2)))
  have h := columns_smooth.comp ((hc 0).prodMk ((hc 1).prodMk (hc 2)))
  exact h

def backgroundDriftRows (u : Path L InputJet) : Path L (Fin 3 → ℝ³) :=
  fieldsPi (fun i : Fin 3 ↦ ![(backgroundRow (L := L) 0 4 : Path L InputJet → Path L ℝ³),
    backgroundRow 0 5,backgroundRow 1 3] i u)

theorem backgroundDriftRows_built {U : Set (Path L InputJet)} : Built U (backgroundDriftRows (L := L)) := by
  apply built_fieldsPi
  intro i
  fin_cases i
  · exact backgroundRow_built 0 4
  · exact backgroundRow_built 0 5
  · exact backgroundRow_built 1 3

def driftCoefficient (u : Path L InputJet) : Path L EndC :=
  superposition univ driftCoefficientAt
    ((backgroundDriftRows u).prodMk ((backgroundFrameRows u).prodMk (loopFrameRows S u)))

theorem driftCoefficient_built : Built (loopFrameDomain S) (driftCoefficient S) :=
  (Built.global driftCoefficientAt_smooth).comp (backgroundDriftRows_built.pair
    ((backgroundFrameRows_built.mono (subset_univ _)).pair (loopFrameRows_built S))) (mapsTo_univ _ _)

end GPFilament.Coordinate
