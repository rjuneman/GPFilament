/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateMaps
public import GPFilament.Curve.Defect

/-! # The Fourier blocks for the tangential constraint and the normal remainder -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace GPFilament.Coordinate

open OpMatrix

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

/-- Take the zero Fourier coefficient of the scalar tangential row. -/
def tangentMean : Mat :=
  diagonal (fun n ↦ if n = 0 then tangentialProjection else 0) (C := ‖tangentialProjection‖) fun n ↦ by
    split <;> simp

theorem tangentMean_apply (V : ℤ → ℂ³) (n : ℤ) :
    tangentMean.apply V n = if n = 0 then tangentialProjection (V n) else 0 := by
  rw [tangentMean,diagonal_action]
  split <;> simp

theorem tangentMean_translate (L a : ℝ) : OpMatrix.IsTranslate L a tangentMean tangentMean :=
  diagonal_translate _ _ L a

/-- Multiply only the tangential component of a triple by the scalar coefficient. -/
def scalarTangential (a : ℝ) : EndC := (a : ℂ) • tangentialProjection

theorem scalarTangential_smooth : ContDiff ℝ ∞ scalarTangential := by
  have h : ContDiff ℝ ∞ (fun a : ℝ ↦ a • tangentialProjection) := contDiff_id.smul contDiff_const
  have he : (fun a : ℝ ↦ a • tangentialProjection) = scalarTangential :=
    funext fun a ↦ RCLike.real_smul_eq_coe_smul (K := ℂ) a tangentialProjection
  exact he ▸ h

theorem scalarTangential_apply (a b : ℝ) :
    scalarTangential a (complexTriple 0 b) = complexTriple 0 (a*b) := by
  rw [scalarTangential,smul_apply,tangentialProjection_apply]
  ext i
  fin_cases i <;> simp [complexTriple,Complex.ofReal_mul]

/-- Subtract the mean multiplied by the normalized reciprocal tangent coefficient. -/
def centeredMatrix (D : Mat) : Mat := identity - composition D tangentMean

/-- The correction to identity in the mean-zero scalar recovery equation. -/
def tangentConstraintMatrix (L : ℝ) (D E : Mat) : Mat :=
  composition (tangentialPrimitive L) (composition (centeredMatrix D) E)

/-- Solve the forced tangential equation after integrating the derivative of the direction by parts. -/
def tangentDefectMatrix (L : ℝ) (D E F G : Mat) : Mat :=
  let C := centeredMatrix D
  let J := tangentialPrimitive L
  let K := tangentConstraintMatrix L D E
  F - composition (inverseNearIdentity (identity + K))
    (composition tangentMean F + composition J (composition C G))

omit [Fact (0 < L)] in
theorem tangentDefectMatrix_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X}
    {D E F G : X → Mat} (hD : ContDiffOn ℝ ∞ D U) (hE : ContDiffOn ℝ ∞ E U)
    (hF : ContDiffOn ℝ ∞ F U) (hG : ContDiffOn ℝ ∞ G U)
    (hclose : ∀ u ∈ U, ‖tangentConstraintMatrix L (D u) (E u)‖ < 1) :
    ContDiffOn ℝ ∞ (fun u ↦ tangentDefectMatrix L (D u) (E u) (F u) (G u)) U := by
  have hC : ContDiffOn ℝ ∞ (fun u ↦ centeredMatrix (D u)) U :=
    contDiffOn_const.sub (composition_smooth hD contDiffOn_const)
  have hK : ContDiffOn ℝ ∞ (fun u ↦ tangentConstraintMatrix L (D u) (E u)) U :=
    composition_smooth contDiffOn_const (composition_smooth hC hE)
  have hi := inverseNearIdentity_smooth.comp (contDiffOn_const.add hK) (fun u hu ↦ by
    change ‖(identity + tangentConstraintMatrix L (D u) (E u)) - identity‖ < 1
    simpa only [add_comm,add_sub_cancel_right] using hclose u hu)
  exact hF.sub (composition_smooth hi ((composition_smooth contDiffOn_const hF).add
    (composition_smooth contDiffOn_const (composition_smooth hC hG))))

/-- Extend a matrix of normal operators to the space with a tangential mean. -/
def embedNormalMatrix (A : OpMatrix ℂ²) : Mat :=
  ofEntries (fun j k ↦ normalIncl ∘L A j k ∘L normalProj)
    ((summable_rows A).mul_left (‖normalIncl‖ * ‖normalProj‖)) fun j k ↦ by
      calc
        ‖normalIncl ∘L A j k ∘L normalProj‖ ≤ ‖normalIncl‖ * (‖A j k‖ * ‖normalProj‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
            (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ = (‖normalIncl‖ * ‖normalProj‖) * ‖A j k‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (norm_entry_le A _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem embedNormalMatrix_entry (A : OpMatrix ℂ²) (j k : ℤ) :
    embedNormalMatrix A j k = normalIncl ∘L A j k ∘L normalProj := rfl

theorem embedNormalMatrix_translate {L a : ℝ} {A A' : OpMatrix ℂ²} (h : OpMatrix.IsTranslate L a A A') :
    OpMatrix.IsTranslate L a (embedNormalMatrix A) (embedNormalMatrix A') := by
  intro j k
  rw [embedNormalMatrix_entry,embedNormalMatrix_entry,h,ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]

theorem norm_embedNormalMatrix_le (A : OpMatrix ℂ²) :
    ‖embedNormalMatrix A‖ ≤ (‖normalIncl‖ * ‖normalProj‖) * ‖A‖ := by
  exact (norm_ofEntries_le _ _ _).trans_eq (by rw [tsum_mul_left,OpMatrix.norm_eq])

/-- The normal block inclusion is bounded and linear over the reals. -/
def embedNormalMatrixCLM : OpMatrix ℂ² →L[ℝ] Mat :=
  LinearMap.mkContinuous
    { toFun := embedNormalMatrix
      map_add' := fun A B ↦ by
        apply lp.ext
        funext j
        apply lp.ext
        funext k
        simp only [embedNormalMatrix_entry,add_apply,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]
      map_smul' := fun a A ↦ by
        apply lp.ext
        funext j
        apply lp.ext
        funext k
        change normalIncl ∘L ((a : ℂ) • A j k) ∘L normalProj =
          (a : ℂ) • (normalIncl ∘L A j k ∘L normalProj)
        rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul] }
    (‖normalIncl‖ * ‖normalProj‖) norm_embedNormalMatrix_le

theorem embedNormalMatrix_action (A : OpMatrix ℂ²) {V : ℤ → ℂ³} {B : ℝ} (hb : ∀ n, ‖V n‖ ≤ B) :
    (embedNormalMatrix A).apply V = fun n ↦ normalIncl (A.apply (fun k ↦ normalProj (V k)) n) := by
  have hB (k : ℤ) : ‖normalProj (V k)‖ ≤ ‖normalProj‖ * B :=
    (normalProj.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))
  funext n
  unfold OpMatrix.apply
  rw [normalIncl.map_tsum (OpMatrix.summable_action A hB n).of_norm]
  rfl

end GPFilament.Coordinate
