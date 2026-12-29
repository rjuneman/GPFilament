/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Coordinates
public import GPFilament.Curve.CoordinateMatrices

/-! # The subspace with only a tangential mean mode -/

@[expose] public noncomputable section

open Function
open scoped ContDiff Matrix

namespace GPFilament

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

@[simp] theorem normalProj_apply (x : ℂ³) (i : Fin 2) : normalProj x i = x i.castSucc := by
  change ((!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℂ) *ᵥ x.ofLp) i = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

@[simp] theorem normalIncl_apply (x : ℂ²) (i : Fin 2) : normalIncl x i.castSucc = x i := by
  change ((!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℂ) *ᵥ x.ofLp) i.castSucc = _
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem normalIncl_last (x : ℂ²) : normalIncl x 2 = 0 := by
  change ((!![1, 0; 0, 1; 0, 0] : Matrix (Fin 3) (Fin 2) ℂ) *ᵥ x.ofLp) 2 = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

namespace Coordinate

open OpMatrix

local notation "Mat" => OpMatrix ℂ³

def modeProjection (n : ℤ) : ℂ³ →L[ℂ] ℂ³ :=
  if n = 0 then ContinuousLinearMap.id ℂ ℂ³ else normalIncl ∘L normalProj

theorem norm_modeProjection_le (n : ℤ) : ‖modeProjection n‖ ≤ 1 := by
  by_cases hn : n = 0
  · rw [modeProjection, ite_eq_left hn]
    exact ContinuousLinearMap.norm_id_le
  rw [modeProjection, ite_eq_right hn]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three,
    ContinuousLinearMap.comp_apply]
  change ‖normalIncl (normalProj x) ((0 : Fin 2).castSucc)‖ ^ 2 +
    ‖normalIncl (normalProj x) ((1 : Fin 2).castSucc)‖ ^ 2 + ‖normalIncl (normalProj x) 2‖ ^ 2 ≤
      ‖x ((0 : Fin 2).castSucc)‖ ^ 2 + ‖x ((1 : Fin 2).castSucc)‖ ^ 2 + ‖x 2‖ ^ 2
  rw [normalIncl_apply, normalProj_apply, normalIncl_apply, normalProj_apply, normalIncl_last, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The projection that retains all normal modes and only the tangential zero mode. -/
def meanProjection : Mat := diagonal modeProjection norm_modeProjection_le

theorem meanProjection_apply (V : ℤ → ℂ³) (n : ℤ) :
    meanProjection.apply V n = if n = 0 then V n else normalIncl (normalProj (V n)) := by
  rw [meanProjection, diagonal_action]
  by_cases hn : n = 0 <;> simp [modeProjection, hn]

theorem meanProjection_translate (L a : ℝ) : IsTranslate L a meanProjection meanProjection :=
  diagonal_translate _ _ L a

theorem norm_meanProjection_le : ‖meanProjection‖ ≤ 1 :=
  (lp.norm_single (by simp : (0 : ENNReal) < 1) (0 : ℤ) _).le.trans (norm_boundedRow_le _ norm_modeProjection_le)

theorem hasMeanMode_meanProjection (V : ℤ → ℂ³) : HasMeanMode (meanProjection.apply V) := by
  intro n hn
  simp [meanProjection_apply, hn]

theorem hasMeanMode_iff (V : ℤ → ℂ³) : HasMeanMode V ↔ meanProjection.apply V = V := by
  constructor
  · intro h
    funext n
    by_cases hn : n = 0
    · simp [meanProjection_apply, hn]
    · rw [meanProjection_apply, ite_eq_right hn]
      ext i
      fin_cases i
      · exact (normalIncl_apply (normalProj (V n)) 0).trans (normalProj_apply (V n) 0)
      · exact (normalIncl_apply (normalProj (V n)) 1).trans (normalProj_apply (V n) 1)
      · exact (normalIncl_last (normalProj (V n))).trans (h n hn).symm
  · intro h
    rw [← h]
    exact hasMeanMode_meanProjection V

theorem meanProjection_idempotent : composition meanProjection meanProjection = meanProjection := by
  apply eq_of_bounded_actions
  rintro V ⟨B,hB⟩
  rw [composition_action _ _ hB]
  exact (hasMeanMode_iff _).mp (hasMeanMode_meanProjection V)

/-- Restrict a matrix to the mean-mode subspace at both ends. -/
def meanBlock (R : Mat) : Mat :=
  composition meanProjection (composition R meanProjection)

theorem meanBlock_smooth : ContDiff ℝ ∞ meanBlock := by
  have hc : ContDiff ℂ ∞ (composition (F := ℂ³)) := ContinuousLinearMap.contDiff _
  have hl : ContDiff ℂ ∞ (composition meanProjection) := ContinuousLinearMap.contDiff _
  exact (hl.comp (hc.clm_apply contDiff_const)).restrict_scalars ℝ

theorem norm_meanBlock_le (R : Mat) : ‖meanBlock R‖ ≤ ‖R‖ := by
  calc
    _ ≤ ‖meanProjection‖ * ‖composition R meanProjection‖ :=
      norm_composition_le _ _
    _ ≤ 1 * (‖R‖ * 1) := by
      gcongr
      · exact norm_meanProjection_le
      · exact (norm_composition_le _ _).trans (mul_le_mul_of_nonneg_left norm_meanProjection_le (norm_nonneg _))
    _ = _ := by simp

theorem meanBlock_translate {L a : ℝ} {R R' : Mat} (h : IsTranslate L a R R') :
    IsTranslate L a (meanBlock R) (meanBlock R') :=
  composition_translate (meanProjection_translate L a) (composition_translate h (meanProjection_translate L a))

theorem meanBlock_commutes (R : Mat) : composition meanProjection (meanBlock R) = composition (meanBlock R) meanProjection := by
  unfold meanBlock
  rw [← composition_assoc, meanProjection_idempotent, composition_assoc meanProjection,
    composition_assoc R, meanProjection_idempotent]

theorem hasMeanMode_of_commutes {R : Mat}
    (h : composition meanProjection R = composition R meanProjection)
    {V : ℤ → ℂ³} {B : ℝ} (hV : HasMeanMode V) (hb : ∀ n, ‖V n‖ ≤ B) :
    HasMeanMode (R.apply V) := by
  rw [hasMeanMode_iff, ← composition_action _ _ hb, h, composition_action _ _ hb, (hasMeanMode_iff _).mp hV]

theorem inverse_commutes {R : Mat} (h : ‖R - identity‖ < 1)
    (hR : composition meanProjection R = composition R meanProjection) :
    composition meanProjection (inverseNearIdentity R) = composition (inverseNearIdentity R) meanProjection := by
  calc
    _ = composition (composition (inverseNearIdentity R) R) (composition meanProjection (inverseNearIdentity R)) := by
      rw [inverseNearIdentity_composition h, identity_composition]
    _ = composition (inverseNearIdentity R) meanProjection := by
      rw [composition_assoc, ← composition_assoc R, ← hR, composition_assoc meanProjection,
        composition_inverseNearIdentity h, composition_identity]

/-- Add the identity to a coordinate correction projected onto the mean-mode subspace. -/
def recoveryMatrix (R : Mat) : Mat := identity + meanBlock R

theorem recoveryMatrix_smooth : ContDiff ℝ ∞ recoveryMatrix :=
  contDiff_const.add meanBlock_smooth

theorem norm_recoveryMatrix_sub_identity (R : Mat) : ‖recoveryMatrix R - identity‖ ≤ ‖R‖ := by
  rw [recoveryMatrix, add_comm, add_sub_cancel_right]
  exact norm_meanBlock_le R

theorem recoveryMatrix_translate {L a : ℝ} {R R' : Mat} (h : IsTranslate L a R R') :
    IsTranslate L a (recoveryMatrix R) (recoveryMatrix R') := by
  intro j k
  have hi : IsTranslate L a (identity : Mat) identity := diagonal_translate _ _ L a
  change (identity : Mat) j k + meanBlock R' j k = _ • ((identity : Mat) j k + meanBlock R j k)
  rw [smul_add]
  exact congrArg₂ (· + ·) (hi j k) (meanBlock_translate h j k)

theorem recoveryMatrix_commutes (R : Mat) :
    composition meanProjection (recoveryMatrix R) = composition (recoveryMatrix R) meanProjection := by
  simp only [recoveryMatrix, map_add, add_apply, composition_identity, identity_composition,
    meanBlock_commutes]

/-- Invert the recovery matrix on the open ball where its correction has norm less than one. -/
def coordinateMatrix (R : Mat) : Mat := inverseNearIdentity (recoveryMatrix R)

theorem coordinateMatrix_smooth :
    ContDiffOn ℝ ∞ coordinateMatrix {R | ‖R‖ < 1} :=
  inverseNearIdentity_smooth.comp recoveryMatrix_smooth.contDiffOn fun R hR ↦
    (norm_recoveryMatrix_sub_identity R).trans_lt hR

theorem coordinateMatrix_translate {L a : ℝ} {R R' : Mat} (h : IsTranslate L a R R')
    (hR : ‖R‖ < 1) : IsTranslate L a (coordinateMatrix R) (coordinateMatrix R') := by
  have hR' : ‖R'‖ < 1 := by rw [eq_translate h, norm_translate]; exact hR
  exact inverseNearIdentity_translate ((norm_recoveryMatrix_sub_identity R).trans_lt hR)
    ((norm_recoveryMatrix_sub_identity R').trans_lt hR') (recoveryMatrix_translate h)

theorem coordinateMatrix_inverse {R : Mat} (hR : ‖R‖ < 1) {V : ℤ → ℂ³} (hV : HasMeanMode V) (hb : IsRapid V) :
    HasMeanMode ((coordinateMatrix R).apply V) ∧ HasMeanMode ((recoveryMatrix R).apply V) ∧
      (coordinateMatrix R).apply ((recoveryMatrix R).apply V) = V ∧
      (recoveryMatrix R).apply ((coordinateMatrix R).apply V) = V := by
  have hclose := (norm_recoveryMatrix_sub_identity R).trans_lt hR
  have hh : Summable fun k ↦ ‖V k‖ := by simpa using hb 0
  have hB (k : ℤ) := hh.le_tsum k (fun _ _ ↦ norm_nonneg _)
  refine ⟨hasMeanMode_of_commutes (inverse_commutes hclose (recoveryMatrix_commutes R)) hV hB,
    hasMeanMode_of_commutes (recoveryMatrix_commutes R) hV hB, ?_, ?_⟩
  · rw [← composition_action _ _ hB, coordinateMatrix, inverseNearIdentity_composition hclose, identity_action]
  · rw [← composition_action _ _ hB, coordinateMatrix, composition_inverseNearIdentity hclose, identity_action]

end Coordinate

end GPFilament
