/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Evolution

/-! # Compression to the tangential mean mode -/

@[expose] public noncomputable section

open scoped ENNReal Matrix InnerProductSpace

namespace GPFilament.LinearInverse

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

@[simp] theorem normalProj_apply_coord (x : ℂ³) (i : Fin 2) :
    normalProj x i = x i.castSucc := by
  fin_cases i <;> simp [normalProj,Matrix.toEuclideanLin,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]

@[simp] theorem normalIncl_apply_coord (x : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    normalIncl x i.castSucc = x i := by
  fin_cases i <;> simp [normalIncl,Matrix.toEuclideanLin,Matrix.mulVec,Matrix.vecHead,Matrix.vecTail]

@[simp] theorem normalIncl_last (x : EuclideanSpace ℂ (Fin 2)) : normalIncl x 2 = 0 := by
  simp [normalIncl,Matrix.toEuclideanLin,Matrix.mulVec]

theorem norm_normalProj_le : ‖normalProj‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  simp [← pow_two,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]

theorem norm_normalIncl_le : ‖normalIncl‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  have h₀ : normalIncl x 0 = x 0 := normalIncl_apply_coord x 0
  have h₁ : normalIncl x 1 = x 1 := normalIncl_apply_coord x 1
  rw [← pow_two,← pow_two,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three,Fin.sum_univ_two,h₀,h₁]

/-- At nonzero frequencies only the two normal coordinates are retained. -/
def meanProjection (n : ℤ) : ℂ³ →L[ℂ] ℂ³ :=
  if n = 0 then ContinuousLinearMap.id ℂ ℂ³ else normalIncl ∘L normalProj

theorem norm_meanProjection_le (n : ℤ) : ‖meanProjection n‖ ≤ 1 := by
  by_cases hn : n = 0
  · simp [meanProjection,hn]
  · simp only [meanProjection,ite_eq_right hn]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa using mul_le_mul norm_normalIncl_le norm_normalProj_le (norm_nonneg _) zero_le_one)

theorem meanProjection_fixed {V : ℤ → ℂ³} (hV : HasMeanMode V) (n : ℤ) :
    meanProjection n (V n) = V n := by
  by_cases hn : n = 0
  · simp [meanProjection,hn]
  · rw [meanProjection,ite_eq_right hn]
    ext i
    fin_cases i
    · exact (normalIncl_apply_coord (normalProj (V n)) 0).trans (normalProj_apply_coord (V n) 0)
    · exact (normalIncl_apply_coord (normalProj (V n)) 1).trans (normalProj_apply_coord (V n) 1)
    · simpa using (hV n hn).symm

theorem meanProjection_last {n : ℤ} (hn : n ≠ 0) (x : ℂ³) :
    meanProjection n x 2 = 0 := by simp [meanProjection,hn]

theorem norm_compressedEntry_le (Q : OpMatrix ℂ³) (j k : ℤ) :
    ‖meanProjection (k+j) ∘L Q j k ∘L meanProjection k‖ ≤ ‖Q j‖ := by
  calc
    _ ≤ ‖meanProjection (k+j)‖ * (‖Q j k‖ * ‖meanProjection k‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖Q j‖ * 1) := mul_le_mul (norm_meanProjection_le _)
      (mul_le_mul (Q.norm_entry_le j k) (norm_meanProjection_le _) (norm_nonneg _) (norm_nonneg _))
      (by positivity) zero_le_one
    _ = _ := by simp

/-- Compress both the input and the output of a Fourier matrix to the mean-mode subspace. -/
def compress : OpMatrix ℂ³ →L[ℂ] OpMatrix ℂ³ :=
  LinearMap.mkContinuous
    { toFun := fun Q ↦ OpMatrix.ofEntries
        (fun j k ↦ meanProjection (k+j) ∘L Q j k ∘L meanProjection k)
        Q.summable_rows (norm_compressedEntry_le Q)
      map_add' := fun Q R ↦ by
        apply lp.ext
        funext j
        apply lp.ext
        funext k
        ext x
        simp
      map_smul' := fun a Q ↦ by
        apply lp.ext
        funext j
        apply lp.ext
        funext k
        ext x
        simp } 1 (fun Q ↦ by
          rw [one_mul,OpMatrix.norm_eq Q]
          exact OpMatrix.norm_ofEntries_le _ Q.summable_rows (norm_compressedEntry_le Q))

@[simp] theorem compress_entry (Q : OpMatrix ℂ³) (j k : ℤ) :
    compress Q j k = meanProjection (k+j) ∘L Q j k ∘L meanProjection k := rfl

theorem compress_row_le (Q : OpMatrix ℂ³) (j : ℤ) : ‖compress Q j‖ ≤ ‖Q j‖ :=
  lp.norm_le_of_forall_le' _ (norm_compressedEntry_le Q j)

theorem compress_translate {L a : ℝ} {Q R : OpMatrix ℂ³} (h : OpMatrix.IsTranslate L a Q R) :
    OpMatrix.IsTranslate L a (compress Q) (compress R) := by
  intro j k
  rw [compress_entry,compress_entry,h j k]
  ext x
  simp

/-- The chart system with the bounded term compressed to the mean mode. -/
def compressSystem (S : CurveSystem ℂ³) (Q : ℝ → OpMatrix ℂ³) : CurveSystem ℂ³ :=
  { S with Q := fun t j k ↦ compress (Q t) j k }

end GPFilament.LinearInverse

end
