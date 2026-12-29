/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The finite-dimensional operations used by the translation projections -/

@[expose] public noncomputable section

open Function Matrix
open scoped ContDiff Matrix

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem det_ne_zero_of_skew {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, A i j = -A j i) (h : A 0 1 ≠ 0) : A.det ≠ 0 := by
  rw [Matrix.det_fin_two,show A 0 0 = 0 by linarith [hA 0 0],
    show A 1 1 = 0 by linarith [hA 1 1],hA 1 0]
  simpa only [zero_mul,mul_neg,sub_neg_eq_add,zero_add] using mul_ne_zero h h

theorem inverse_solve {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (p : Fin 2 → ℝ) :
    A *ᵥ (A⁻¹ *ᵥ p) = p := by
  rw [Matrix.mulVec_mulVec,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]

theorem inverse_coeff_smooth {A : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ → Fin 2 → ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun s ↦ A s i j)) (hp : ∀ i, ContDiff ℝ ∞ (fun s ↦ p s i))
    (hD : ∀ s, (A s).det ≠ 0) :
    ContDiff ℝ ∞ (fun s ↦ (WithLp.toLp 2 ((A s)⁻¹ *ᵥ p s) : ℝ²)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  have hd : ContDiff ℝ ∞ (fun s ↦ (A s).det) := by
    simpa only [Matrix.det_fin_two] using ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hi := hd.inv hD
  have ha (i j : Fin 2) : ContDiff ℝ ∞ (fun s ↦ (A s).adjugate i j) := by
    fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_two] using hA 1 1
    · simpa [Matrix.adjugate_fin_two] using (hA 0 1).neg
    · simpa [Matrix.adjugate_fin_two] using (hA 1 0).neg
    · simpa [Matrix.adjugate_fin_two] using hA 0 0
  intro i
  have hb (j : Fin 2) := (hi.mul (ha i j)).mul (hp j)
  simpa only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.smul_apply,smul_eq_mul,Pi.inv_apply] using (hb 0).add (hb 1)

end GPFilament.Projections

end
