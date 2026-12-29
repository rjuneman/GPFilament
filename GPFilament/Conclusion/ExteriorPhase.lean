/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Construction

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace GPFilament.Exterior

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def phaseModel (z : ℂ) (v : ℝ³) : ℝ³ →L[ℝ] ℂ :=
  (Complex.I*z) • Complex.ofRealCLM.comp (innerSL ℝ v)

theorem phaseModel_le (z : ℂ) (v : ℝ³) : ‖phaseModel z v‖ ≤ ‖z‖*‖v‖ := by
  rw [phaseModel,norm_smul,norm_mul,Complex.norm_I,one_mul]
  refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_) (norm_nonneg _)
  rw [Complex.ofRealCLM_norm,one_mul,innerSL_apply_norm]

theorem phaseModel_add (z z' : ℂ) (v : ℝ³) :
    phaseModel (z+z') v = phaseModel z v + phaseModel z' v := by
  simp only [phaseModel,mul_add]
  exact add_smul (Complex.I*z) (Complex.I*z') (Complex.ofRealCLM.comp (innerSL ℝ v))

theorem phase_error {f : ℝ³ → ℂ} {x v : ℝ³} (hf : 1/2 ≤ ‖f x‖) :
    ‖phaseGradient f x-v‖ ≤ 6*‖fderiv ℝ f x-phaseModel (f x) v‖ := by
  let z := f x
  let A := fderiv ℝ f x-phaseModel z v
  have hz : 0 < ‖z‖ := by change 1/2 ≤ ‖z‖ at hf; linarith
  have hcoord (i : Fin 3) : (phaseGradient f x-v) i =
      (conj z * A (EuclideanSpace.single i 1)).im / ‖z‖^2 := by
    let a := EuclideanSpace.single i (1:ℝ)
    have hi : phaseModel z v a = Complex.I*z*(v i : ℂ) := by
      have hv : ⟪v,a⟫_ℝ = v i := by
        rw [real_inner_comm,EuclideanSpace.inner_single_left]
        simp
      change Complex.I*z * (⟪v,a⟫_ℝ : ℂ) = _
      rw [hv]
    have hn : (conj z * (Complex.I*z*(v i : ℂ))).im = ‖z‖^2*v i := by
      rw [show conj z * (Complex.I*z*(v i : ℂ)) = (conj z*z)*((v i : ℂ)*Complex.I) by ring,
        ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
      simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_one,mul_zero,zero_mul,add_zero]
    change (conj z * fderiv ℝ f x a).im / ‖z‖^2 - v i =
      (conj z * (fderiv ℝ f x a-phaseModel z v a)).im / ‖z‖^2
    rw [hi,mul_sub,Complex.sub_im,hn]
    field_simp [hz.ne']
  have hb (i : Fin 3) : |(phaseGradient f x-v) i| ≤ 2*‖A‖ := by
    have H := (Complex.abs_im_le_norm (conj z * A (EuclideanSpace.single i 1))).trans_eq
      (norm_mul _ _)
    rw [Complex.norm_conj] at H
    have hA := A.le_opNorm (EuclideanSpace.single i 1)
    rw [EuclideanSpace.orthonormal_single.1 i,mul_one] at hA
    rw [hcoord,abs_div,abs_of_nonneg (sq_nonneg ‖z‖)]
    apply (div_le_iff₀ (sq_pos_of_pos hz)).mpr
    refine H.trans ((mul_le_mul_of_nonneg_left hA hz.le).trans ?_)
    change 1/2 ≤ ‖z‖ at hf
    have H' := mul_le_mul_of_nonneg_right (show 1 ≤ 2*‖z‖ by linarith)
      (show 0 ≤ ‖z‖*‖A‖ by positivity)
    nlinarith only [H']
  change ‖phaseGradient f x-v‖ ≤ 6*‖A‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  have H (i : Fin 3) : (phaseGradient f x-v) i ^ 2 ≤ (2*‖A‖)^2 := by
    rw [← sq_abs ((phaseGradient f x-v) i)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hb i)
  calc
    _ ≤ ∑ _ : Fin 3, (2*‖A‖)^2 := Finset.sum_le_sum (fun i _ ↦ H i)
    _ ≤ _ := by simp; nlinarith only [sq_nonneg ‖A‖]

end GPFilament.Exterior
