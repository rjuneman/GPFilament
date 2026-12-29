/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarResidualPhase

/-! # The change of the residual under a harmonic phase increment -/

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian

namespace GPFilament.FarResidual

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j 1 : ℝ³)

abbrev turn (φ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (φ x t : ℂ))

private theorem exp_coord {φ : ℝ³ → ℝ} {x : ℝ³} (hφ : DifferentiableAt ℝ φ x) (j : Fin 3) :
    fderiv ℝ (fun y ↦ Complex.exp (Complex.I * (φ y : ℂ))) x (e j) =
      Complex.exp (Complex.I * (φ x : ℂ)) * (Complex.I * (fderiv ℝ φ x (e j) : ℂ)) := by
  exact congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D (e j))
    ((Complex.ofRealCLM.hasFDerivAt.comp x hφ.hasFDerivAt).const_mul Complex.I).cexp.fderiv

private theorem twice_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} {x : ℝ³} (hf : ContDiffAt ℝ 2 f x) (j : Fin 3) :
    iteratedFDeriv ℝ 2 f x ![e j,e j] =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (e j)) x (e j) := by
  rw [iteratedFDeriv_two_apply]
  have H := ((ContinuousLinearMap.apply ℝ E (e j)).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).fderiv
  have H' := (congrArg (fun D : ℝ³ →L[ℝ] E ↦ D (e j)) H).symm
  change fderiv ℝ (fderiv ℝ f) x (e j) (e j) =
    fderiv ℝ (fun y ↦ fderiv ℝ f y (e j)) x (e j) at H'
  simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using H'

private theorem turn_laplacian {φ : ℝ³ → ℝ} {x : ℝ³} (hφ : ContDiffAt ℝ 2 φ x) :
    let Z := fun y ↦ Complex.exp (Complex.I * (φ y : ℂ))
    (Δ Z) x = Z x * (Complex.I * ((Δ φ) x : ℂ) - (‖gradient φ x‖ : ℂ) ^ 2) := by
  let Z (y : ℝ³) := Complex.exp (Complex.I * (φ y : ℂ))
  change (Δ Z) x = _
  have hZ : ContDiffAt ℝ 2 Z x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hφ).const_smul Complex.I).cexp
  have h₂ (j : Fin 3) : iteratedFDeriv ℝ 2 Z x ![e j,e j] =
      Z x * (Complex.I * (iteratedFDeriv ℝ 2 φ x ![e j,e j] : ℂ) - (gradient φ x j : ℂ)^2) := by
    rw [twice_coord hZ,twice_coord hφ,gradient_coord]
    let φj (y : ℝ³) : ℝ := fderiv ℝ φ y (e j)
    have hφj : DifferentiableAt ℝ φj x :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).differentiableAt.comp x
        ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    have hj : (fun y ↦ fderiv ℝ Z y (e j)) =ᶠ[𝓝 x] (fun y ↦ Z y * (Complex.I * (φj y : ℂ))) := by
      filter_upwards [hφ.eventually (by norm_num : (2:ℕ∞ω) ≠ ∞)] with y hy
      exact exp_coord (hy.differentiableAt (by simp)) j
    rw [hj.fderiv_eq]
    have hD := ((Complex.ofRealCLM.hasFDerivAt.comp x hφj.hasFDerivAt).const_mul Complex.I)
    have H := congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D (e j))
      ((hZ.differentiableAt (by norm_num)).hasFDerivAt.mul hD).fderiv
    change fderiv ℝ (fun y ↦ Z y * (Complex.I * (φj y : ℂ))) x (e j) = _ at H
    rw [H]
    change Z x * (Complex.I * (fderiv ℝ φj x (e j) : ℂ)) +
      Complex.I * (φj x : ℂ) * fderiv ℝ Z x (e j) = _
    rw [exp_coord (hφ.differentiableAt (by norm_num)) j]
    change _ = Z x * (Complex.I * (fderiv ℝ φj x (e j) : ℂ) - (φj x : ℂ)^2)
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis Z (EuclideanSpace.basisFun (Fin 3) ℝ),
    laplacian_eq_iteratedFDeriv_orthonormalBasis φ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [EuclideanSpace.basisFun_apply,h₂,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← Complex.ofReal_pow,← Complex.ofReal_sum,← EuclideanSpace.real_norm_sq_eq,Z]

theorem turn_residual {ε T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {w : ℝ³ → ℝ → ℂ} (hw : Smooth T w)
    {φ : ℝ³ → ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ (uncurry φ) (slab T))
    {x p v : ℝ³} (hlap : (Δ (φ · t)) x = 0)
    (hD : ∀ j : Fin 3, fderiv ℝ (w · t) x (e j) =
      w x t * ((p j : ℂ) + Complex.I * (v j : ℂ))) :
    let Z := turn φ
    gpResidual ε T (fun y s ↦ w y s * Z y s) x t = Z x t * gpResidual ε T w x t +
      Complex.I * (w x t * Z x t) *
        ((2 * ε ^ 2 * ⟪p,gradient (φ · t) x⟫_ℝ : ℝ) +
          Complex.I * (ε ^ 2 * |Real.log ε| * slabRate T φ x t +
            2 * ε ^ 2 * ⟪v,gradient (φ · t) x⟫_ℝ + ε ^ 2 * ‖gradient (φ · t) x‖ ^ 2 : ℝ)) := by
  dsimp only
  let Z := turn φ
  let G := gradient (φ · t) x
  have hxφ := (space_slice hφ ht).contDiffAt (x := x)
  have hxw := (space_slice hw ht).contDiffAt (x := x)
  have hxZ : ContDiffAt ℝ ∞ (Z · t) x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hxφ).const_smul Complex.I).cexp
  have hz (j : Fin 3) : fderiv ℝ (Z · t) x (e j) = Z x t * (Complex.I * (G j : ℂ)) := by
    rw [show G j = _ from gradient_coord (φ · t) x j]
    exact exp_coord (hxφ.differentiableAt (by simp)) j
  have hZlap : (Δ (Z · t)) x = -(Z x t * (‖G‖ : ℂ)^2) := by
    have H := turn_laplacian (hxφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞))
    change (Δ (Z · t)) x = _ at H
    simpa only [hlap,Complex.ofReal_zero,mul_zero,zero_sub,mul_neg] using H
  have hsum : (∑ j : Fin 3, fderiv ℝ (w · t) x (e j) * fderiv ℝ (Z · t) x (e j)) =
      w x t * Z x t * (Complex.I * (⟪p,G⟫_ℝ : ℂ) - (⟪v,G⟫_ℝ : ℂ)) := by
    simp only [hD,hz,inner_coords,Fin.sum_univ_three]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hL := residual_laplacian_mul (hxw.of_le (by simp)) (hxZ.of_le (by simp))
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  simp only [EuclideanSpace.basisFun_apply,hZlap,hsum] at hL
  have hwt := (time_slice hw x).differentiableOn (by simp) _ ht
  have hφt := (time_slice hφ x).differentiableOn (by simp) _ ht
  have H := (hwt.hasDerivWithinAt.mul (hφt.hasDerivWithinAt.ofReal_comp.const_mul Complex.I).cexp).derivWithin
    (uniqueDiffOn_Icc hT _ ht)
  change derivWithin (fun s ↦ w x s * Z x s) (Icc 0 T) t =
    derivWithin (w x) (Icc 0 T) t * Z x t +
      w x t * (Z x t * (Complex.I * (slabRate T φ x t : ℂ))) at H
  change gpResidual ε T (fun y s ↦ w y s * Z y s) x t = _
  simp only [gpResidual, H,hL,norm_mul,show ‖Z x t‖ = 1 from Complex.norm_exp_I_mul_ofReal _,mul_one,
    Complex.real_smul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

end GPFilament.FarResidual
