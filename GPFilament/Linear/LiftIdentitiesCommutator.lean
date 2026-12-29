/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormData
import all GPFilament.Analysis.RoughSlab

/-! # The real-coefficient commutator of the moving operator -/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ContDiff InnerProductSpace

namespace GPFilament

open Moving Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

private theorem coefficient_on_slab {a : ℝ³ → ℝ} (ha : IsBoundedSmooth a) {T : ℝ}
    (hT : 0 < T) : IsSlabBounded T (fun x _ ↦ (a x : ℂ)) := by
  let L : P →L[ℝ] ℝ³ := ContinuousLinearMap.fst ℝ ℝ³ ℝ
  let A : ℝ³ → ℂ := Complex.ofRealCLM ∘ a
  have hA : ContDiff ℝ ∞ A := Complex.ofRealCLM.contDiff.comp ha.1
  have hc : ContDiff ℝ ∞ (A ∘ L) := hA.comp L.contDiff
  refine ⟨hc.contDiffOn, fun k ↦ ?_⟩
  obtain ⟨B,hB⟩ := ha.2 k
  refine ⟨‖L‖ ^ k * (‖Complex.ofRealCLM‖ * B), fun x t ht ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k (A ∘ L) (slab T) (x,t)‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (slab_uniqueDiff hT) (hc.of_le (by simp)).contDiffAt
    ⟨mem_univ _,ht⟩, L.iteratedFDeriv_comp_right hA (x,t) (by simp)]
  have hb : ‖iteratedFDeriv ℝ k A x‖ ≤ ‖Complex.ofRealCLM‖ * B :=
    (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (n := k)
      (ha.1.contDiffAt (x := x)) (by simp)).trans
      (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
  have hi := (iteratedFDeriv ℝ k A x).norm_compContinuousLinearMap_le (fun _ ↦ L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq (mul_comm _ _))

private theorem coefficient_product_deriv {a : ℝ³ → ℝ} {f : ℝ³ → ℂ} {x : ℝ³}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) (v : ℝ³) :
    fderiv ℝ (fun y ↦ (a y : ℂ) * f y) x v =
      (a x : ℂ) * fderiv ℝ f x v + (fderiv ℝ a x v : ℂ) * f x := by
  let D := Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  have H := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A v) (D.mul' hf.hasFDerivAt).fderiv
  simpa only [D, Pi.mul_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm (f x)] using H

/-- L10: the operator of the form and a real coefficient. Only the derivative of the coefficient occurs, against a flux. -/
theorem operator_commutator {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T)
    {a : ℝ³ → ℝ} (ha : IsBoundedSmooth a) {f u : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (hu : IsSobolevSmooth u) :
    let g : ℝ³ → ℝ := fun x ↦ ⟪movingOperator c (V · t) (Y · t) (θ · t) (fun x ↦ (a x : ℂ) * f x) x - (a x : ℂ) * movingOperator c (V · t) (Y · t) (θ · t) f x, u x⟫_ℝ
    let q : ℝ³ → ℝ := fun x ↦ ∑ i : Fin 3, fderiv ℝ a x (EuclideanSpace.single i 1) * (⟪f x, fderiv ℝ u x (EuclideanSpace.single i 1)⟫_ℝ
      - ⟪fderiv ℝ f x (EuclideanSpace.single i 1), u x⟫_ℝ + c * Y x t i * ⟪Complex.I * f x, u x⟫_ℝ)
    Integrable g ∧ Integrable q ∧ ∫ x, g x = ∫ x, q x := by
  let af (x : ℝ³) := (a x : ℂ) * f x
  let au (x : ℝ³) := (a x : ℂ) * u x
  have haSlab := coefficient_on_slab ha hT
  have mul_sobolev {w : ℝ³ → ℂ} (hw : IsSobolevSmooth w) :
      IsSobolevSmooth (fun x ↦ (a x : ℂ) * w x) := by
    have hs := Rough.constant_slab hT hw
    exact slab_smooth_slice hT (slab_products hT haSlab hs hs).1 ht
  have h₁ := movingForm_eq_operator (c := c) hT H ht (mul_sobolev hf) hu
  have h₂ := movingForm_eq_operator (c := c) hT H ht hf (mul_sobolev hu)
  dsimp only
  have hg (x : ℝ³) :
      ⟪movingOperator c (V · t) (Y · t) (θ · t) af x - (a x : ℂ) * movingOperator c (V · t) (Y · t) (θ · t) f x, u x⟫_ℝ =
      ⟪movingOperator c (V · t) (Y · t) (θ · t) af x,u x⟫_ℝ -
        ⟪movingOperator c (V · t) (Y · t) (θ · t) f x,au x⟫_ℝ := by
    rw [inner_sub_left]
    congr 1
    change ⟪a x • movingOperator c (V · t) (Y · t) (θ · t) f x,u x⟫_ℝ = ⟪_, a x • u x⟫_ℝ
    rw [real_inner_smul_left, real_inner_smul_right]
  -- Moving the coefficient to the other slot leaves only its first derivatives.
  have hq (x : ℝ³) :
      movingDensity c (V · t) (Y · t) (θ · t) af u x -
      movingDensity c (V · t) (Y · t) (θ · t) f au x =
      ∑ i : Fin 3, fderiv ℝ a x (e i) * (⟪f x,fderiv ℝ u x (e i)⟫_ℝ -
        ⟪fderiv ℝ f x (e i),u x⟫_ℝ + c * Y x t i * ⟪Complex.I * f x,u x⟫_ℝ) := by
    have da (v : ℝ³) := along_eq_sum (fderiv ℝ a x) v
    unfold movingDensity
    dsimp only [af, au]
    simp only [coefficient_product_deriv (ha.1.differentiable (by simp) x)
      (hf.1.differentiable (by simp) x),
      coefficient_product_deriv (ha.1.differentiable (by simp) x) (hu.1.differentiable (by simp) x),
      da (Y x t), Fin.sum_univ_three]
    simp only [real_inner_complex, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, smul_eq_mul]
    ring
  change Integrable (fun x ↦ ⟪movingOperator c (V · t) (Y · t) (θ · t) af x -
    (a x : ℂ) * movingOperator c (V · t) (Y · t) (θ · t) f x,u x⟫_ℝ) ∧ _ ∧ _
  simp_rw [hg, ← hq]
  refine ⟨h₁.2.1.sub h₂.2.1, h₁.1.sub h₂.1, ?_⟩
  calc
    _ = ∫ x, (⟪movingOperator c (V · t) (Y · t) (θ · t) af x,u x⟫_ℝ -
        ⟪movingOperator c (V · t) (Y · t) (θ · t) f x,au x⟫_ℝ) :=
      integral_congr_ae (Filter.Eventually.of_forall hg)
    _ = _ := by
      change _ = ∫ x, (movingDensity c (V · t) (Y · t) (θ · t) af u x -
        movingDensity c (V · t) (Y · t) (θ · t) f au x)
      rw [integral_sub h₁.2.1 h₂.2.1, integral_sub h₁.1 h₂.1, ← h₁.2.2, ← h₂.2.2]
      rfl

end GPFilament
