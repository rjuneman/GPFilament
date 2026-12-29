/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormJets

/-! # The lift derivatives and the phase flux -/

@[expose] public noncomputable section

open Set
open scoped InnerProductSpace

namespace GPFilament

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem divided_coordinates (z : ℂ) :
    (z.re : ℂ) + Complex.I * z.im = z := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- L10: the derivative along the motion of a field `i V φ`, in phase and amplitude. -/
theorem movingDeriv_phase {T : ℝ} (hT : 0 < T) {V φ : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (hx : V x t ≠ 0)
    (hV : DifferentiableAt ℝ (V · t) x) (hV' : DifferentiableWithinAt ℝ (V x) (Icc 0 T) t) (hφ : DifferentiableAt ℝ (φ · t) x) (hφ' : DifferentiableWithinAt ℝ (φ x) (Icc 0 T) t) :
    movingDeriv T Y θ (fun x t ↦ Complex.I * V x t * φ x t) x t = Complex.I * V x t * (derivWithin (φ x) (Icc 0 T) t + fderiv ℝ (φ · t) x (Y x t)
      + (((densityMotion T V Y θ x t / 2 : ℝ) : ℂ) + Complex.I * phaseMotion T V Y θ x t) * φ x t) := by
  let D := backgroundDefect T V Y θ x t
  let d := fieldDivergence (Y · t) x
  have hk : densityMotion T V Y θ x t / 2 = (D / V x t).re + d / 2 := by
    rw [PhaseForm.real_div]
    dsimp [densityMotion, D, d]
    ring
  have hp : phaseMotion T V Y θ x t = (D / V x t).im := (PhaseForm.imag_div _ _).symm
  have htφ := ((hV'.hasDerivWithinAt.const_mul Complex.I).mul hφ'.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  have hxφ := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (Y x t))
    (((hV.hasFDerivAt.const_mul Complex.I).mul' hφ.hasFDerivAt).fderiv)
  change derivWithin (fun r ↦ Complex.I * V x r * φ x r) (Icc 0 T) t = _ at htφ
  change fderiv ℝ (fun y ↦ Complex.I * V y t * φ y t) x (Y x t) = _ at hxφ
  rw [movingDeriv, transport, htφ, hxφ, hk, hp]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Complex.ofReal_add]
  rw [show (↑(D / V x t).re : ℂ) + ↑(d / 2) + Complex.I * ↑(D / V x t).im =
    D / V x t + ↑(d / 2) by
      linear_combination divided_coordinates (D / V x t)]
  have hd : V x t * (D / V x t) = D := by field_simp
  calc
    _ = Complex.I * V x t * (derivWithin (φ x) (Icc 0 T) t + fderiv ℝ (φ · t) x (Y x t))
        + Complex.I * (D + ↑(d / 2) * V x t) * φ x t := by
          dsimp [D, d, backgroundDefect]
          ring
    _ = _ := by linear_combination -Complex.I * φ x t * hd

/-- L10: the derivative along the motion of a product with a real coefficient. -/
theorem movingDeriv_coefficient {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ} {a : ℝ³ → ℝ → ℝ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hf : DifferentiableAt ℝ (f · t) x) (hf' : DifferentiableWithinAt ℝ (f x) (Icc 0 T) t) (ha : DifferentiableAt ℝ (a · t) x) (ha' : DifferentiableWithinAt ℝ (a x) (Icc 0 T) t) :
    movingDeriv T Y θ (fun x t ↦ (a x t : ℂ) * f x t) x t = (a x t : ℂ) * movingDeriv T Y θ f x t + (scalarMotion T Y a x t : ℂ) * f x t := by
  have haT := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t ha'.hasDerivWithinAt
  have haX := Complex.ofRealCLM.hasFDerivAt.comp x ha.hasFDerivAt
  have htime := (haT.mul hf'.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hspace := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (Y x t)) ((haX.mul' hf.hasFDerivAt).fderiv)
  simp only [Function.comp_def, Complex.ofRealCLM_apply] at htime
  change derivWithin (fun r ↦ (a x r : ℂ) * f x r) (Icc 0 T) t = _ at htime
  change fderiv ℝ (fun y ↦ (a y t : ℂ) * f y t) x (Y x t) = _ at hspace
  simp only [movingDeriv, transport, scalarMotion]
  rw [htime, hspace]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Complex.ofReal_add]
  ring

/-- L10: the flux in phase and amplitude. Only the covariant derivatives occur. -/
theorem flux_phase {c : ℝ} {V φ ψ : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} {x : ℝ³} (hx : V x ≠ 0) (hV : DifferentiableAt ℝ V x) (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (v : ℝ³) :
    let f : ℝ³ → ℂ := fun x ↦ Complex.I * V x * φ x
    let u : ℝ³ → ℂ := fun x ↦ Complex.I * V x * ψ x
    ⟪f x, fderiv ℝ u x v⟫_ℝ - ⟪fderiv ℝ f x v, u x⟫_ℝ + c * ⟪Y x, v⟫_ℝ * ⟪Complex.I * f x, u x⟫_ℝ =
      ‖V x‖ ^ 2 * (⟪φ x, fderiv ℝ ψ x v⟫_ℝ - ⟪fderiv ℝ φ x v, ψ x⟫_ℝ - phaseDrift c V Y x v * ⟪Complex.I * φ x, ψ x⟫_ℝ) := by
  dsimp only
  have hdf := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A v)
    (((hV.hasFDerivAt.const_mul Complex.I).mul' hφ.hasFDerivAt).fderiv)
  have hdu := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A v)
    (((hV.hasFDerivAt.const_mul Complex.I).mul' hψ.hasFDerivAt).fderiv)
  change fderiv ℝ (fun y ↦ Complex.I * V y * φ y) x v = _ at hdf
  change fderiv ℝ (fun y ↦ Complex.I * V y * ψ y) x v = _ at hdu
  rw [hdf, hdu]
  have hnorm : ‖V x‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hx)
  simp only [phaseDrift, phaseSlope, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  field_simp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [real_inner_complex,
    Complex.add_re, Complex.add_im, pow_two, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

end GPFilament
