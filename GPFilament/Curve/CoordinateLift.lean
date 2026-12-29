/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateMeanMode

/-! # The constant-speed lift on Fourier coefficients -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

def multiplication (L : ℝ) [Fact (0 < L)] : C(AddCircle L, EndC × EndC) →L[ℝ] Mat :=
  (OpMatrix.exists_multiplication (L := L) (F := ℂ³)).choose

theorem multiplication_translate (a : ℝ) (u : C(AddCircle L, EndC × EndC)) :
    OpMatrix.IsTranslate L a (multiplication L u) (multiplication L (translateCircle a u)) :=
  (OpMatrix.exists_multiplication (L := L) (F := ℂ³)).choose_spec.1 a u

theorem multiplication_action {A : ℝ → EndC} (hA : ContDiff ℝ 1 A) (hAp : Periodic A L)
    {z : ℝ → ℂ³} (hz : IsSmoothPeriodic L z) :
    (multiplication L (toCircle L fun s ↦ (A s, deriv A s))).apply (AddCircle.fourierCoeff (toCircle L z)) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ A s (z s)) := by
  let C := toCircle L A
  let P (u : C(AddCircle L, ℂ³)) : C(AddCircle L, ℂ³) :=
    ⟨fun x ↦ C x (u x), C.continuous.clm_apply u.continuous⟩
  have hr : OpMatrix.Represents (multiplication L (toCircle L fun s ↦ (A s, deriv A s))) P :=
    ((OpMatrix.exists_multiplication (L := L) (F := ℂ³)).choose_spec.2 hA hAp).2 P
    (fun _ _ ↦ rfl)
  have he : P (toCircle L z) = toCircle L fun s ↦ A s (z s) := by
    apply (toCircle_of_pointwise _ _).symm
    intro s
    change C (s : AddCircle L) (toCircle L z (s : AddCircle L)) = A s (z s)
    rw [show C (s : AddCircle L) = A s from toCircle_apply hA.continuous hAp s,
      toCircle_apply hz.smooth.continuous hz.periodic]
  funext n
  rw [← hr hz.smooth hz.periodic n, he]

/-- Projection onto the third coordinate of a complexified triple. -/
def tangentialProjection : EndC :=
  (EuclideanSpace.proj 2 : ℂ³ →L[ℂ] ℂ).smulRight !₂[0, 0, 1]

theorem tangentialProjection_apply (x : ℂ³) : tangentialProjection x = !₂[0, 0, x 2] := by
  ext i
  fin_cases i <;> simp [tangentialProjection, smul_eq_mul]

/-- The multiplier of the spatial primitive on scalar periodic functions of mean zero. -/
def primitiveSymbol (L : ℝ) (n : ℤ) : ℂ :=
  if n = 0 then 0 else (L : ℂ) / (2 * Real.pi * Complex.I * n)

theorem norm_primitiveSymbol_le (L : ℝ) (n : ℤ) : ‖primitiveSymbol L n‖ ≤ |L| / (2 * Real.pi) := by
  by_cases hn : n = 0
  · rw [primitiveSymbol, ite_eq_left hn, norm_zero]
    positivity
  rw [primitiveSymbol, ite_eq_right hn, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_two,
    Complex.norm_real, Complex.norm_I, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos, mul_one]
  have h : 1 ≤ |(n : ℝ)| := by
    exact_mod_cast (Int.one_le_abs hn)
  apply div_le_div_of_nonneg_left (abs_nonneg L) (by positivity)
  conv_lhs => rw [← mul_one (2 * Real.pi)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The primitive with zero mean on the tangential row, and zero on the normal rows. -/
def tangentialPrimitive (L : ℝ) : Mat :=
  OpMatrix.diagonal (fun n ↦ primitiveSymbol L n • tangentialProjection)
    (C := (|L| / (2 * Real.pi)) * ‖tangentialProjection‖) fun n ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (norm_primitiveSymbol_le L n) (norm_nonneg _)

omit [Fact (0 < L)] in
theorem tangentialPrimitive_translate (a : ℝ) :
    OpMatrix.IsTranslate L a (tangentialPrimitive L) (tangentialPrimitive L) :=
  OpMatrix.diagonal_translate _ _ L a

omit [Fact (0 < L)] in
theorem tangentialPrimitive_apply (V : ℤ → ℂ³) (n : ℤ) :
    (tangentialPrimitive L).apply V n = !₂[0, 0, primitiveSymbol L n * V n 2] := by
  rw [tangentialPrimitive, OpMatrix.diagonal_action]
  ext i
  fin_cases i <;> simp [tangentialProjection_apply, smul_eq_mul]

omit [Fact (0 < L)] in
theorem meanProjection_primitive :
    OpMatrix.composition meanProjection (tangentialPrimitive L) = 0 := by
  apply OpMatrix.eq_of_bounded_actions
  rintro V ⟨B,hB⟩
  rw [OpMatrix.composition_action _ _ hB]
  funext n
  rw [meanProjection_apply, tangentialPrimitive_apply]
  by_cases hn : n = 0
  · simp [primitiveSymbol, hn, OpMatrix.apply]
  · rw [ite_eq_right hn]
    have hzero : normalProj (!₂[0, 0, primitiveSymbol L n * V n 2] : ℂ³) = 0 := by
      ext i
      change normalProj (!₂[0, 0, primitiveSymbol L n * V n 2] : ℂ³) i = 0
      rw [normalProj_apply]
      fin_cases i <;> rfl
    rw [hzero, map_zero]
    simp [OpMatrix.apply]

/-- The Fourier coefficient of a vector followed by coordinate projection. -/
theorem coefficient_component {z : ℝ → ℂ³} (hz : Continuous z) (hp : Periodic z L) (n : ℤ) (i : Fin 3) :
    AddCircle.fourierCoeff (toCircle L z) n i = AddCircle.fourierCoeff (toCircle L fun s ↦ z s i) n := by
  let e : ℂ³ →L[ℂ] ℂ := EuclideanSpace.proj i
  have he : toCircle L (fun s ↦ z s i) = ContinuousLinearMap.compLeftContinuous ℂ _ e (toCircle L z) :=
    toCircle_of_pointwise _ fun s ↦ by
      change toCircle L z (s : AddCircle L) i = z s i
      rw [toCircle_apply hz hp]
  rw [he]
  exact (KernelFourier.coefficient_map e (toCircle L z) n).symm

/-- Package normal components and a tangential component as the complexification of a real triple. -/
def complexTriple (y : ℝ²) (u : ℝ) : ℂ³ := !₂[(y 0 : ℂ), (y 1 : ℂ), (u : ℂ)]

omit [Fact (0 < L)] in
theorem complexTriple_smooth_periodic {y : ℝ → ℝ²} {φ : ℝ → ℝ}
    (hy : IsSmoothPeriodic L y) (hφ : IsSmoothPeriodic L φ) :
    IsSmoothPeriodic L (fun s ↦ complexTriple (y s) (φ s)) := by
  refine ⟨?_, fun s ↦ by rw [hy.periodic, hφ.periodic]⟩
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℂ)).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp (((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff).comp hy.smooth)
  · exact Complex.ofRealCLM.contDiff.comp (((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).contDiff).comp hy.smooth)
  · exact Complex.ofRealCLM.contDiff.comp hφ.smooth

theorem meanProjection_coefficient {y : ℝ → ℝ²} {φ : ℝ → ℝ}
    (hy : IsSmoothPeriodic L y) (hφ : IsSmoothPeriodic L φ) :
    meanProjection.apply (AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (y s) (φ s))) =
      directionCoeff L y (circleMean L φ) := by
  have hz := complexTriple_smooth_periodic hy hφ
  funext n
  rw [meanProjection_apply]
  by_cases hn : n = 0
  · subst n
    rw [ite_eq_left rfl]
    ext i
    rw [coefficient_component hz.smooth.continuous hz.periodic]
    fin_cases i
    · rfl
    · rfl
    · exact NormalKernel.fourierCoeff_real_zero hφ.smooth.continuous hφ.periodic
  · rw [ite_eq_right hn]
    ext i
    fin_cases i
    · change normalIncl (normalProj _) ((0 : Fin 2).castSucc) =
        AddCircle.fourierCoeff (toCircle L fun s ↦ (y s 0 : ℂ)) n
      rw [normalIncl_apply, normalProj_apply]
      exact coefficient_component hz.smooth.continuous hz.periodic n 0
    · change normalIncl (normalProj _) ((1 : Fin 2).castSucc) =
        AddCircle.fourierCoeff (toCircle L fun s ↦ (y s 1 : ℂ)) n
      rw [normalIncl_apply, normalProj_apply]
      exact coefficient_component hz.smooth.continuous hz.periodic n 1
    · simp [directionCoeff, hn]

theorem directionCoeff_eq_coefficient {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (β : ℝ) :
    directionCoeff L y β = AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (y s) β) := by
  have hβ : IsSmoothPeriodic L (fun _ : ℝ ↦ β) := ⟨contDiff_const, fun _ ↦ rfl⟩
  have hz := complexTriple_smooth_periodic hy hβ
  funext n
  ext i
  rw [coefficient_component hz.smooth.continuous hz.periodic]
  fin_cases i
  · rfl
  · rfl
  · change (if n = 0 then (β : ℂ) else 0) = AddCircle.fourierCoeff (toCircle L fun _ ↦ (β : ℂ)) n
    by_cases hn : n = 0
    · subst n
      rw [ite_eq_left rfl, NormalKernel.fourierCoeff_real_zero (g := fun _ ↦ β) continuous_const (fun _ ↦ rfl),
        ChartPrimitive.mean_const]
    · rw [ite_eq_right hn, NormalKernel.fourierCoeff_const_ne_zero _ hn]

theorem directionCoeff_rapid {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (β : ℝ) :
    IsRapid (directionCoeff L y β) := by
  have hz := complexTriple_smooth_periodic hy (hφ := (⟨contDiff_const, fun _ ↦ rfl⟩ :
    IsSmoothPeriodic L (fun _ : ℝ ↦ β)))
  rw [directionCoeff_eq_coefficient hy]
  exact fourierCoeff_rapid hz

theorem directionCoeff_meanMode (y : ℝ → ℝ²) (β : ℝ) : HasMeanMode (directionCoeff L y β) :=
  fun _ hn ↦ ite_eq_right hn

@[simp] theorem directionCoeff_zero : directionCoeff L 0 0 = 0 := by
  have hzero : IsSmoothPeriodic L (0 : ℝ → ℝ²) := ⟨contDiff_const, fun _ ↦ rfl⟩
  rw [directionCoeff_eq_coefficient hzero,
    show toCircle L (fun s : ℝ ↦ complexTriple ((0 : ℝ → ℝ²) s) 0) = 0 from
      toCircle_of_pointwise _ fun _ ↦ by
        ext i
        fin_cases i <;> simp [complexTriple]]
  funext n
  exact (KernelFourier.coefficient n).map_zero

theorem tangentialPrimitive_coefficient {y : ℝ → ℝ²} {φ : ℝ → ℝ}
    (hy : IsSmoothPeriodic L y) (hφ : IsSmoothPeriodic L φ) :
    (tangentialPrimitive L).apply (AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (y s) (φ s))) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple 0 (meanPrimitive L φ s)) := by
  have hz := complexTriple_smooth_periodic hy hφ
  have hp := complexTriple_smooth_periodic (⟨contDiff_const, fun _ ↦ rfl⟩ :
    IsSmoothPeriodic L (fun _ : ℝ ↦ (0 : ℝ²)))
    (⟨ChartPrimitive.primitive_smooth hφ.smooth,
      ChartPrimitive.primitive_periodic hφ.smooth.continuous hφ.periodic⟩ :
      IsSmoothPeriodic L (meanPrimitive L φ))
  funext n
  rw [tangentialPrimitive_apply]
  ext i
  rw [coefficient_component hp.smooth.continuous hp.periodic]
  fin_cases i
  · change 0 = AddCircle.fourierCoeff (toCircle L fun _ ↦ (0 : ℂ)) n
    rw [show toCircle L (fun _ : ℝ ↦ (0 : ℂ)) = 0 from toCircle_of_pointwise _ fun _ ↦ rfl,
      ← KernelFourier.coefficient_apply, map_zero]
  · change 0 = AddCircle.fourierCoeff (toCircle L fun _ ↦ (0 : ℂ)) n
    rw [show toCircle L (fun _ : ℝ ↦ (0 : ℂ)) = 0 from toCircle_of_pointwise _ fun _ ↦ rfl,
      ← KernelFourier.coefficient_apply, map_zero]
  · change primitiveSymbol L n * (AddCircle.fourierCoeff _ n : ℂ³) 2 =
      AddCircle.fourierCoeff (toCircle L fun s ↦ (meanPrimitive L φ s : ℂ)) n
    rw [coefficient_component hz.smooth.continuous hz.periodic, NormalKernel.fourierCoeff_meanPrimitive hφ]
    by_cases hn : n = 0 <;> simp [primitiveSymbol, hn, complexTriple]

end GPFilament.Coordinate
