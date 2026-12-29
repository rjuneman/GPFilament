/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRealMatrices
public import GPFilament.Curve.CoordinateFrameRows
public import GPFilament.Curve.CoordinateRecovery

/-! # The reality of Fourier multiplication by a real coefficient -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ContDiff Matrix

namespace GPFilament.Coordinate

open OpMatrix KernelFourier

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

/-- A complex-linear map whose matrix has real coefficients. -/
def IsRealEnd (A : EndC) : Prop := ∀ z, conjTriple (A z) = A (conjTriple z)

theorem realColumns {v w x : ℂ³} (hv : conjTriple v = v) (hw : conjTriple w = w)
    (hx : conjTriple x = x) : IsRealEnd (columns v w x) := by
  intro z
  simp only [columns_apply,map_add,conjTriple_smul_complex,hv,hw,hx,conjTriple_apply]

theorem realEnd_sub {A B : EndC} (hA : IsRealEnd A) (hB : IsRealEnd B) : IsRealEnd (A-B) := by
  intro z
  rw [sub_apply,map_sub,hA z,hB z,sub_apply]

theorem dotTriple_real (e : Fin 3 → ℝ³) (x : ℝ³) : conjTriple (dotTriple e x) = dotTriple e x := by
  ext i
  simp [dotTriple]

theorem fourierConj_coefficient_eq (u : C(AddCircle L,ℂ³)) :
    fourierConj (AddCircle.fourierCoeff u) =
      AddCircle.fourierCoeff (fun x ↦ conjTriple (u x)) := by
  funext n
  unfold fourierConj AddCircle.fourierCoeff
  have h := (KernelFourier.circleIntegrable u.continuous).fourier_smul n
  rw [neg_neg,← conjTriple.integral_comp_comm h]
  apply integral_congr_ae
  filter_upwards with x
  rw [conjTriple_smul_complex]
  congr 1
  exact AddCircle.fourier_neg.symm

theorem fourierConj_toCircle {u : ℝ → ℂ³} (hu : Continuous u) (hp : Periodic u L) :
    fourierConj (AddCircle.fourierCoeff (toCircle L u)) =
      AddCircle.fourierCoeff (toCircle L (conjTriple ∘ u)) := by
  rw [fourierConj_coefficient_eq]
  let P := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) conjTriple
  have h : toCircle L (conjTriple ∘ u) = P (toCircle L u) := by
    exact toCircle_of_pointwise _ fun s ↦ congrArg conjTriple (toCircle_apply hu hp s)
  rw [h]
  rfl

omit [Fact (0 < L)] in
theorem monomial_smooth_periodic (k : ℤ) (z : ℂ³) :
    IsSmoothPeriodic L (fun s : ℝ ↦ AddCircle.fourier k (s : AddCircle L) • z) := by
  have hs : ContDiff ℝ ∞ (fun s : ℝ ↦ AddCircle.fourier k (s : AddCircle L)) := by
    simp_rw [AddCircle.fourier_coe_apply]
    have h : ContDiff ℝ ∞ (fun s : ℝ ↦ (2 * Real.pi * Complex.I * k : ℂ) * (s : ℂ) / (L : ℂ)) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _
    exact Complex.contDiff_exp.comp h
  exact ⟨hs.smul contDiff_const,fun s ↦ by
    rw [AddCircle.coe_add,AddCircle.coe_period,add_zero]⟩

theorem monomial_coefficients (k : ℤ) (z : ℂ³) :
    AddCircle.fourierCoeff (toCircle L fun s : ℝ ↦ AddCircle.fourier k (s : AddCircle L) • z) =
      Pi.single k z := by
  let A : ℂ →L[ℂ] ℂ³ := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  let f := ContinuousLinearMap.compLeftContinuous ℂ (AddCircle L) A (AddCircle.fourier k)
  have he : toCircle L (fun s : ℝ ↦ AddCircle.fourier k (s : AddCircle L) • z) = f :=
    toCircle_of_pointwise _ (fun _ ↦ rfl)
  rw [he]
  funext n
  have h := coefficient_map A (AddCircle.fourier (T := L) k) n
  change AddCircle.fourierCoeff f n = _ at h
  rw [h,coefficient_apply,AddCircle.fourierCoeff_fourier]
  by_cases hn : n = k <;> simp [hn,A]

theorem multiplication_real {C : ℝ → EndC} (hC : IsSmoothPeriodic L C) (hReal : ∀ s, IsRealEnd (C s)) :
    IsRealMatrix (multiplyField (L := L) C) := by
  apply realMatrix_of_single
  intro k z
  let u (s : ℝ) := AddCircle.fourier k (s : AddCircle L) • z
  let v := conjTriple ∘ u
  have hu : IsSmoothPeriodic L u := monomial_smooth_periodic k z
  have hv : IsSmoothPeriodic L v := ⟨conjTriple.contDiff.comp hu.smooth,hu.periodic.comp _⟩
  have h₀ : AddCircle.fourierCoeff (toCircle L u) = Pi.single k z := monomial_coefficients k z
  have h₁ : fourierConj (AddCircle.fourierCoeff (toCircle L u)) = AddCircle.fourierCoeff (toCircle L v) :=
    fourierConj_toCircle hu.smooth.continuous hu.periodic
  rw [← h₀,h₁,multiplyField,multiplication_action (hC.smooth.of_le (by simp)) hC.periodic hu,
    multiplication_action (hC.smooth.of_le (by simp)) hC.periodic hv]
  have hCu : IsSmoothPeriodic L (fun s ↦ C s (u s)) := by
    let E := ContinuousLinearMap.restrictScalarsIsometry ℂ ℂ³ ℂ³ ℝ ℝ
    exact ⟨(E.contDiff.comp hC.smooth).clm_apply hu.smooth,fun x ↦ by rw [hC.periodic x,hu.periodic x]⟩
  rw [fourierConj_toCircle hCu.smooth.continuous hCu.periodic]
  congr 3
  exact funext fun s ↦ hReal s (u s)

end GPFilament.Coordinate
