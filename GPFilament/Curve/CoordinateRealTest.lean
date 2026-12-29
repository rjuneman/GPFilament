/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateMultiplicationReal
public import GPFilament.Curve.CoordinateAssemblyAction

/-! # Testing reality on smooth real directions -/

@[expose] public noncomputable section

open Function
open scoped ContDiff ENNReal Matrix

namespace GPFilament.Coordinate

open OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

theorem fourierConj_add (V W : ℤ → ℂ³) :
    fourierConj (V+W) = fourierConj V + fourierConj W :=
  funext fun _ ↦ map_add conjTriple _ _

theorem fourierConj_smul (c : ℂ) (V : ℤ → ℂ³) :
    fourierConj (c • V) = star c • fourierConj V :=
  funext fun _ ↦ conjTriple_smul_complex c _

theorem direction_splits_single (k : ℤ) (z : ℂ³) (h : k ≠ 0 → z 2 = 0) :
    ∃ (y w : ℝ → ℝ²) (β γ : ℝ), IsSmoothPeriodic L y ∧ IsSmoothPeriodic L w ∧
      directionCoeff L y β + Complex.I • directionCoeff L w γ = Pi.single k z := by
  let v (s : ℝ) := AddCircle.fourier k (s : AddCircle L) • z
  let y (s : ℝ) : ℝ² := WithLp.toLp 2 fun i : Fin 2 ↦ (v s i.castSucc).re
  let w (s : ℝ) : ℝ² := WithLp.toLp 2 fun i : Fin 2 ↦ (v s i.castSucc).im
  let E := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  have hv : IsSmoothPeriodic L v := monomial_smooth_periodic k z
  have hi (i : Fin 2) : ContDiff ℝ ∞ (fun s ↦ v s i.castSucc) :=
    ((EuclideanSpace.proj i.castSucc : ℂ³ →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv.smooth
  have hy : IsSmoothPeriodic L y := ⟨E.contDiff.comp (contDiff_pi.mpr fun i ↦
    Complex.reCLM.contDiff.comp (hi i)),fun s ↦ by unfold y; rw [hv.periodic s]⟩
  have hw : IsSmoothPeriodic L w := ⟨E.contDiff.comp (contDiff_pi.mpr fun i ↦
    Complex.imCLM.contDiff.comp (hi i)),fun s ↦ by unfold w; rw [hv.periodic s]⟩
  refine ⟨y,w,(z 2).re,(z 2).im,hy,hw,?_⟩
  let Y (s : ℝ) := complexTriple (y s) (z 2).re
  let W (s : ℝ) := complexTriple (w s) (z 2).im
  have hY : IsSmoothPeriodic L Y := complexTriple_smooth_periodic hy ⟨contDiff_const,fun _ ↦ rfl⟩
  have hW : IsSmoothPeriodic L W := complexTriple_smooth_periodic hw ⟨contDiff_const,fun _ ↦ rfl⟩
  have hsum (s : ℝ) : Y s + Complex.I • W s = v s := by
    ext i
    fin_cases i
    · change ((v s ((0 : Fin 2).castSucc)).re : ℂ) + Complex.I * ((v s ((0 : Fin 2).castSucc)).im : ℂ) =
        v s ((0 : Fin 2).castSucc)
      rw [mul_comm,Complex.re_add_im]
    · change ((v s ((1 : Fin 2).castSucc)).re : ℂ) + Complex.I * ((v s ((1 : Fin 2).castSucc)).im : ℂ) =
        v s ((1 : Fin 2).castSucc)
      rw [mul_comm,Complex.re_add_im]
    · change ((z 2).re : ℂ) + Complex.I * ((z 2).im : ℂ) = AddCircle.fourier k (s : AddCircle L) * z 2
      rw [mul_comm Complex.I,Complex.re_add_im]
      by_cases hk : k = 0
      · simp [hk]
      · simp [h hk]
  have hC : toCircle L v = toCircle L Y + Complex.I • toCircle L W := by
    apply toCircle_of_pointwise
    intro s
    rw [add_apply,smul_apply,toCircle_apply hY.smooth.continuous hY.periodic,
      toCircle_apply hW.smooth.continuous hW.periodic,hsum]
  rw [← monomial_coefficients (L := L) k z,directionCoeff_eq_coefficient hy,directionCoeff_eq_coefficient hw]
  funext n
  change KernelFourier.coefficient n (toCircle L Y) + Complex.I • KernelFourier.coefficient n (toCircle L W) =
    KernelFourier.coefficient n (toCircle L v)
  rw [hC,map_add,map_smul]

theorem realMatrix_of_direction_fields {A : Mat} (hP : composition A meanProjection = A)
    (hreal : ∀ {y : ℝ → ℝ²}, IsSmoothPeriodic L y → ∀ β,
      fourierConj (A.apply (directionCoeff L y β)) = A.apply (directionCoeff L y β)) :
    IsRealMatrix A := by
  classical
  apply realMatrix_of_single
  intro k z
  let p := modeProjection k z
  have hmean (k : ℤ) (z : ℂ³) : meanProjection.apply (Pi.single k z) = Pi.single k (modeProjection k z) := by
    funext j
    rw [meanProjection,diagonal_action]
    by_cases hj : j = k
    · simp [hj]
    · simp [hj]
  have hr (k : ℤ) (z : ℂ³) : A.apply (Pi.single k z) = A.apply (Pi.single k (modeProjection k z)) := by
    rw [← hmean,← composition_action _ _ (single_bound k z),hP]
  have hc : conjTriple p = modeProjection (-k) (conjTriple z) := by
    have H := realMatrix_action meanProjection_real (single_bound k z)
    rw [hmean,fourierConj_single,fourierConj_single,hmean] at H
    simpa [p] using congrFun H (-k)
  have hp (hk : k ≠ 0) : p 2 = 0 := by
    change modeProjection k z 2 = 0
    rw [modeProjection,ite_eq_right hk]
    exact normalIncl_last _
  obtain ⟨y,w,β,γ,hy,hw,hs⟩ := direction_splits_single (L := L) k p hp
  let Y := directionFourier (toCircle L fun s ↦ (y s,β))
  let W := directionFourier (toCircle L fun s ↦ (w s,γ))
  have hY : ⇑Y = directionCoeff L y β := funext (directionFourier_coeff hy β)
  have hW : ⇑W = directionCoeff L w γ := funext (directionFourier_coeff hw γ)
  have hAP (c : ℂ) : A.apply (directionCoeff L y β + c • directionCoeff L w γ) =
      A.apply (directionCoeff L y β) + c • A.apply (directionCoeff L w γ) := by
    funext n
    rw [← hY,← hW]
    change evaluateAction n A (Y + c • W) = evaluateAction n A Y + c • evaluateAction n A W
    rw [map_add,map_smul]
  rw [hr k z,fourierConj_single,hr (-k) (conjTriple z),← hc,← fourierConj_single,← hs,
    hAP,fourierConj_add,fourierConj_smul,hreal hy,hreal hw,
    fourierConj_add,fourierConj_smul,directionCoeff_real hy,directionCoeff_real hw,hAP]

end GPFilament.Coordinate
