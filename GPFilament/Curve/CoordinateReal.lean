/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLift

/-! # The real involution for Fourier sequences and matrices -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ContDiff ENNReal

namespace GPFilament.Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

/-- Coordinatewise complex conjugation of three complex coordinates. -/
def conjTriple : ℂ³ →L[ℝ] ℂ³ :=
  (show ℂ³ →ₗ[ℝ] ℂ³ from
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ star (x i)
      map_add' := fun x y ↦ by
        ext i
        exact star_add _ _
      map_smul' := fun c x ↦ by
        ext i
        exact RCLike.conj_smul c _ }).toContinuousLinearMap

@[simp] theorem conjTriple_apply (x : ℂ³) (i : Fin 3) : conjTriple x i = star (x i) := rfl

@[simp] theorem conjTriple_conjTriple (x : ℂ³) : conjTriple (conjTriple x) = x := by
  ext i
  simp

@[simp] theorem conjTriple_complexTriple (y : ℝ²) (b : ℝ) : conjTriple (complexTriple y b) = complexTriple y b := by
  ext i
  fin_cases i <;> simp [complexTriple]

theorem conjTriple_smul_complex (c : ℂ) (x : ℂ³) : conjTriple (c • x) = star c • conjTriple x := by
  ext i
  simp

@[simp] theorem conjTriple_norm (x : ℂ³) : ‖conjTriple x‖ = ‖x‖ := by
  simp only [EuclideanSpace.norm_eq,conjTriple_apply,norm_star]

/-- The conjugate Fourier sequence has its frequencies reversed. -/
def fourierConj (V : ℤ → ℂ³) (n : ℤ) : ℂ³ := conjTriple (V (-n))

theorem fourierConj_involutive : Involutive fourierConj := by
  intro V
  funext n
  simp [fourierConj]

/-- Entrywise reality in the shifted-diagonal representation. -/
def IsRealMatrix (A : Mat) : Prop :=
  ∀ j k z, conjTriple (A j k z) = A (-j) (-k) (conjTriple z)

theorem realMatrix_action {A : Mat} (hA : IsRealMatrix A) {V : ℤ → ℂ³} {B : ℝ}
    (hV : ∀ n, ‖V n‖ ≤ B) :
    fourierConj (A.apply V) = A.apply (fourierConj V) := by
  funext n
  change conjTriple (∑' j, A j (-n-j) (V (-n-j))) =
    ∑' j, A j (n-j) (conjTriple (V (-(n-j))))
  rw [conjTriple.map_tsum (OpMatrix.summable_action A hV (-n)).of_norm]
  let g (j : ℤ) := A j (n-j) (conjTriple (V (-(n-j))))
  calc
    _ = ∑' j, g (-j) := by
      apply tsum_congr
      intro j
      rw [hA]
      have h : -(-n-j) = n - -j := by omega
      rw [h]
      change A (-j) (n - -j) (conjTriple (V (-n-j))) = A (-j) (n - -j) (conjTriple (V (-(n - -j))))
      rw [← h,neg_neg]
    _ = _ := (Equiv.neg ℤ).tsum_eq g

theorem fourierConj_coefficient {u : C(AddCircle L,ℂ³)} (hu : ∀ x, conjTriple (u x) = u x) :
    fourierConj (AddCircle.fourierCoeff u) = AddCircle.fourierCoeff u := by
  funext n
  unfold fourierConj AddCircle.fourierCoeff
  have h := (KernelFourier.circleIntegrable u.continuous).fourier_smul n
  rw [show -(-n) = n by omega,← conjTriple.integral_comp_comm h]
  apply integral_congr_ae
  filter_upwards with x
  rw [conjTriple_smul_complex,hu]
  congr 1
  exact AddCircle.fourier_neg.symm

theorem directionCoeff_real {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (β : ℝ) :
    fourierConj (directionCoeff L y β) = directionCoeff L y β := by
  rw [directionCoeff_eq_coefficient hy]
  apply fourierConj_coefficient
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  have hz : IsSmoothPeriodic L (fun s ↦ complexTriple (y s) β) :=
    complexTriple_smooth_periodic hy ⟨contDiff_const,fun _ ↦ rfl⟩
  rw [toCircle_apply hz.smooth.continuous hz.periodic,conjTriple_complexTriple]

end GPFilament.Coordinate
