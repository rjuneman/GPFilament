/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.ComplexNormal
public import GPFilament.Curve.Kernels

/-! # Matrix operations for the bounded normal-field remainder -/

@[expose] public section

open Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndR" => (ℝ² →L[ℝ] ℝ²)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

/-- Form an operator on the complex normal plane from its two columns. -/
def complexColumns (v w : ℂ²) : EndC :=
  (EuclideanSpace.proj 0 : ℂ² →L[ℂ] ℂ).smulRight v + (EuclideanSpace.proj 1 : ℂ² →L[ℂ] ℂ).smulRight w

theorem complexColumns_apply (v w x : ℂ²) : complexColumns v w x = x 0 • v + x 1 • w := rfl

/-- Complex-linear extension of a real normal-plane endomorphism. -/
def complexEnd : EndR →L[ℝ] EndC :=
  (show EndR →ₗ[ℝ] EndC from
    { toFun := fun A => complexColumns (complexComponents (A !₂[1, 0])) (complexComponents (A !₂[0, 1]))
      map_add' := fun A B => by
        ext x : 1
        simp only [complexColumns_apply, add_apply, map_add, smul_add]
        abel
      map_smul' := fun r A => by
        ext x : 1
        simp only [complexColumns_apply, smul_apply, map_smul, smul_add, RingHom.id_apply]
        rw [smul_comm (x 0) r, smul_comm (x 1) r] }).toContinuousLinearMap

theorem complexEnd_complexComponents (A : EndR) (x : ℝ²) :
    complexEnd A (complexComponents x) = complexComponents (A x) := by
  have hx : x 0 • (!₂[1, 0] : ℝ²) + x 1 • !₂[0, 1] = x := by
    ext i
    fin_cases i <;> simp
  conv_rhs => rw [← hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  change complexColumns (complexComponents (A !₂[1, 0])) (complexComponents (A !₂[0, 1])) (complexComponents x) = _
  rw [complexColumns_apply, complexComponents_apply, complexComponents_apply]
  rfl

theorem complexEnd_rotR : complexEnd rotR = rotC := by
  ext x j
  change (complexColumns (complexComponents (rotR !₂[1, 0])) (complexComponents (rotR !₂[0, 1])) x) j = _
  fin_cases j
  · change (complexColumns _ _ x) 0 = rotC x 0
    rw [rotC_apply_zero, complexColumns_apply]
    change x 0 * complexComponents (rotR !₂[1, 0]) 0 + x 1 * complexComponents (rotR !₂[0, 1]) 0 = -x 1
    simp [complexComponents_apply, rotR_apply]
  · change (complexColumns _ _ x) 1 = rotC x 1
    rw [rotC_apply_one, complexColumns_apply]
    change x 0 * complexComponents (rotR !₂[1, 0]) 1 + x 1 * complexComponents (rotR !₂[0, 1]) 1 = x 0
    simp [complexComponents_apply, rotR_apply]

variable {L : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem exists_shiftMatrix (a : ℝ) :
    ∃ R : OpMatrix ℂ², (∀ b : ℝ, OpMatrix.IsTranslate L b R R) ∧
      ∀ w : ℤ → ℂ², ∀ n : ℤ, R.apply w n = AddCircle.fourier n (a : AddCircle L) • w n := by
  obtain ⟨D, hd₀, hd, _⟩ := OpMatrix.exists_diagonal (F := ℂ²)
  let d : lp (fun _ : ℤ => EndC) ⊤ := OpMatrix.boundedRow
    (fun n => (AddCircle.fourier n (a : AddCircle L)) • ContinuousLinearMap.id ℂ ℂ²) (C := 1) (fun n => by
      rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
      exact ContinuousLinearMap.norm_id_le)
  refine ⟨D d, ?_, ?_⟩
  · intro b j k
    by_cases hj : j = 0
    · subst j
      simp
    · rw [hd _ _ _ hj, smul_zero]
  · intro w n
    unfold OpMatrix.apply
    rw [tsum_eq_single 0]
    · rw [sub_zero, hd₀, OpMatrix.boundedRow_apply, smul_apply, ContinuousLinearMap.id_apply]
    · intro j hj
      rw [hd _ _ _ hj, zero_apply]

theorem exists_liftDiagonal :
    ∃ R : OpMatrix ℂ², (∀ b : ℝ, OpMatrix.IsTranslate L b R R) ∧
      ∀ w : ℤ → ℂ², ∀ n : ℤ, R.apply w n =
        if n = 0 then !₂[0, w 0 0] else !₂[((L : ℂ) / (2 * Real.pi * Complex.I * n)) * w n 0, 0] := by
  obtain ⟨D, hd₀, hd, _⟩ := OpMatrix.exists_diagonal (F := ℂ²)
  let A := complexColumns !₂[0, 1] 0
  let B := complexColumns !₂[1, 0] 0
  let c (n : ℤ) := (L : ℂ) / (2 * Real.pi * Complex.I * n)
  have hL : 0 < L := Fact.out
  have hc (n : ℤ) (hn : n ≠ 0) : ‖c n‖ ≤ L / (2 * Real.pi) := by
    have hpos : (0 : ℤ) < |n| := abs_pos.mpr hn
    have hin : (1 : ℤ) ≤ |n| := by omega
    have hi : 1 ≤ |(n : ℝ)| := by exact_mod_cast hin
    simp only [c, norm_div, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      Complex.norm_intCast, abs_of_nonneg hL.le, Complex.norm_ofNat, abs_of_nonneg Real.pi_pos.le]
    exact div_le_div_of_nonneg_left hL.le (by positivity)
      ((le_mul_iff_one_le_right (by positivity : 0 < 2 * Real.pi)).mpr hi)
  let d : lp (fun _ : ℤ => EndC) ⊤ := OpMatrix.boundedRow
    (fun n => if n = 0 then A else c n • B) (C := ‖A‖ + L / (2 * Real.pi) * ‖B‖) (fun n => by
      by_cases hn : n = 0
      · rw [ite_eq_left hn]
        exact le_add_of_nonneg_right (by positivity)
      · rw [ite_eq_right hn, norm_smul]
        exact (mul_le_mul_of_nonneg_right (hc n hn) (norm_nonneg _)).trans (le_add_of_nonneg_left (norm_nonneg _)))
  refine ⟨D d, ?_, ?_⟩
  · intro b j k
    by_cases hj : j = 0
    · subst j
      simp
    · rw [hd _ _ _ hj, smul_zero]
  · intro w n
    unfold OpMatrix.apply
    rw [tsum_eq_single 0]
    · rw [sub_zero, hd₀, OpMatrix.boundedRow_apply]
      by_cases hn : n = 0
      · subst n
        change complexColumns !₂[0, 1] 0 (w 0) = _
        rw [complexColumns_apply, smul_zero, add_zero]
        ext j
        fin_cases j <;> simp
      · simp only [ite_eq_right hn, smul_apply, B, complexColumns_apply, smul_zero, add_zero]
        ext j
        fin_cases j <;> simp [c, mul_comm]
    · intro j hj
      rw [hd _ _ _ hj, zero_apply]

end GPFilament.NormalKernel
