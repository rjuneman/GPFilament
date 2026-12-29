/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateReal
public import GPFilament.Curve.CoordinateRateMean
public import GPFilament.Curve.CoordinateOperatorBlocks

/-! # Algebra of Fourier matrices preserving real fields -/

@[expose] public noncomputable section

open Function
open scoped Matrix

namespace GPFilament.Coordinate

open OpMatrix

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

theorem single_bound (k : ℤ) (z : ℂ³) (n : ℤ) :
    ‖(Pi.single k z : ℤ → ℂ³) n‖ ≤ ‖z‖ := by
  by_cases hn : n = k <;> simp [hn]

theorem fourierConj_single (k : ℤ) (z : ℂ³) :
    fourierConj (Pi.single k z : ℤ → ℂ³) = Pi.single (-k) (conjTriple z) := by
  funext n
  by_cases h : n = -k
  · subst n
    simp [fourierConj]
  · have h' : -n ≠ k := fun he ↦ h (by omega)
    simp [fourierConj,Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']

theorem realMatrix_of_single {A : Mat}
    (h : ∀ k z, fourierConj (A.apply (Pi.single k z)) = A.apply (fourierConj (Pi.single k z))) :
    IsRealMatrix A := by
  intro j k z
  have he := congrFun (h k z) (-(j+k))
  rw [fourierConj_single] at he
  change conjTriple (A.apply (Pi.single k z) (-(-(j+k)))) =
    A.apply (Pi.single (-k) (conjTriple z)) (-(j+k)) at he
  rw [neg_neg,action_single,action_single,add_sub_cancel_right,
    show -(j+k) - -k = -j by omega] at he
  exact he

theorem realMatrix_of_bounded {A : Mat}
    (h : ∀ V, (∃ B : ℝ, ∀ n, ‖V n‖ ≤ B) → fourierConj (A.apply V) = A.apply (fourierConj V)) :
    IsRealMatrix A :=
  realMatrix_of_single fun k z ↦ h _ ⟨_,single_bound k z⟩

theorem IsRealMatrix.comp {A B : Mat} (hA : IsRealMatrix A) (hB : IsRealMatrix B) :
    IsRealMatrix (composition A B) := by
  apply realMatrix_of_bounded
  rintro V ⟨C,hC⟩
  have hD (n : ℤ) : ‖fourierConj V n‖ ≤ C := by simpa [fourierConj] using hC (-n)
  rw [composition_action _ _ hC,composition_action _ _ hD,realMatrix_action hA (apply_bound B hC),
    realMatrix_action hB hC]

theorem IsRealMatrix.add {A B : Mat} (hA : IsRealMatrix A) (hB : IsRealMatrix B) :
    IsRealMatrix (A+B) := by
  intro j k z
  change conjTriple (A j k z + B j k z) = A (-j) (-k) (conjTriple z) + B (-j) (-k) (conjTriple z)
  rw [map_add,hA,hB]

theorem IsRealMatrix.sub {A B : Mat} (hA : IsRealMatrix A) (hB : IsRealMatrix B) :
    IsRealMatrix (A-B) := by
  intro j k z
  change conjTriple (A j k z - B j k z) = A (-j) (-k) (conjTriple z) - B (-j) (-k) (conjTriple z)
  rw [map_sub,hA,hB]

theorem IsRealMatrix.real_smul (c : ℝ) {A : Mat} (hA : IsRealMatrix A) :
    IsRealMatrix (c • A) := by
  intro j k z
  change conjTriple (c • A j k z) = c • A (-j) (-k) (conjTriple z)
  rw [map_smul,hA]

theorem identity_real : IsRealMatrix identity :=
  realMatrix_of_bounded fun V _ ↦ by simp

theorem IsRealMatrix.inverse {A : Mat} (hA : IsRealMatrix A) (h : ‖A - identity‖ < 1) :
    IsRealMatrix (inverseNearIdentity A) := by
  let I := inverseNearIdentity A
  apply realMatrix_of_bounded
  rintro V ⟨C,hC⟩
  have hB (n : ℤ) : ‖I.apply V n‖ ≤ ‖I‖*C := apply_bound I hC n
  have hD (n : ℤ) : ‖fourierConj (I.apply V) n‖ ≤ ‖I‖*C := by simpa [fourierConj] using hB (-n)
  have he : A.apply (I.apply V) = V := by
    rw [← composition_action _ _ hC,composition_inverseNearIdentity h,identity_action]
  have hi (V : ℤ → ℂ³) {B : ℝ} (hV : ∀ n, ‖V n‖ ≤ B) : I.apply (A.apply V) = V := by
    rw [← composition_action _ _ hV,inverseNearIdentity_composition h,identity_action]
  have hC' := realMatrix_action hA hB
  rw [he] at hC'
  rw [hC',hi _ hD]

theorem meanProjection_real : IsRealMatrix meanProjection := by
  apply realMatrix_of_bounded
  intro V _
  funext n
  by_cases hn : n = 0
  · subst n
    simp [fourierConj,meanProjection_apply]
  · have hn' : -n ≠ 0 := by omega
    unfold fourierConj
    rw [meanProjection_apply,meanProjection_apply,ite_eq_right hn,ite_eq_right hn']
    ext i
    fin_cases i
    · change _ = (normalIncl (normalProj (conjTriple (V (-n))))) (0 : Fin 2).castSucc
      rw [normalIncl_apply,normalProj_apply,conjTriple_apply]
      change star (normalIncl (normalProj (V (-n))) (0 : Fin 2).castSucc) = _
      rw [normalIncl_apply,normalProj_apply]
      rfl
    · change _ = (normalIncl (normalProj (conjTriple (V (-n))))) (1 : Fin 2).castSucc
      rw [normalIncl_apply,normalProj_apply,conjTriple_apply]
      change star (normalIncl (normalProj (V (-n))) (1 : Fin 2).castSucc) = _
      rw [normalIncl_apply,normalProj_apply]
      rfl
    · simp

theorem meanBlock_real {A : Mat} (hA : IsRealMatrix A) : IsRealMatrix (meanBlock A) :=
  meanProjection_real.comp (hA.comp meanProjection_real)

theorem primitiveSymbol_real (L : ℝ) (n : ℤ) :
    star (primitiveSymbol L n) = primitiveSymbol L (-n) := by
  by_cases hn : n = 0
  · simp [hn,primitiveSymbol]
  · simp [primitiveSymbol,hn,Complex.conj_I]

theorem tangentialPrimitive_real (L : ℝ) : IsRealMatrix (tangentialPrimitive L) := by
  apply realMatrix_of_bounded
  intro V _
  funext n
  unfold fourierConj
  rw [tangentialPrimitive_apply,tangentialPrimitive_apply]
  ext i
  fin_cases i <;> simp [primitiveSymbol_real,star_mul,mul_comm]

theorem tangentMean_real : IsRealMatrix tangentMean := by
  apply realMatrix_of_bounded
  intro V _
  funext n
  unfold fourierConj
  by_cases hn : n = 0
  · subst n
    rw [tangentMean_apply,tangentMean_apply,neg_zero,ite_eq_left rfl]
    ext i
    fin_cases i <;> simp [tangentialProjection_apply]
  · rw [tangentMean_apply,tangentMean_apply,ite_eq_right hn,ite_eq_right (by omega : -n ≠ 0),map_zero]

theorem recoveryMatrix_real {A : Mat} (hA : IsRealMatrix A) : IsRealMatrix (recoveryMatrix A) :=
  identity_real.add (meanBlock_real hA)

theorem coordinateMatrix_real {A : Mat} (hA : IsRealMatrix A) (h : ‖A‖ < 1) :
    IsRealMatrix (coordinateMatrix A) :=
  (recoveryMatrix_real hA).inverse ((norm_recoveryMatrix_sub_identity A).trans_lt h)

end GPFilament.Coordinate
