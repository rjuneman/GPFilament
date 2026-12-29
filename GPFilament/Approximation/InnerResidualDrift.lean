/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerField
public import GPFilament.Phase.Residual

/-! # The angular cancellation in the first source outside the core -/

@[expose] public noncomputable section

open scoped InnerProductSpace Matrix

namespace GPFilament.InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem angular_drift (k z : ℝ²) (hz : z ≠ 0) :
    ⟪k,z⟫_ℝ • polarField z - rotPlane k = - (⟪rotPlane k,z⟫_ℝ / ‖z‖^2) • z := by
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have he := residual_norm_plane z
  ext j
  fin_cases j <;>
    simp only [innerPlane,polarField,rotPlane,Matrix.cons_val_zero,Matrix.cons_val_one,
      Fin.isValue,Fin.reduceFinMk,
      PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] <;>
    field_simp [hn] <;>
    rw [he] <;> simp <;> ring

theorem firstDrift_split {L lam ε R₁ : ℝ} {w : ℝ → ℝ} {c e₁ e₂ X : ℝ → ℝ³}
    (hL : 0 < L) (hε : 0 < ε) (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ) {y : ℝ²} (hy : y ≠ 0) :
    let k := normalCurvature lam c e₁ e₂ s
    let z := ε • y
    firstDrift L ε c e₁ e₂ X s z =
      curveDefect w L lam ε R₁ c e₁ e₂ X s -
        ((Real.log ‖y‖ + coreConstant w R₁) • rotPlane k +
          (⟪rotPlane k,y⟫_ℝ / ‖y‖^2) • y) +
      (2:ℝ) • normalComponents e₁ e₂ s
        (loopBiotSavart L c (tubePoint c e₁ e₂ s z) - biotSavartMain L lam c e₁ e₂ s z) := by
  dsimp only
  let k := normalCurvature lam c e₁ e₂ s
  let z := ε • y
  have hz : z ≠ 0 := smul_ne_zero hε.ne' hy
  have hyr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hnorm : ‖z‖ = ε*‖y‖ := by rw [norm_smul,Real.norm_of_nonneg hε.le]
  have hscale : (⟪rotPlane k,z⟫_ℝ / ‖z‖^2) • z =
      (⟪rotPlane k,y⟫_ℝ / ‖y‖^2) • y := by
    change (⟪rotPlane k,ε • y⟫_ℝ / ‖z‖^2) • (ε • y) = _
    rw [real_inner_smul_right,hnorm,smul_smul]
    congr 1
    field_simp [hε.ne',hyr.ne']
  have hl : Real.log (L*lam/‖z‖) = Real.log (L*lam/ε) - Real.log ‖y‖ := by
    rw [hnorm,← div_div,Real.log_div (div_ne_zero (mul_pos hL hf.pos).ne' hε.ne') hyr.ne']
  have H := firstDrift_eq_main_add_remainder (L := L) (ε := ε) (X := X) hf s z
  rw [H]
  change _ =
    curveDefect w L lam ε R₁ c e₁ e₂ X s -
        ((Real.log ‖y‖ + coreConstant w R₁) • rotPlane k + (⟪rotPlane k,y⟫_ℝ / ‖y‖^2) • y) +
      (2:ℝ) • normalComponents e₁ e₂ s
        (loopBiotSavart L c (tubePoint c e₁ e₂ s z) - biotSavartMain L lam c e₁ e₂ s z)
  have hAng := angular_drift k z hz
  rw [neg_smul,hscale] at hAng
  have hPol : ⟪k,z⟫_ℝ • polarField z =
      rotPlane k - (⟪rotPlane k,y⟫_ℝ / ‖y‖^2) • y := by
    have H := (sub_eq_iff_eq_add).mp hAng
    rw [H]
    abel
  change -|Real.log ε| • normalComponents e₁ e₂ s (X s) +
    (Real.log (L*lam/‖z‖)-1) • rotPlane k + ⟪k,z⟫_ℝ • polarField z + _ + _ = _
  rw [hl,hPol]
  unfold curveDefect
  change _ = -|Real.log ε| • normalComponents e₁ e₂ s (X s) +
    (Real.log (L*lam/ε)+coreConstant w R₁) • rotPlane k + _ - _ + _
  simp only [sub_smul,add_smul,one_smul]
  abel

end GPFilament.InnerField
