/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeCoreProfiles
public import GPFilament.Linear.TerminalTubePieces
public import GPFilament.Linear.TerminalTubeGate

/-! # The uniform core estimate from the slow and fast profile sizes -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "H" => ℝ × ℝ²
local notation "U" => Set.prod (univ : Set ℝ) (ball (0 : ℝ²) 9)

theorem core_budget {ε A B C D E V : ℝ} (hε : 0 < ε) (he₁ : ε ≤ 1) (hlog : 1 ≤ |Real.log ε|)
    (hA : 0 ≤ A) (_hB : 0 ≤ B) (_hC : 0 ≤ C) (_hD : 0 ≤ D) (hE : 1 ≤ E) (hV : 1 ≤ V)
    (hBV : B ≤ V) (hCV : C ≤ V) (hDV : D ≤ V) (hℓ : |Real.log ε| ≤ V)
    (hGate : (32*E*(A+2))*V*ε^(1/8:ℝ) ≤ 1) :
    let a := (A+1)*ε*|Real.log ε|
    let b := ε^(1/8:ℝ)/(2*E)
    A*ε*|Real.log ε| + B*ε^2 + C*ε^(9/4:ℝ) ≤ a ∧
    A*ε*|Real.log ε| + B*ε^2 + C*ε^(5/4:ℝ) ≤ a ∧
    A*ε*|Real.log ε| + B*ε^2 + C*ε^(1/4:ℝ) ≤ b ∧
    D*ε^2 ≤ a ∧ 3*D*ε^(5/4:ℝ) ≤ a ∧ 6*D*ε^(1/4:ℝ) ≤ b ∧
    a ≤ E⁻¹ ∧ b ≤ E⁻¹ ∧ E*(a+a+b) ≤ ε^(1/8:ℝ) := by
  intro a b
  have hE₀ := zero_lt_one.trans_le hE
  have hℓ₀ := zero_lt_one.trans_le hlog
  let W := (32*E*(A+2))*V
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hpow (d : ℝ) (hd : 1/8 ≤ d) : W*ε^d ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε he₁ hd) hW).trans hGate
  have hpos : 0 ≤ ε^(1/8:ℝ) := Real.rpow_nonneg hε.le _
  have small (K : ℝ) (hK : K ≤ W) {d f : ℝ} (hdf : 1/8 ≤ d-f) : K*ε^d ≤ ε^f := by
    have HH := gate_split (V := V) (D := 32*E*(A+2)) (a := d-f) (b := f) hε hK (hpow (d-f) hdf)
    simpa only [sub_add_cancel] using HH
  have hWV : 32*V ≤ W := by
    dsimp only [W]
    have HH := mul_le_mul_of_nonneg_right (show 1 ≤ E*(A+2) by
      exact (le_mul_of_one_le_left (show 0 ≤ A+2 by positivity) hE).trans' (by linarith))
      (show 0 ≤ 32*V by positivity)
    nlinarith only [HH]
  have hVε : V*ε^(5/4:ℝ) ≤ ε/4 := by
    have hh := small (4*V) (by linarith only [hWV,hV]) (d := 5/4) (f := 1) (by norm_num)
    rw [Real.rpow_one] at hh
    linarith only [hh]
  have hVε₂ : V*ε^2 ≤ ε/4 := by
    rw [← Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε he₁
      (by norm_num : (5/4:ℝ) ≤ (2:ℕ))) (show 0 ≤ V by linarith)).trans hVε
  have hC₀ : C*ε^(9/4:ℝ) ≤ ε/4 := by
    refine (mul_le_mul hCV (Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num : (5/4:ℝ) ≤ 9/4))
      (by positivity) (show 0 ≤ V by linarith)).trans hVε
  have hC₁ : C*ε^(5/4:ℝ) ≤ ε/4 :=
    (mul_le_mul_of_nonneg_right hCV (by positivity)).trans hVε
  have hB₀ : B*ε^2 ≤ ε/4 := (mul_le_mul_of_nonneg_right hBV (by positivity)).trans hVε₂
  have hD₀ : D*ε^2 ≤ ε/4 := (mul_le_mul_of_nonneg_right hDV (by positivity)).trans hVε₂
  have hD₁ : D*ε^(5/4:ℝ) ≤ ε/4 :=
    (mul_le_mul_of_nonneg_right hDV (by positivity)).trans hVε
  have hεℓ := mul_le_mul_of_nonneg_left hlog hε.le
  have coeff : 16*E*(A+1)*V ≤ W := by
    dsimp only [W]
    have hh := mul_le_mul_of_nonneg_right (show 16*(A+1) ≤ 32*(A+2) by linarith only [hA])
      (show 0 ≤ E*V by positivity)
    nlinarith only [hh]
  have h_a : 8*E*a ≤ ε^(1/8:ℝ) := by
    have hh := small (8*E*(A+1)*V) (by
      have h := mul_nonneg (show 0 ≤ 8*E*(A+1) by positivity) (show 0 ≤ V by linarith)
      nlinarith only [coeff,h]) (d := 1) (f := 1/8) (by norm_num)
    rw [Real.rpow_one] at hh
    have h := mul_le_mul_of_nonneg_left hℓ (show 0 ≤ 8*E*(A+1)*ε by positivity)
    dsimp only [a]
    nlinarith only [hh,h]
  have h_εq : ε ≤ ε^(1/4:ℝ) := by
    calc
      _ = ε^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num)
  have h_ε₂q : ε^2 ≤ ε^(1/4:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num)
  have h_b : (A+2)*V*ε^(1/4:ℝ) ≤ b := by
    apply (le_div_iff₀ (by positivity : 0 < 2*E)).mpr
    have hK : 2*E*(A+2)*V ≤ W := by
      dsimp only [W]
      have h := mul_nonneg (show 0 ≤ E*(A+2) by positivity) (show 0 ≤ V by linarith)
      nlinarith only [h]
    have h := small (2*E*(A+2)*V) hK (d := 1/4) (f := 1/8) (by norm_num)
    nlinarith only [h]
  have hDb : 6*D*ε^(1/4:ℝ) ≤ b := by
    apply (le_div_iff₀ (by positivity : 0 < 2*E)).mpr
    have hh := mul_le_mul_of_nonneg_left hDV (by positivity : 0 ≤ 12*E)
    have hK : 12*E*D ≤ W := by
      dsimp only [W]
      have e := mul_nonneg (by positivity : 0 ≤ E*A) (show 0 ≤ V by linarith)
      have e' := mul_nonneg hE₀.le (show 0 ≤ V by linarith)
      nlinarith only [hh,e,e']
    have h := small (12*E*D) hK (d := 1/4) (f := 1/8) (by norm_num)
    nlinarith only [h]
  have h_s : A*ε*|Real.log ε|+B*ε^2+C*ε^(1/4:ℝ) ≤ b := by
    refine le_trans ?_ h_b
    have hX := mul_le_mul (mul_le_mul_of_nonneg_left h_εq hA) hℓ hℓ₀.le (by positivity)
    have hY := mul_le_mul hBV h_ε₂q (by positivity) (show 0 ≤ V by linarith)
    have hZ := mul_le_mul_of_nonneg_right hCV (by positivity : 0 ≤ ε^(1/4:ℝ))
    linarith only [show A*ε*|Real.log ε| ≤ A*V*ε^(1/4:ℝ) from hX.trans_eq (by ring),
      hY,hZ,show (A+2)*V*ε^(1/4:ℝ) = A*V*ε^(1/4:ℝ) + V*ε^(1/4:ℝ) + V*ε^(1/4:ℝ) by ring]
  have hp₁ : ε^(1/8:ℝ) ≤ 1 := Real.rpow_le_one hε.le he₁ (by norm_num)
  have hEb : E*b = ε^(1/8:ℝ)/2 := by dsimp only [b]; field_simp [hE₀.ne']
  have hAnn := mul_nonneg hA (mul_nonneg hε.le hℓ₀.le)
  refine ⟨?_,?_,h_s,?_,?_,hDb,?_,?_,?_⟩
  · dsimp only [a]; nlinarith only [hC₀,hB₀,hεℓ,hε.le]
  · dsimp only [a]; nlinarith only [hC₁,hB₀,hεℓ,hε.le]
  · exact hD₀.trans (by dsimp only [a]; nlinarith only [hεℓ,hA,hε.le,hAnn])
  · dsimp only [a]
    nlinarith only [hD₁,hεℓ,hε.le,hAnn]
  · rw [← one_div]
    apply (le_div_iff₀ hE₀).mpr
    linarith only [h_a,hp₁,hpos]
  · rw [← one_div]
    apply (le_div_iff₀ hE₀).mpr
    nlinarith only [hEb,hp₁]
  · rw [show E*(a+a+b) = 2*E*a+E*b by ring]
    linarith only [h_a,hEb,hpos]

end GPFilament.TerminalTube
