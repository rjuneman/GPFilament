/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Construction
public import GPFilament.Linear.TerminalTubeScales

/-! # The common logarithmic reserve and the terminal residual power -/

@[expose] public noncomputable section

open Set

namespace GPFilament.Approximation

theorem log_reserve (H : ℝ) (hH : 0 ≤ H) (p : ℕ) :
    ∃ η > 0, ∀ {ε}, ε ∈ Ioo 0 η → ε ≤ 1 → 1 ≤ |Real.log ε| →
      H*|Real.log ε|^p*ε^(1/4:ℝ) ≤ 1 ∧ H*|Real.log ε|^p*ε ≤ |Real.log ε|⁻¹ := by
  obtain ⟨η,hη,h⟩ := TerminalTube.pow_log_small (a := 1/4) (by norm_num)
    H (p+1) (b := 1) zero_lt_one
  refine ⟨η,hη,?_⟩
  intro ε he he₁ hLog
  have H' := h ε he
  have hL : 0 < |Real.log ε| := zero_lt_one.trans_le hLog
  have hεpow : ε ≤ ε^(1/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge he.1 he₁ (by norm_num)
  refine ⟨?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLog (Nat.le_succ p)) hH) (Real.rpow_nonneg he.1.le _)).trans H'
  · rw [← one_div,le_div_iff₀ hL]
    calc
      _ = H*|Real.log ε|^(p+1)*ε := by rw [pow_succ]; ring
      _ ≤ H*|Real.log ε|^(p+1)*ε^(1/4:ℝ) := mul_le_mul_of_nonneg_left hεpow (by positivity)
      _ ≤ 1 := H'

theorem log_growth {C G ε D J : ℝ} {p q i : ℕ}
    (hG : 1 ≤ G) (hGdef : G = C*|Real.log ε|^p)
    (hJ : J ≤ D) (hD : 0 ≤ D) (hi : i ≤ q) :
    J*G^i ≤ (D*(max 1 |C|)^q)*|Real.log ε|^(p*q) := by
  calc
    _ ≤ D*G^q := mul_le_mul hJ (pow_le_pow_right₀ hG hi) (by positivity) hD
    _ ≤ D*((max 1 |C|)*|Real.log ε|^p)^q := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans hG) (by rw [hGdef]; gcongr; exact (le_abs_self C).trans (le_max_right _ _)) _) hD
    _ = _ := by rw [mul_pow,← pow_mul, mul_assoc]

theorem residual_power {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) {K N : ℕ} {M : ℝ}
    (hK : M + N + 4 ≤ (K+5)/4)
    {A : ℝ} (hA : 0 ≤ A) :
    A*ε^((K+5)/4:ℝ) / ε^(N+2) ≤ A*ε^M := by
  have hn : M + ((N+2:ℕ):ℝ) ≤ ((K:ℝ)+5)/4 := by
    push_cast
    linarith
  apply (div_le_iff₀ (pow_pos he _)).mpr
  calc
    _ ≤ A*ε^(M+((N+2:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he he₁ hn) hA
    _ = _ := by rw [Real.rpow_add he,Real.rpow_natCast,mul_assoc]

end GPFilament.Approximation
