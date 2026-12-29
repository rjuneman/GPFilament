/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeScales

/-! # A common logarithmic gate for the final-stage estimates -/

@[expose] public noncomputable section

open Set

namespace GPFilament.TerminalTube

theorem terminal_gate (p P u : ℕ) (C D : ℝ) (hD : 0 ≤ D) :
    ∃ η > 0, ∀ ε ∈ Ioo 0 η, 1 ≤ |Real.log ε| →
      let G := C*|Real.log ε|^p
      1 ≤ G → D*(1+G^(u+2)+|Real.log ε|^(P+1))*ε^(1/16:ℝ) ≤ 1 := by
  let k := max (p*(u+2)) (P+1)
  let A := D*(2+|C|^(u+2))
  obtain ⟨η,hη,h⟩ := pow_log_small (a := 1/16) (by norm_num) A k (show (0:ℝ)<1 by norm_num)
  refine ⟨η,hη,?_⟩
  intro ε hε hlog G hG
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (zero_le_one.trans hG)
    (pow_pos (zero_lt_one.trans_le hlog) _)
  have he : G^(u+2) ≤ |C|^(u+2)*|Real.log ε|^k := by
    unfold G
    rw [mul_pow,← pow_mul,abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_left _ _)) (by positivity)
  have hℓ := pow_le_pow_right₀ hlog (show P+1 ≤ k from le_max_right _ _)
  have hK : 1 ≤ |Real.log ε|^k := one_le_pow₀ hlog
  refine le_trans ?_ (h ε hε)
  change D*(1+G^(u+2)+|Real.log ε|^(P+1))*ε^(1/16:ℝ) ≤
    D*(2+|C|^(u+2))*|Real.log ε|^k*ε^(1/16:ℝ)
  have hlhs : 1+G^(u+2)+|Real.log ε|^(P+1) ≤ (2+|C|^(u+2))*|Real.log ε|^k := by
    linarith only [he,hℓ,hK]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlhs hD)
    (Real.rpow_nonneg hε.1.le _)).trans_eq (by ring)

theorem gate_factors {ε G D : ℝ} {u P : ℕ} (hε : 0 < ε) (he₁ : ε ≤ 1)
    (hG : 1 ≤ G) (hlog : 1 ≤ |Real.log ε|) (hD : 0 ≤ D)
    (h : D*(1+G^(u+2)+|Real.log ε|^(P+1))*ε^(1/16:ℝ) ≤ 1) :
    let V := 1+G^(u+2)+|Real.log ε|^(P+1)
    (∀ a : ℝ, 1/16 ≤ a → D*V*ε^a ≤ 1) ∧
    1 ≤ V ∧ G ≤ V ∧ G^2 ≤ V ∧ G^u ≤ V ∧
    |Real.log ε| ≤ V ∧ |Real.log ε|^P ≤ V := by
  intro V
  have hg₀ := pow_nonneg (zero_le_one.trans hG) (u+2)
  have hl₀ := pow_nonneg (abs_nonneg (Real.log ε)) (P+1)
  have hg (j : ℕ) (hj : j ≤ u+2) : G^j ≤ V :=
    (pow_le_pow_right₀ hG hj).trans (by dsimp only [V]; linarith only [hl₀])
  have hl (j : ℕ) (hj : j ≤ P+1) : |Real.log ε|^j ≤ V :=
    (pow_le_pow_right₀ hlog hj).trans (by dsimp only [V]; linarith only [hg₀])
  have hV : 1 ≤ V := by dsimp only [V]; linarith only [hg₀,hl₀]
  refine ⟨fun a ha ↦ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hε he₁ ha) (mul_nonneg hD (zero_le_one.trans hV))).trans h,
      hV, ?_,hg 2 (by omega),hg u (by omega),?_,hl P (by omega)⟩
  · simpa only [pow_one] using hg 1 (by omega)
  · simpa only [pow_one] using hl 1 (by omega)

theorem gate_split {ε D V a b A : ℝ} (hε : 0 < ε)
    (hA : A ≤ D*V) (h : D*V*ε^a ≤ 1) : A*ε^(a+b) ≤ ε^b := by
  rw [Real.rpow_add hε,← mul_assoc]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hε.le _) ((mul_le_mul_of_nonneg_right hA
    (Real.rpow_nonneg hε.le _)).trans h)

end GPFilament.TerminalTube
