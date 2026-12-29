/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftBackgroundCore

/-! # The common small-scale constraints for the differentiated source estimates -/

@[expose] public noncomputable section

open Set

namespace GPFilament.LiftRate

theorem rate_small_scales (K : ℝ) : ∃ η > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ η →
    ε ≤ 1/4 ∧ ε^2*|Real.log ε| ≤ ε ∧ 1 ≤ |Real.log ε| ∧ K*ε*|Real.log ε| ≤ 1 ∧
      ε^(3/4:ℝ) ≤ 1/2 ∧ ε^(1/8:ℝ)*|Real.log ε| ≤ 1 ∧ ε*|Real.log ε|^3 ≤ 1 := by
  obtain ⟨η₁,hη₁,h₁⟩ := LiftBackground.power_log_margin (b := 0) (a := 1) (by norm_num) (max 0 K) 1
  obtain ⟨η₂,hη₂,h₂⟩ := LiftBackground.power_log_margin (b := 0) (a := 1/8) (by norm_num) 1 1
  obtain ⟨η₃,hη₃,h₃⟩ := LiftBackground.power_log_margin (b := 0) (a := 1) (by norm_num) 1 3
  let β := min (1/4) (Real.exp (-1))
  let α := min η₁ (min η₂ η₃)
  let η := min β (α/2)
  have hβ : 0 < β := lt_min (by norm_num) (Real.exp_pos _)
  have hα : 0 < α := lt_min hη₁ (lt_min hη₂ hη₃)
  refine ⟨η,lt_min hβ (half_pos hα),?_⟩
  intro ε he hη
  have he₄ : ε ≤ 1/4 := hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he₁ : ε ≤ 1 := he₄.trans (by norm_num)
  have hlog : 1 ≤ |Real.log ε| := by
    have h := Real.log_le_log he (hη.trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.log_exp] at h
    exact (by linarith : 1 ≤ -Real.log ε).trans (neg_le_abs _)
  have hsm : ε < α := (hη.trans (min_le_right _ _)).trans_lt (half_lt_self hα)
  have h₁' : K*ε*|Real.log ε| ≤ 1 := by
    have h := h₁ ε ⟨he,hsm.trans_le (min_le_left _ _)⟩
    simp only [Real.rpow_zero,Real.rpow_one,pow_one] at h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le) (abs_nonneg _)).trans h
  have h₂' : ε^(1/8:ℝ)*|Real.log ε| ≤ 1 := by
    have h := h₂ ε ⟨he,hsm.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    simpa only [Real.rpow_zero,one_mul,pow_one] using h
  have h₃' : ε*|Real.log ε|^3 ≤ 1 := by
    have h := h₃ ε ⟨he,hsm.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    simpa only [Real.rpow_zero,Real.rpow_one,one_mul] using h
  have hc : ε^2*|Real.log ε| ≤ ε := by
    have hh := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by decide : 1 ≤ 3)) he.le).trans h₃'
    rw [pow_one] at hh
    exact (by ring : ε^2*|Real.log ε| = ε*(ε*|Real.log ε|)).le.trans (mul_le_of_le_one_right he.le hh)
  have hm : ε^(3/4:ℝ) ≤ 1/2 := by
    calc
      _ ≤ ε^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
      _ = √ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ _ := (Real.sqrt_le_sqrt he₄).trans_eq (by norm_num)
  exact ⟨he₄,hc,hlog,h₁',hm,h₂',h₃'⟩

end GPFilament.LiftRate

end
