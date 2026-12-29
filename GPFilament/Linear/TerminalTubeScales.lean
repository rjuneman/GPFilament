/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
import GPFilament.Approximation.CurveStepBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Small-parameter margins for the terminal tube -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace GPFilament.TerminalTube

theorem pow_log_small {a : ℝ} (ha : 0 < a) (C : ℝ) (p : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ η > 0, ∀ ε ∈ Ioo 0 η, C * |Real.log ε| ^ p * ε ^ a ≤ b := by
  have H := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (p : ℝ)
    (s := -a) (by linarith)).tendsto_div_nhds_zero.const_mul C
  have hLim : Tendsto (fun ε : ℝ ↦ C * |Real.log ε| ^ p * ε ^ a) (𝓝[>] 0) (𝓝 0) := by
    rw [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    simp only [Real.rpow_natCast, Real.rpow_neg hε.le, div_inv_eq_mul, mul_assoc]
  obtain ⟨η,hη,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hLim.eventually_lt_const hb)
  exact ⟨η,hη,fun ε he ↦ (h he).le⟩

theorem fast_time_cost {L T r₀ ρ₁ G : ℝ} {N : ℕ → ℝ} {b : ℝ → Background} {S : StageSetting} {m : ℕ}
    (hS : IsStageSetting L T r₀ ρ₁ N b m G S) :
    0 < S.c ∧ 1 ≤ |Real.log S.ε| ∧ S.c⁻¹ ≤ 2 * S.ε⁻¹ := by
  obtain ⟨hc,_,he,he',_,hInv,hLog,_⟩ := CurveStep.curve_scales hS
  have hlog : 1 ≤ |Real.log S.ε| := (inv_le_one₀ (abs_pos.mpr (Real.log_neg he he').ne)).mp hLog.2
  have hSqrt : Real.sqrt 2 ≤ 2 := by norm_num
  have h₂ : S.ε ≤ 2 * S.c := by
    unfold StageSetting.c
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (show 0 < Real.sqrt 2 by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hSqrt he.le, mul_le_mul_of_nonneg_left hlog he.le]
  refine ⟨hc,hlog,?_⟩
  have H := inv_anti₀ he h₂
  rw [mul_inv_rev] at H
  have h' := mul_le_mul_of_nonneg_right H (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end GPFilament.TerminalTube
