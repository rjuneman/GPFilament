/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.MatchingCutoff
public import GPFilament.Phase.Quantitative

/-! # Derivative bounds for a rescaled matching cutoff -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.TubeCutoff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem unit_cutoff_bound (n : ℕ) :
    ∃ B, ∀ z : ℝ², ‖iteratedFDeriv ℝ n (matchingCutoff 1) z‖ ≤ B := by
  let S := closedBall (0 : ℝ²) 1
  have hS : tsupport (matchingCutoff 1) ⊆ S := by
    refine closure_minimal (fun z hz ↦ mem_closedBall_zero_iff.mpr (le_of_not_gt fun h ↦ ?_)) isClosed_closedBall
    exact (mem_support.mp hz) (Matching.cutoff_zero zero_lt_one (by linarith))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℝ²) 1).exists_bound_of_continuousOn
    ((Matching.cutoff_smooth 1).continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ ∞)).continuousOn
  refine ⟨max B 0,fun z ↦ ?_⟩
  by_cases hz : z ∈ S
  · exact (hB z hz).trans (le_max_left _ _)
  · have hn : z ∉ support (iteratedFDeriv ℝ n (matchingCutoff 1)) :=
      fun h ↦ hz (hS (support_iteratedFDeriv_subset n h))
    rw [notMem_support.mp hn,norm_zero]
    exact le_max_right _ _

theorem cutoff_bound (k : ℕ) : ∃ B ≥ 0, ∀ {ρ : ℝ}, 0 < ρ →
    ∀ n ≤ k, ∀ z : ℝ², ‖iteratedFDeriv ℝ n (matchingCutoff ρ) z‖ ≤ B * (ρ ^ n)⁻¹ := by
  choose A hA using unit_cutoff_bound
  let B := ∑ i ∈ Finset.range (k+1), max (A i) 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  refine ⟨B,hB,?_⟩
  intro ρ hρ n hn z
  let J : ℝ² →L[ℝ] ℝ² := ρ⁻¹ • ContinuousLinearMap.id ℝ ℝ²
  have hJ : ‖J‖ ≤ ρ⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hρ.le)
    intro w
    simp [J,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
  have hscale : matchingCutoff ρ = matchingCutoff 1 ∘ J := by
    funext y
    simp [matchingCutoff,J,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,div_eq_mul_inv,mul_comm]
  have hnB : A n ≤ B := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i ↦ max (A i) 0) (fun _ _ ↦ le_max_right _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  rw [hscale,J.iteratedFDeriv_comp_right (Matching.cutoff_smooth 1) _ (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (matchingCutoff 1) (J z)‖ * ‖J‖^n := by
      simpa only [Finset.prod_const,Finset.card_fin] using
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ n (matchingCutoff 1) (J z)) (fun _ ↦ J)
    _ ≤ B * (ρ⁻¹)^n := mul_le_mul ((hA n _).trans hnB)
      (pow_le_pow_left₀ (norm_nonneg _) hJ _) (pow_nonneg (norm_nonneg _) _) hB
    _ = _ := by rw [inv_pow]

end GPFilament.TubeCutoff
