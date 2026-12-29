/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Inverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth cutoff for the matching disc -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped ContDiff InnerProductSpace Real Topology

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The cutoff is one through radius `7R/8` and zero from radius `15R/16`, for positive `R`. -/
def matchingCutoff (R : ℝ) (y : ℝ²) : ℝ :=
  Real.smoothTransition ((225 - 256 * (‖y‖ / R) ^ 2) / 29)

/-- The source bounds on the matching disc from Lemma 5.3. -/
structure IsMatchingSource (w : ℝ → ℝ) (R : ℝ) (n : ℕ) (A : ℝ) (h : ℝ² → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ h (ball 0 R)
  core : ∀ k ≤ n, ∀ y, ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ k h y‖ ≤ A
  phase : ∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ → ‖y‖ < R →
    ‖iteratedFDeriv ℝ k (fun y ↦ (GLSolvability.psi w h y).re) y‖ ≤ A * ‖y‖ ^ (-2 - k : ℝ) * (1 + Real.log ‖y‖) ^ 2
  amplitude : ∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ → ‖y‖ < R →
    ‖iteratedFDeriv ℝ k (fun y ↦ (GLSolvability.psi w h y).im) y‖ ≤ A * ‖y‖ ^ (-1 - k : ℝ) * (1 + Real.log ‖y‖) ^ 2

namespace Matching

theorem cutoff_smooth (R : ℝ) : ContDiff ℝ ∞ (matchingCutoff R) := by
  have h : ContDiff ℝ ∞ (fun y : ℝ² ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have h' : (fun y : ℝ² ↦ (‖y‖ / R) ^ 2) = fun y ↦ ‖y‖ ^ 2 / R ^ 2 :=
    funext fun _ ↦ div_pow _ _ _
  unfold matchingCutoff
  simp_rw [show ∀ y : ℝ², (‖y‖ / R) ^ 2 = ‖y‖ ^ 2 / R ^ 2 from congrFun h']
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_const.mul (h.div_const _))).div_const _)

theorem cutoff_one {R : ℝ} (hR : 0 < R) {y : ℝ²} (hy : ‖y‖ ≤ 7 / 8 * R) :
    matchingCutoff R y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hq : ‖y‖ / R ≤ 7 / 8 := (div_le_iff₀ hR).mpr hy
  have hs := pow_le_pow_left₀ (div_nonneg (norm_nonneg y) hR.le) hq 2
  linarith

theorem cutoff_zero {R : ℝ} (hR : 0 < R) {y : ℝ²} (hy : 15 / 16 * R ≤ ‖y‖) :
    matchingCutoff R y = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hq : 15 / 16 ≤ ‖y‖ / R := (le_div_iff₀ hR).mpr hy
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15 / 16) hq 2
  linarith

theorem source_nonneg {w : ℝ → ℝ} {R A : ℝ} {n : ℕ} {h : ℝ² → ℂ}
    (hh : IsMatchingSource w R n A h) : 0 ≤ A :=
  (norm_nonneg _).trans (hh.core 0 (Nat.zero_le n) 0 (by simp))

end Matching

/-- The matching source with smooth cutoff and extension by zero. -/
theorem exists_matchingSource {R : ℝ} (hR : 0 < R) {h : ℝ² → ℂ}
    (hh : ContDiffOn ℝ ∞ h (ball 0 R)) :
    ∃ g : planarSource, ∀ y, (g : ℝ² → ℂ) y = -(matchingCutoff R y : ℂ) * h y := by
  let f (y : ℝ²) := -(matchingCutoff R y : ℂ) * h y
  have hf : ContDiffOn ℝ ∞ f (ball 0 R) :=
    ((Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)).neg.contDiffOn).mul hh
  have hz : ∀ x : ℝ², 15 / 16 * R ≤ ‖x‖ → f x = 0 := by
    intro x hx
    simp [f, Matching.cutoff_zero hR hx]
  have hs : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : ‖x‖ < R
    · have hm : x ∈ ball (0 : ℝ²) R := mem_ball_zero_iff.mpr hx
      exact (hf x hm).contDiffAt (isOpen_ball.mem_nhds hm)
    · have hlt : 15 / 16 * R < ‖x‖ := by linarith [le_of_not_gt hx]
      have he : f =ᶠ[𝓝 x] fun _ ↦ (0:ℂ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with y hy
        exact hz y hy.le
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hcs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ²) (15 / 16 * R))
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    by_contra hn
    exact (mem_support.mp hx) (hz x (le_of_not_ge hn))
  exact ⟨⟨f,hs,hcs⟩,fun _ ↦ rfl⟩

end GPFilament

end
