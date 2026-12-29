/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseCompactCurry
public import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import all Mathlib.Analysis.Normed.Module.Multilinear.Curry
import all Mathlib.Analysis.Normed.Operator.NormedSpace
import all Mathlib.Analysis.Normed.Operator.Basic

/-! # Smooth evaluation of bounded spatial jets -/

@[expose] public section

open Set Filter Function Metric
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

variable {E X F M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [AddCommGroup M] [Module ℝ M]

local notation "Jet" j => (X [×j]→L[ℝ] F)

private def uncurryEvaluation (j : ℕ) :
    (E →L[ℝ] Jet (j + 1)) →L[ℝ] (X →L[ℝ] E →L[ℝ] Jet j) :=
  (ContinuousLinearMap.flipₗᵢ ℝ E X (Jet j)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (ContinuousLinearMap.compL ℝ E (Jet (j + 1)) (X →L[ℝ] Jet j)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => X) F).toContinuousLinearEquiv))

private theorem uncurryEvaluation_apply (j : ℕ) (J : E →L[ℝ] Jet (j + 1)) (v : X) (h : E) :
    uncurryEvaluation (E := E) (X := X) (F := F) j J v h = (J h).curryLeft v := rfl

/-- Operator norm differentiability follows from two additional uniform spatial jet bounds. -/
theorem contDiffOn_evaluation_of_dense_jets (e : M →ₗ[ℝ] E) (he : DenseRange e)
    (u : M → X → F) (hu : ∀ h, ContDiff ℝ ∞ (u h)) {S B : ℝ} (hB : 0 ≤ B)
    (n : ℕ) (J : (j : ℕ) → X → E →L[ℝ] Jet j)
    (hJ : ∀ j ≤ n + 2, ∀ x ∈ ball (0 : X) S, ∀ h, J j x (e h) = iteratedFDeriv ℝ j (u h) x)
    (hb : ∀ j ≤ n + 2, ∀ x ∈ ball (0 : X) S, ∀ h,
      ‖iteratedFDeriv ℝ j (u h) x‖ ≤ B * ‖e h‖) :
    ContDiffOn ℝ n (J 0) (ball (0 : X) S) := by
  let V := ball (0 : X) S
  have hV : Convex ℝ V := convex_ball _ _
  have hVo : IsOpen V := isOpen_ball
  have hder {j : ℕ} (hj : j + 2 ≤ n + 2) {x : X} (hx : x ∈ V) :
      HasFDerivWithinAt (J j) (uncurryEvaluation (E := E) (X := X) (F := F) j (J (j + 1) x)) V x := by
    have hhas (h : M) (l : ℕ) (y : X) :
        HasFDerivAt (iteratedFDeriv ℝ l (u h)) ((iteratedFDeriv ℝ (l + 1) (u h) y).curryLeft) y := by
      have h' := (((hu h).differentiable_iteratedFDeriv (m := l) (by simp)) y).hasFDerivAt
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      convert h' using 1
      exact LinearIsometryEquiv.apply_symm_apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (l + 1) => X) F) _
    have hnorm (h : M) (l : ℕ) (hl : l + 1 ≤ n + 2) (y : X) (hy : y ∈ V) :
        ‖(iteratedFDeriv ℝ (l + 1) (u h) y).curryLeft‖ ≤ B * ‖e h‖ := by
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact hb _ hl y hy h
    have hjetLip (h : M) (y : X) (hy : y ∈ V) :
        ‖iteratedFDeriv ℝ (j + 1) (u h) y - iteratedFDeriv ℝ (j + 1) (u h) x‖ ≤
          B * ‖e h‖ * ‖y - x‖ :=
      hV.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => (hhas h (j + 1) z).hasFDerivWithinAt) (fun z hz => hnorm h (j + 1) hj z hz) hx hy
    apply HasFDerivWithinAt.of_isLittleO (𝕜 := ℝ) (E := X) (F := E →L[ℝ] Jet j)
      (f := J j) (f' := uncurryEvaluation (E := E) (X := X) (F := F) j (J (j + 1) x)) (s := V) (x := x)
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let r := ε / (B + 1)
    have hr : 0 < r := div_pos hε (by linarith)
    let W := V ∩ ball x r
    have hW : Convex ℝ W := hV.inter (convex_ball _ _)
    have hxW : x ∈ W := ⟨hx, mem_ball_self hr⟩
    filter_upwards [inter_mem_nhdsWithin V (ball_mem_nhds x hr)] with y hy
    have hyW : y ∈ W := hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    apply isClosed_property he
      (isClosed_le (ContinuousLinearMap.continuous _ |>.norm) (continuous_const.mul continuous_norm))
    intro h
    change ‖J j y (e h) - J j x (e h) - uncurryEvaluation (E := E) (X := X) (F := F) j (J (j + 1) x) (y - x) (e h)‖ ≤ _
    rw [uncurryEvaluation_apply, hJ j (by omega) y hyW.1 h, hJ j (by omega) x hx h, hJ (j + 1) (by omega) x hx h]
    let L := (iteratedFDeriv ℝ (j + 1) (u h) x).curryLeft
    let F₀ (z : X) := iteratedFDeriv ℝ j (u h) z - L z
    have hd (z : X) (hz : z ∈ W) :
        HasFDerivWithinAt F₀ ((iteratedFDeriv ℝ (j + 1) (u h) z).curryLeft - L) W z :=
      ((hhas h j z).sub L.hasFDerivAt).hasFDerivWithinAt
    have hd' (z : X) (hz : z ∈ W) :
        ‖(iteratedFDeriv ℝ (j + 1) (u h) z).curryLeft - L‖ ≤ ε * ‖e h‖ := by
      have hn : ‖z - x‖ ≤ r := by simpa [dist_eq_norm] using (mem_ball.mp hz.2).le
      calc
        _ = ‖iteratedFDeriv ℝ (j + 1) (u h) z - iteratedFDeriv ℝ (j + 1) (u h) x‖ := by
          let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => X) F
          change ‖C (iteratedFDeriv ℝ (j + 1) (u h) z) - C (iteratedFDeriv ℝ (j + 1) (u h) x)‖ = _
          exact (congrArg norm (map_sub C.toLinearEquiv.toLinearMap _ _).symm).trans (C.norm_map _)
        _ ≤ B * ‖e h‖ * ‖z - x‖ := hjetLip h z hz.1
        _ ≤ ε * ‖e h‖ := by
          have hr' : B * r ≤ ε := by
            dsimp [r]
            rw [← mul_div_assoc]
            exact (div_le_iff₀ (show 0 < B + 1 by linarith)).2 (by nlinarith)
          calc
            _ ≤ B * ‖e h‖ * r := mul_le_mul_of_nonneg_left hn (by positivity)
            _ = B * r * ‖e h‖ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right hr' (norm_nonneg _)
    have hnorm := hW.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hd' hxW hyW
    have hre : F₀ y - F₀ x = iteratedFDeriv ℝ j (u h) y - iteratedFDeriv ℝ j (u h) x - L (y - x) := by
      dsimp [F₀]
      rw [map_sub]
      abel
    rw [hre] at hnorm
    simpa only [L, Pi.mul_apply, mul_right_comm ε] using hnorm
  have h (k j : ℕ) (hkj : k + j ≤ n) : ContDiffOn ℝ k (J j) V := by
    induction k generalizing j with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (hder (by omega) hx).continuousWithinAt
    | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hVo.uniqueDiffOn]
      exact ⟨by simp, _, (uncurryEvaluation (E := E) (X := X) (F := F) j).contDiff.comp_contDiffOn (ih (j + 1) (by omega)),
        fun x hx => hder (by omega) hx⟩
  exact h n 0 (by omega)

/-- Extension along a dense source jet map preserves the smooth spatial evaluation operators. -/
theorem contDiffOn_extendOfNorm_evaluation (e : M →ₗ[ℝ] E) (he : DenseRange e)
    (u : M → X → F) (hu : ∀ h, ContDiff ℝ ∞ (u h)) {S B : ℝ} (hB : 0 ≤ B)
    (n : ℕ) [∀ j : ℕ, CompleteSpace (Jet j)] (J : (j : ℕ) → X → M →ₗ[ℝ] Jet j)
    (hJ : ∀ j ≤ n + 2, ∀ x ∈ ball (0 : X) S, ∀ h, J j x h = iteratedFDeriv ℝ j (u h) x)
    (hb : ∀ j ≤ n + 2, ∀ x ∈ ball (0 : X) S, ∀ h, ‖J j x h‖ ≤ B * ‖e h‖) :
    ContDiffOn ℝ n (fun x => (J 0 x).extendOfNorm e) (ball (0 : X) S) := by
  let L (j : ℕ) (x : X) := (J j x).extendOfNorm e
  have heq (j : ℕ) (hj : j ≤ n + 2) (x : X) (hx : x ∈ ball (0 : X) S) (h : M) :
      L j x (e h) = iteratedFDeriv ℝ j (u h) x :=
    (LinearMap.extendOfNorm_eq (f := J j x) (e := e) he ⟨B, hb j hj x hx⟩ h).trans (hJ j hj x hx h)
  have he' (j : ℕ) (hj : j ≤ n + 2) (x : X) (hx : x ∈ ball (0 : X) S) (h : M) :
      ‖iteratedFDeriv ℝ j (u h) x‖ ≤ B * ‖e h‖ := by rw [← hJ j hj x hx h]; exact hb j hj x hx h
  exact contDiffOn_evaluation_of_dense_jets (S := S) (B := B) e he u hu hB n L heq he'

end GPFilament
