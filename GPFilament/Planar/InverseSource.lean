/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.ModeGreen
public import GLSolvability.Statements.LocallyHolder
public import GLSolvability.Statements.NormStarStar
import GLSolvability.MainTheorems.TheoremB
import GLSolvability.Proof.Setup.Norms

/-! # Smooth compactly supported sources for the planar inverse -/

@[expose] public section

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The smooth sources with compact support. -/
def planarSource : Submodule ℝ (ℝ² → ℂ) where
  carrier := {h | ContDiff ℝ ∞ h ∧ HasCompactSupport h}
  add_mem' ha hb := ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' _ _ h := ⟨contDiff_const.smul h.1, h.2.smul_left⟩

namespace PlanarSource

theorem smooth (h : planarSource) : ContDiff ℝ ∞ (h : ℝ² → ℂ) := h.property.1

theorem compact (h : planarSource) : HasCompactSupport (h : ℝ² → ℂ) := h.property.2

theorem exists_support_radius (h : planarSource) : ∃ R : ℝ, 2 ≤ R ∧
    ∀ x : ℝ², R ≤ ‖x‖ → (h : ℝ² → ℂ) x = 0 := by
  obtain ⟨R, _, hR⟩ := (compact h).isBounded.exists_pos_norm_lt
  refine ⟨max 2 R, le_max_left .., fun x hx => ?_⟩
  by_contra hn
  exact not_lt_of_ge ((le_max_right ..).trans hx) (hR x (subset_tsupport _ (mem_support.mpr hn)))

theorem locallyHolder (h : planarSource) : LocallyHolder (h : ℝ² → ℂ) := by
  refine ⟨1 / 2, by norm_num, by norm_num, fun K hK => ?_⟩
  obtain ⟨R, hR, hsub⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ²) R).exists_bound_of_continuousOn
    ((smooth h).continuous_fderiv (by simp)).continuousOn
  let L : ℝ≥0 := ⟨max B 0, le_max_right ..⟩
  have hlip : LipschitzOnWith L (h : ℝ² → ℂ) (closedBall 0 R) :=
    (convex_closedBall 0 R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x _ => (smooth h).differentiable (by simp) x) (fun x hx => (hB x hx).trans (le_max_left ..))
  let D : ℝ≥0 := ⟨2 * R, by positivity⟩
  have hD (x : ℝ²) (hx : x ∈ closedBall 0 R) (y : ℝ²) (hy : y ∈ closedBall 0 R) : edist x y ≤ D := by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by
      change dist x y ≤ 2 * R
      linarith [dist_triangle_right x y (0 : ℝ²), mem_closedBall.mp hx, mem_closedBall.mp hy])
  exact ⟨_, ((holderOnWith_one.mpr hlip).of_le hD (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)).mono
    (fun x hx => mem_closedBall_zero_iff.mpr (hsub x hx).le)⟩

theorem normStarStar_lt_top (h : planarSource) {w : ℝ → ℝ} (hw : IsVortexProfile w) : normStarStar w h < ⊤ := by
  obtain ⟨R, hR, hzero⟩ := exists_support_radius h
  obtain ⟨B, hB⟩ := (compact h).exists_bound_of_continuous (smooth h).continuous
  let D := max B 0 / w 1
  have hw₁ := hw.pos zero_lt_one
  have hD : 0 ≤ D := div_nonneg (le_max_right ..) hw₁.le
  have hψ x (hx : 2 ≤ ‖x‖) : ‖psi w h x‖ ≤ D := by
    have hx₀ : 0 < ‖x‖ := by linarith
    have hwx := hw.pos hx₀
    have hl := hw.toGL.strictMonoOn.monotoneOn (show 1 ∈ Ici (0 : ℝ) from zero_le_one)
      (show ‖x‖ ∈ Ici (0 : ℝ) from hx₀.le) (show 1 ≤ ‖x‖ by linarith)
    rw [psi, norm_div, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq (norm_pos_iff.mp hx₀)]
    exact (div_le_div_of_nonneg_right ((hB x).trans (le_max_left ..)) hwx.le).trans
      (div_le_div_of_nonneg_left (le_max_right ..) hw₁ hl)
  have hbound := normStarStar_le_of_bounds (w := w) (fun x _ => hB x)
    (B := D * R ^ 2) (fun x hx => ?_) (fun x hx => (Complex.abs_im_le_norm _).trans (hψ x hx))
  · exact hbound.trans_lt (by simp)
  · by_cases hr : ‖x‖ ≤ R
    · refine ((Complex.abs_re_le_norm _).trans (hψ x hx)).trans
        ((le_div_iff₀ (pow_pos (show 0 < ‖x‖ by linarith) 2)).mpr ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr _) hD
    · rw [psi, hzero x (le_of_not_ge hr), zero_div, Complex.zero_re, abs_zero]
      positivity

theorem exists_low_solution (h : planarSource) {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ φ : ℝ² → ℂ, ContDiff ℝ ∞ φ ∧ (∀ x, linearizedOp w φ x = (h : ℝ² → ℂ) x) ∧ HasLowGrowth w φ := by
  obtain ⟨C, _, hB⟩ := theoremB w hw.toGL
  obtain ⟨φ, hφ, he, hnear, hfar⟩ := hB h (locallyHolder h) (normStarStar_lt_top h hw)
  have hn := (normStarStar_lt_top h hw).ne
  have hC : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  let M := (C : ℝ) * (normStarStar w h).toReal
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨φ, contDiff_of_linearizedOp hw hφ (smooth h) he, he, M, fun y hy => ?_⟩
  rcases le_total ‖y‖ 2 with h₂ | h₂
  · have hψ : ‖psi w φ y‖ ≤ M := by
      have h := (le_iSup₂ (f := fun x (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2) => ‖psi w φ x‖ₑ)
        y ⟨zero_lt_one.trans_le hy, h₂⟩).trans hnear
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hn) h
      simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using h'
    exact ⟨(Complex.abs_re_le_norm _).trans (hψ.trans (le_mul_of_one_le_right hM hy)),
      (Complex.abs_im_le_norm _).trans hψ⟩
  · obtain ⟨h₁, h₂⟩ := hfar y h₂
    have h₁' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC eNorm_ne_top) hn) h₁
    have h₂' := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hn) h₂
    simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm, Real.norm_eq_abs] at h₁' h₂'
    exact ⟨h₁'.trans_eq (by unfold M; ring), h₂'⟩

end PlanarSource

end GPFilament
