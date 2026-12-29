/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftGramAlgebra
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The positive definite limiting core matrix -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The Cartesian translation of the planar vortex in direction `j`. -/
def planarTranslation (w : ℝ → ℝ) (j : Fin 2) (y : ℝ²) : ℂ :=
  fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)

/-- The fixed comparison matrix of the core measurements. -/
def planarGram (w χ : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ ∫ y, χ ‖y‖ * ⟪planarTranslation w i y,planarTranslation w j y⟫_ℝ

theorem planarTranslation_continuous {w : ℝ → ℝ} (hw : IsVortexProfile w) (j : Fin 2) :
    Continuous (planarTranslation w j) :=
  (hw.toGL.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const

theorem planarGram_posDef {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hc : Continuous χ)
    (hp : ∀ r, 0 ≤ χ r) (h0 : 0 < χ 0) {ρ : ℝ} (hχ : ∀ r, ρ ≤ r → χ r = 0) :
    (planarGram w χ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · change (planarGram w χ)ᴴ = planarGram w χ
    ext i j
    simp only [planarGram,Matrix.conjTranspose_apply,star_trivial,real_inner_comm]
  intro a ha
  let Z (y : ℝ²) := (a 0 : ℂ) * planarTranslation w 0 y + (a 1 : ℂ) * planarTranslation w 1 y
  let F (i j : Fin 2) (y : ℝ²) := χ ‖y‖ * ⟪planarTranslation w i y,planarTranslation w j y⟫_ℝ
  have hc' (i j : Fin 2) : Continuous (F i j) :=
    (hc.comp continuous_norm).mul ((planarTranslation_continuous hw i).inner (planarTranslation_continuous hw j))
  have hI (i j : Fin 2) : Integrable (F i j) := by
    apply (hc' i j).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ²) ρ)
    intro y hy
    apply mem_closedBall_zero_iff.mpr
    by_contra! h
    exact hy (by simp [F, hχ ‖y‖ h.le])
  have he : a ⬝ᵥ (planarGram w χ *ᵥ a) = ∫ y, χ ‖y‖ * ‖Z y‖ ^ 2 := by
    simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_two,planarGram]
    change a 0 * ((∫ y, F 0 0 y) * a 0 + (∫ y, F 0 1 y) * a 1) +
      a 1 * ((∫ y, F 1 0 y) * a 0 + (∫ y, F 1 1 y) * a 1) = _
    simp only [← integral_mul_const]
    rw [← integral_add ((hI 0 0).mul_const _) ((hI 0 1).mul_const _),
      ← integral_add ((hI 1 0).mul_const _) ((hI 1 1).mul_const _)]
    simp only [← integral_const_mul]
    have hrow (i : Fin 2) : Integrable (fun y ↦ a i * (F i 0 y * a 0 + F i 1 y * a 1)) :=
      (((hI i 0).mul_const (a 0)).add ((hI i 1).mul_const (a 1))).const_mul (a i)
    rw [← integral_add (hrow 0) (hrow 1)]
    apply integral_congr_ae
    exact ae_of_all _ fun y ↦ by
      simp only [F,Z,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
        ← Complex.real_smul,real_inner_smul_left,real_inner_smul_right]
      ring
  rw [star_trivial,he]
  have hz : Continuous Z :=
    (continuous_const.mul (planarTranslation_continuous hw 0)).add
      (continuous_const.mul (planarTranslation_continuous hw 1))
  have hJ : Continuous (fun y : ℝ² ↦ χ ‖y‖ * ‖Z y‖ ^ 2) := (hc.comp continuous_norm).mul (hz.norm.pow 2)
  have hInt : Integrable (fun y : ℝ² ↦ χ ‖y‖ * ‖Z y‖ ^ 2) := by
    apply hJ.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ²) ρ)
    intro y hy
    apply mem_closedBall_zero_iff.mpr
    by_contra! h
    exact hy (by simp [hχ ‖y‖ h.le])
  have hN : {r : ℝ | 0 < χ r} ∈ nhds 0 := (isOpen_lt continuous_const hc).mem_nhds h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hN
  let y := EuclideanSpace.single (0 : Fin 2) (r / 2)
  have hy : ‖y‖ = r / 2 := by simp [y,hr.le]
  have hy₀ : 0 < ‖y‖ := by rw [hy]; positivity
  have hχy : 0 < χ ‖y‖ := hball (show ‖y‖ ∈ ball (0 : ℝ) r by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y),hy]
    linarith)
  have hpairs : 0 < ⟪Complex.I * planarTranslation w 0 y,planarTranslation w 1 y⟫_ℝ := by
    unfold planarTranslation
    rw [lift_vortex_pairing hw (norm_pos_iff.mp hy₀)]
    exact div_pos (mul_pos (hw.pos hy₀) (hw.toGL.deriv_pos hy₀)) hy₀
  have hZy : Z y ≠ 0 := by
    intro hZy
    have hz0 := congrArg (fun z : ℂ ↦ ⟪Complex.I * planarTranslation w 0 y,z⟫_ℝ) hZy
    have hz1 := congrArg (fun z : ℂ ↦ ⟪Complex.I * planarTranslation w 1 y,z⟫_ℝ) hZy
    have hself (j : Fin 2) : ⟪Complex.I * planarTranslation w j y,planarTranslation w j y⟫_ℝ = 0 := by
      linarith [lift_pairing_skew (planarTranslation w j y) (planarTranslation w j y)]
    simp only [Z,inner_add_right,← Complex.real_smul,real_inner_smul_right,hself,inner_zero_right,
      mul_zero,zero_add,add_zero] at hz0 hz1
    rw [lift_pairing_skew (planarTranslation w 1 y) (planarTranslation w 0 y)] at hz1
    apply ha
    funext j
    fin_cases j
    · exact (mul_eq_zero.mp hz1).resolve_right (neg_ne_zero.mpr hpairs.ne')
    · exact (mul_eq_zero.mp hz0).resolve_right hpairs.ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hJ hInt
    (fun z ↦ mul_nonneg (hp ‖z‖) (sq_nonneg _))
    (mul_pos hχy (pow_pos (norm_pos_iff.mpr hZy) 2)).ne'

end GPFilament.Projections

end
