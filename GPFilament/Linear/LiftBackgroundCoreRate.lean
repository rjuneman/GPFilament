/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundVelocity

/-! # The core defect and rate estimates -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem material_core_defect {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (h : IsTubeBackground w K P B μ t) (hg : IsGaugeBackground K B t)
    (hR : 2*B.r₁ < 5*B.d/B.ε) (x : ℝ³) (hx : B.dist t x ≤ 2*B.r₁) :
    ‖backgroundDefect B.T B.V B.Y B.θ x t‖ ≤ K * B.ε * |Real.log B.ε| := by
  have ht := h.scales.2.2.2
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have hx' := ((hx.trans_lt hR).trans (div_lt_div_of_pos_right (by linarith) he) :
    B.dist t x < 8 * B.d / B.ε)
  obtain ⟨s,y,rfl,hr⟩ := point_of_distance h.toIsMovingTube ht hx'
  have hy : y ∈ closedBall (0 : ℝ²) (2*B.r₁) := mem_closedBall_zero_iff.mpr (hr.trans_le hx)
  rw [material_defect h hg s (hr.trans_lt (hx.trans_lt hR)), norm_mul, Complex.norm_exp]
  have H := (max_le_iff.mp (h.coreJets 0 0 1 (by decide) (by decide) s y hy)).1
  rw [norm_jet_zero h.positive.2.1 ht] at H
  simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    mul_zero,sub_zero,Real.exp_zero,one_mul,iteratedDerivWithin_one,iteratedDeriv_zero,
    derivWithin_sub_const,Nat.le_refl,ite_true] using H

theorem core_rate {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (h : IsTubeBackground w K P B μ t) (hg : IsGaugeBackground K B t)
    (hR : 2*B.r₁ < 5*B.d/B.ε) (hSmall : (3*K+1) * B.ε * |Real.log B.ε| ≤ B.ε ^ (7/8 : ℝ))
    (hLog : 1 ≤ |Real.log B.ε|) (x : ℝ³) (hx : B.dist t x ≤ 2*B.r₁) :
    ‖fderiv ℝ (fieldDivergence (B.Y · t)) x‖ ≤ B.ε ^ (7/8 : ℝ) ∧
    B.c * |derivWithin (B.θ x) (Icc 0 B.T) t| ≤ B.ε ^ (7/8 : ℝ) ∧
    ‖backgroundDefect B.T B.V B.Y B.θ x t‖ ≤ B.ε ^ (7/8 : ℝ) ∧
    ‖fderiv ℝ (B.θ · t) x‖ ≤ B.ε ^ (7/8 : ℝ) ∧
    B.c * ‖derivWithin (B.Y x) (Icc 0 B.T) t‖ ≤ B.ε ^ (7/8 : ℝ) := by
  have ht := h.scales.2.2.2
  have he := h.positive.2.2.1
  have hK := h.positive.1.le.trans h.scales.1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hsmallK : K * B.ε * |Real.log B.ε| ≤ B.ε ^ (7/8 : ℝ) :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : K ≤ 3*K+1) he.le) (abs_nonneg _)).trans hSmall
  have hsmall₁ : B.ε * |Real.log B.ε| ≤ B.ε ^ (7/8 : ℝ) := by
    have H := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 3*K+1) he.le) (abs_nonneg _)).trans hSmall
    simpa only [one_mul] using H
  have hsmall₃ : 3*K * B.ε ≤ B.ε ^ (7/8 : ℝ) := by
    refine (le_mul_of_one_le_right (by positivity : 0 ≤ 3*K*B.ε) hLog).trans ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : 3*K ≤ 3*K+1) he.le) (abs_nonneg _)).trans hSmall
  have hg₁ := (hg.gauge x).2.2 (hx.trans (by linarith [h.scales.2.1]))
  have hθ := (mul_le_mul_of_nonneg_left hg₁ hc)
  rw [c_velocity_scale he] at hθ
  have hY := mul_le_mul_of_nonneg_left (velocity_low hg he x).2.2.2.1 hc
  rw [mul_left_comm, c_velocity_scale he, ← mul_assoc] at hY
  exact ⟨(divergence_spatial hg ht he x).2.trans hsmall₃, hθ.trans hsmall₁,
    (material_core_defect h hg hR x hx).trans hsmallK,
    (hg.gauge x).2.1.trans hsmallK, hY.trans hsmallK⟩

end GPFilament.LiftBackground
