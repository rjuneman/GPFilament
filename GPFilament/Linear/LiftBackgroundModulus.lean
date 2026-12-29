/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundLogSlope
public import GPFilament.Linear.LiftBackgroundEnvelopes

/-! # Lower and upper bounds for the background modulus -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped Topology

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem modulus_re_small {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t) (he₁ : B.ε ≤ 1)
    (s : ℝ) (y : ℝ²) (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    |(μ s y t).re| ≤ modulusConstant K P B.d * B.ε := by
  apply (Complex.abs_re_le_norm _).trans
  simpa only [norm_jet_zero h.positive.2.1 h.scales.2.2.2,iteratedDerivWithin_zero,iteratedDeriv_zero,
    Nat.zero_le,ite_true,pow_zero,div_one] using
    modulus_simple h he₁ (i := 0) (k := 0) (q := 0) (by decide) (by decide) s y hr hy

theorem norm_v_ratio {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t)
    (s : ℝ) (y : ℝ²) (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    ‖B.v s y t‖ / w ‖y‖ = Real.exp (μ s y t).re := by
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith only [hr,h.scales.2.1]
  have hw₀ := hw.pos (zero_lt_one.trans_le (h.scales.2.1.trans hr))
  rw [(h.tubeField t h.scales.2.2.2 s y (mem_ball_zero_iff.mpr hy)).2.1 hr',norm_mul,
    Complex.norm_exp,← vortex_eq,hw.norm_vortex,mul_comm,mul_div_cancel_right₀ _ hw₀.ne']

theorem exp_sub_one_le {u : ℝ} (hu : |u| ≤ 1) : |Real.exp u - 1| ≤ Real.exp 1 * |u| := by
  have hD (x : ℝ) (_ : x ∈ Icc (-1 : ℝ) 1) : DifferentiableAt ℝ Real.exp x :=
    Real.differentiable_exp x
  have hN (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : ‖fderiv ℝ Real.exp x‖ ≤ Real.exp 1 := by
    rw [← norm_deriv_eq_norm_fderiv,Real.deriv_exp,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr hx.2
  have H := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_fderiv_le hD hN
    (by norm_num : (0:ℝ) ∈ Icc (-1) 1) (abs_le.mp hu)
  simpa only [Real.exp_zero,sub_zero,Real.norm_eq_abs] using H

theorem tube_modulus_error {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t) (he₁ : B.ε ≤ 1)
    (hSmall : modulusConstant K P B.d * B.ε ≤ 1)
    (s : ℝ) (y : ℝ²) (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    |‖B.v s y t‖ / w ‖y‖ - 1| ≤ (Real.exp 1 * modulusConstant K P B.d) * B.ε := by
  have hμ := modulus_re_small h he₁ s y hr hy
  rw [norm_v_ratio hw h s y hr hy, mul_assoc]
  exact (exp_sub_one_le (hμ.trans hSmall)).trans
    (mul_le_mul_of_nonneg_left hμ (Real.exp_pos _).le)

theorem norm_field_off_core {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (h : IsTubeBackground w K P B μ t) (ho : IsOuterBackground K B t)
    (he₁ : B.ε ≤ 1) (hSmall : modulusConstant K P B.d * B.ε ≤ 1)
    (x : ℝ³) (hx : B.r₁ ≤ B.dist t x) :
    ‖B.V x t‖ ∈ Icc (min 1 (w 1) * Real.exp (-1)) (Real.exp 1) := by
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have ht := h.scales.2.2.2
  by_cases hTube : B.dist t x < 8*B.d/B.ε
  · obtain ⟨s,y,rfl,hr⟩ := point_of_distance h.toIsMovingTube ht hTube
    have hr₁ : B.r₁ ≤ ‖y‖ := hx.trans_eq hr.symm
    have hyv := hr.trans_lt hTube
    have hr' : B.r₁/2 < ‖y‖ := by linarith only [hr₁,h.scales.2.1]
    have hμ := abs_le.mp ((modulus_re_small h he₁ s y hr₁ hyv).trans hSmall)
    rw [norm_field_at hw h s hr' hyv]
    have hw₁ : w 1 ≤ w ‖y‖ := hw.toGL.strictMonoOn.monotoneOn
      (show (1:ℝ) ∈ Ici 0 by norm_num) (norm_nonneg y)
      (h.scales.2.1.trans hr₁)
    exact ⟨mul_le_mul ((min_le_right _ _).trans hw₁) (Real.exp_le_exp.mpr hμ.1)
        (Real.exp_pos _).le (hw.pos (zero_lt_one.trans_le (h.scales.2.1.trans hr₁))).le,
      (mul_le_mul (hw.lt_one (zero_lt_one.trans_le (h.scales.2.1.trans hr₁))).le
        (Real.exp_le_exp.mpr hμ.2) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)⟩
  · have hOut : 23/4*B.d/B.ε ≤ B.dist t x :=
      (div_le_div_of_nonneg_right (by linarith) he.le).trans (le_of_not_gt hTube)
    obtain ⟨hnz,H⟩ := ho.modulus x hOut
    have hh := H 0 (by decide) 0 (by decide)
    have hLog : |Real.log ‖B.V x t‖| ≤ 1 := by
      have hh' : |Real.log ‖B.V x t‖| ≤ B.ε ^ ((15/8 : ℕ) : ℝ) := by
        simpa only [norm_iteratedFDeriv_zero,iteratedDerivWithin_zero,Nat.cast_zero,ite_true,
          zero_add,Real.norm_eq_abs] using hh
      exact hh'.trans (Real.rpow_le_one he.le he₁ (by norm_num))
    have hL := abs_le.mp hLog
    have hEq := Real.exp_log (norm_pos_iff.mpr hnz)
    exact ⟨(mul_le_of_le_one_left (Real.exp_pos _).le (min_le_left _ _)).trans
      ((Real.exp_le_exp.mpr hL.1).trans_eq hEq),hEq.symm.trans_le (Real.exp_le_exp.mpr hL.2)⟩

end GPFilament.LiftBackground
