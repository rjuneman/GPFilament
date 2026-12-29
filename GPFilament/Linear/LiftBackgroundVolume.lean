/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundGeometry
import GPFilament.Linear.ExteriorIntegral

/-! # The volume estimate for coefficient majorants supported in the tube -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ENNReal

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def baseTube (B : FilamentData) (t : ℝ) : Set ℝ³ :=
  {x | B.dist t x < 8 * B.d / B.ε}

theorem measurable_baseTube (B : FilamentData) (t : ℝ) : MeasurableSet (baseTube B t) :=
  (isOpen_lt (Exterior.continuous_axisDist (B.curve t)) continuous_const).measurableSet

theorem finite_baseTube {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t) :
    volume (baseTube B t) < ∞ := by
  have he := h.positive.2.2.1
  have ht := h.scales.2.2.2
  have hTube := h.tubes t ht
  have hSub : baseTube B t ⊆ ball (0 : ℝ³) ((K+8*B.d)/B.ε) := by
    intro x hx
    obtain ⟨s,y,rfl,hr⟩ := point_of_distance h.toIsMovingTube ht hx
    have hc : ‖B.curve t s‖ ≤ K/B.ε := by
      have hh := h.curveJets B.γ (by simp) 0 (by decide) 0 (by decide) s
      simp only [iteratedDerivWithin_zero,iteratedDeriv_zero] at hh
      rw [FilamentData.curve,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right hh he.le
    have hdist : ‖B.point t s y - B.curve t s‖ < 8*B.d/B.ε :=
      (Exterior.norm_tubePoint_sub hTube.framed s y).trans_lt (hr.trans_lt hx)
    apply mem_ball_zero_iff.mpr
    rw [add_div]
    calc
      ‖B.point t s y‖ ≤ ‖B.curve t s‖ + ‖B.point t s y - B.curve t s‖ := norm_le_insert' (B.point t s y) (B.curve t s)
      _ < _ := add_lt_add_of_le_of_lt hc hdist
  exact (measure_mono hSub).trans_lt measure_ball_lt_top

def baseVolumeConstant (K d : ℝ) : ℝ := (3*Real.pi/2)*(K*K*(8*d)^2)

theorem volume_baseTube {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t) :
    volume.real (baseTube B t) ≤ baseVolumeConstant K B.d / B.ε ^ 3 := by
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have hK := h.positive.1.le.trans h.scales.1
  have hTube := h.tubes t h.scales.2.2.2
  have H := Exterior.tube_volume_bound hTube (div_pos (mul_pos (by norm_num) hd) he) le_rfl
  change _ ≤ (3*Real.pi/2)*(B.L*(speed B.γ t/B.ε)*(8*B.d/B.ε)^2) at H
  refine H.trans ?_
  have h₀ : B.L*(speed B.γ t/B.ε) ≤ K*(K/B.ε) :=
    mul_le_mul h.scales.1 (div_le_div_of_nonneg_right h.speed_mem.2 he.le) hTube.framed.pos.le hK
  calc
    _ ≤ (3*Real.pi/2)*(K*(K/B.ε)*(8*B.d/B.ε)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _)) (by positivity [Real.pi_pos])
    _ = _ := by unfold baseVolumeConstant; ring

theorem flat_majorant_int {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t)
    {a p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) :
    let g := (baseTube B t).indicator (fun _ ↦ a)
    (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ p) ∧
      (∫ x, g x ^ p) ≤ a ^ p * baseVolumeConstant K B.d / B.ε ^ 3 := by
  intro g
  let S := baseTube B t
  have hS := measurable_baseTube B t
  have hF := finite_baseTube h
  have he : (fun x ↦ g x ^ p) = S.indicator (fun _ ↦ a ^ p) := by
    funext x
    by_cases hx : x ∈ S
    · simp [g,hx,S]
    · change (S.indicator (fun _ ↦ a) x) ^ p = _
      rw [indicator_of_notMem hx,indicator_of_notMem hx,Real.zero_rpow hp.ne']
  have hi : IntegrableOn (fun _ : ℝ³ ↦ a ^ p) S :=
    integrableOn_const hF.ne
  refine ⟨fun x ↦ indicator_nonneg (fun _ _ ↦ ha) x,measurable_const.indicator hS,?_,?_⟩
  · rw [he]
    exact hi.integrable_indicator hS
  · rw [he,integral_indicator hS,integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    calc
      _ ≤ (baseVolumeConstant K B.d / B.ε ^ 3) * a ^ p :=
        mul_le_mul_of_nonneg_right (volume_baseTube h) (Real.rpow_nonneg ha _)
      _ = _ := by ring

end GPFilament.LiftBackground
