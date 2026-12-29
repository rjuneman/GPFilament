/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundSlopeBounds
public import GPFilament.Linear.LiftBackgroundVelocity
import GPFilament.Linear.PhaseFormJets

/-! # Phase drift in the original tube and its tangential refinement -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def phaseSlopeMap (V : ℝ³ → ℂ) (x : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  (‖V x‖ ^ 2)⁻¹ • (innerSL ℝ (Complex.I * V x)).comp (fderiv ℝ V x)

theorem phaseSlopeMap_eq (V : ℝ³ → ℂ) (x u : ℝ³) :
    phaseSlopeMap V x u = phaseSlope V x u := by
  change (‖V x‖ ^ 2)⁻¹ * ⟪Complex.I * V x,fderiv ℝ V x u⟫_ℝ = _
  rw [phaseSlope,div_eq_mul_inv,mul_comm]

def modulusSlopeMap (V : ℝ³ → ℂ) (x : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  (‖V x‖ ^ 2)⁻¹ • (innerSL ℝ (V x)).comp (fderiv ℝ V x)

theorem modulusSlopeMap_eq (V : ℝ³ → ℂ) (x u : ℝ³) :
    modulusSlopeMap V x u = modulusSlope V x u := by
  change (‖V x‖ ^ 2)⁻¹ * ⟪V x,fderiv ℝ V x u⟫_ℝ = _
  rw [modulusSlope,div_eq_mul_inv,mul_comm]

theorem angular_bound {y : ℝ²} (hr : 0 < ‖y‖) (u : ℝ²) :
    |⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖ ^ 2| ≤ ‖y‖⁻¹ * ‖u‖ := by
  rw [abs_div,abs_of_nonneg (sq_nonneg ‖y‖)]
  calc
    _ ≤ (‖y‖ * ‖u‖) / ‖y‖ ^ 2 := div_le_div_of_nonneg_right
      ((abs_real_inner_le_norm _ _).trans_eq (by rw [Exterior.norm_quarterTurn])) (sq_nonneg _)
    _ = _ := by field_simp

theorem tube_phase_bound {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s C : ℝ} {y : ℝ²}
    (h : IsTubeBackground w K P B μ t) (hLog : 1 ≤ |Real.log B.ε|) (hC : 0 ≤ C)
    (hr : B.r₁ ≤ ‖y‖)
    (hT : |phaseSlope (B.V · t) (B.point t s y) (B.tangent t s)| ≤ C * B.ε)
    (hN : ∀ u : ℝ², |phaseSlope (B.V · t) (B.point t s y) (B.normalVector t u s) -
      ⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖ ^ 2| ≤ C * B.ε * |Real.log B.ε| * ‖u‖)
    (v : ℝ³) :
    |phaseSlope (B.V · t) (B.point t s y) v| ≤
      (2 * ‖y‖⁻¹ + 3*C*B.ε*|Real.log B.ε|) * ‖v‖ := by
  let T := B.tangent t s
  let D := phaseSlopeMap (B.V · t) (B.point t s y)
  let a := ⟪v,T⟫_ℝ
  let u : ℝ² := !₂[⟪v,B.e₁ s t⟫_ℝ,⟪v,B.e₂ s t⟫_ℝ]
  have hr₀ := zero_lt_one.trans_le (h.scales.2.1.trans hr)
  have he := h.positive.2.2.1
  obtain ⟨hv,ha,hu⟩ := frame_split (s := s) h.toIsMovingTube h.scales.2.2.2 v
  change v = a • T + B.normalVector t u s at hv
  change |a| ≤ ‖v‖ at ha
  change ‖u‖ ≤ 2*‖v‖ at hu
  rw [← phaseSlopeMap_eq]
  change |D v| ≤ _
  nth_rw 1 [hv]
  rw [map_add,map_smul,smul_eq_mul,show D T = _ from phaseSlopeMap_eq ..,
    show D (B.normalVector t u s) = _ from phaseSlopeMap_eq ..]
  have hN' := (abs_add_le ..).trans (add_le_add (hN u) (angular_bound hr₀ u))
  rw [sub_add_cancel] at hN'
  calc
    _ ≤ |a| * |phaseSlope (B.V · t) (B.point t s y) T| +
        |phaseSlope (B.V · t) (B.point t s y) (B.normalVector t u s)| := by
      rw [← abs_mul]
      exact abs_add_le _ _
    _ ≤ ‖v‖ * (C*B.ε) + ((C*B.ε*|Real.log B.ε|)*‖u‖ + ‖y‖⁻¹*‖u‖) :=
      add_le_add (mul_le_mul ha hT (abs_nonneg _) (norm_nonneg _)) hN'
    _ ≤ ‖v‖ * (C*B.ε*|Real.log B.ε|) +
        ((C*B.ε*|Real.log B.ε|)*(2*‖v‖) + ‖y‖⁻¹*(2*‖v‖)) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hLog) (norm_nonneg _))
        (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
          (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hr₀.le)))
    _ = _ := by ring

theorem c_velocity_le {B : FilamentData} {K t : ℝ} (hg : IsGaugeBackground K B t)
    (he : 0 < B.ε) (x u : ℝ³) :
    B.c * |⟪B.Y x t,u⟫_ℝ| ≤ (K * B.ε * |Real.log B.ε|) * ‖u‖ := by
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  calc
    _ ≤ B.c * (‖B.Y x t‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hc
    _ ≤ B.c * ((K * B.ε⁻¹) * ‖u‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (velocity_low hg he x).1 (norm_nonneg _)) hc
    _ = _ := by rw [← mul_assoc,mul_left_comm B.c K,c_velocity_scale he,← mul_assoc]

theorem tangent_physical {B : FilamentData} {K t s : ℝ}
    (h : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) :
    speed B.γ t • B.tangent t s = deriv (B.γ · t) s := by
  have he := h.positive.2.2.1
  have hT := (h.tubes t ht).framed.tangentB s
  change (speed B.γ t / B.ε) • B.tangent t s = deriv (B.curve t) s at hT
  rw [show deriv (B.curve t) s = B.ε⁻¹ • deriv (B.γ · t) s from deriv_const_smul_field B.ε⁻¹ _] at hT
  have H := congrArg (B.ε • ·) hT
  rw [smul_smul,smul_smul,mul_inv_cancel₀ he.ne',one_smul,
    show B.ε * (speed B.γ t / B.ε) = speed B.γ t by field_simp] at H
  exact H

theorem c_velocity_tangent {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (h : IsTubeBackground w K P B μ t) (hg : IsGaugeBackground K B t)
    (hLog : 1 ≤ |Real.log B.ε|) (hy : ‖y‖ < 5*B.d/B.ε) :
    B.c * |⟪B.Y (B.point t s y) t,B.tangent t s⟫_ℝ| ≤ K^2*B.ε + 2*K*B.c*‖y‖ := by
  let I := Icc 0 B.T
  let T := B.tangent t s
  let l := |Real.log B.ε|
  have ht := h.scales.2.2.2
  have hTube := (h.tubes t ht).framed
  have he := h.positive.2.2.1
  have hK := h.positive.1.trans_le h.scales.1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hn : ‖T‖ = 1 := hTube.norm_tangent s
  have hspeed : 0 < speed B.γ t := (inv_pos.mpr hK).trans_le h.speed_mem.1
  have hs : (speed B.γ t)⁻¹ ≤ K := by
    have H := inv_anti₀ (inv_pos.mpr hK) h.speed_mem.1
    rwa [inv_inv] at H
  have hLead : |⟪derivWithin (B.γ s) I t,T⟫_ℝ| ≤ K^2/l := by
    rw [show T = (speed B.γ t)⁻¹ • deriv (B.γ · t) s by
      rw [← tangent_physical (s := s) h.toIsMovingTube ht,smul_smul,
        inv_mul_cancel₀ hspeed.ne',one_smul],real_inner_smul_right,
      abs_mul,abs_of_pos (inv_pos.mpr hspeed)]
    exact (mul_le_mul hs (h.tangential s) (abs_nonneg _) hK.le).trans_eq (by
      dsimp only [l]
      ring)
  have hSide (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³)))
      (j : Fin 2) : |y j * ⟪derivWithin (f s) I t,T⟫_ℝ| ≤ ‖y‖*K := by
    have hF := h.curveJets f hf 0 (by decide) 1 (by decide) s
    have hf' : ‖derivWithin (f s) I t‖ ≤ K := by
      simpa only [iteratedDerivWithin_one,iteratedDeriv_zero] using hF
    rw [abs_mul]
    exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y j)
      ((abs_real_inner_le_norm _ _).trans (by rw [hn,mul_one]; exact hf')) (abs_nonneg _) (norm_nonneg _)
  have hW := material_velocity h.toIsMovingTube hg ht s hy
  rw [hW,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left]
  have H : |B.ε⁻¹ * ⟪derivWithin (B.γ s) I t,T⟫_ℝ| ≤ B.ε⁻¹*(K^2/l) := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr he.le)]
    exact mul_le_mul_of_nonneg_left hLead (inv_nonneg.mpr he.le)
  have H' := (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add H (hSide B.e₁ (by simp) 0))) (hSide B.e₂ (by simp) 1))
  refine (mul_le_mul_of_nonneg_left H' hc).trans_eq ?_
  rw [mul_add,mul_add,← mul_assoc B.c B.ε⁻¹,c_velocity_scale he]
  have hl : l ≠ 0 := (zero_lt_one.trans_le hLog).ne'
  dsimp only [l] at hl ⊢
  field_simp
  ring

end GPFilament.LiftBackground
