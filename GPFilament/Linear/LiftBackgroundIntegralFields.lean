/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundMajorants
public import GPFilament.Linear.LiftBackgroundPointwise

/-! # The integrable envelopes in the static and rate hypotheses -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ENNReal Interval

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem integral_fields {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t C J R : ℝ}
    (hb : IsTubeBackground w K P B μ t) (hC : 0 ≤ C) (hCJ : C ≤ J)
    (hPw : ∀ x : ℝ³, B.r₁ ≤ B.dist t x → Pointwise B t x C)
    (he₁ : B.ε ≤ 1) (hLog : 1 ≤ |Real.log B.ε|)
    (hRm : B.r₁ ≤ R) (hR : 1/2 < 8*B.d/B.ε)
    (hMix : C^3 * baseVolumeConstant K B.d ≤ J)
    (hDef : C^(3/2:ℝ) * baseVolumeConstant K B.d * B.ε^(3/2:ℝ) * |Real.log B.ε|^2 ≤
      B.ε^(1/8:ℝ))
    (hPot : 2^(3/2:ℝ) * (C^(3/2:ℝ)*2^(3/2:ℝ)*baseVolumeConstant K B.d +
      C^(3/2:ℝ)*((3*Real.pi)*(K*K)*((1/2 : ℝ)^(-1/4:ℝ) / (1/4)))) ≤ J)
    (hLogPow : B.ε^(3/16:ℝ) * |Real.log B.ε|^2 ≤ 1) :
    (∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧
      (∀ x, R ≤ B.dist t x → |B.eDefect t x| ≤ g x + J*B.c^2) ∧
      Integrable (fun x ↦ g x ^ (3/2:ℝ)) ∧ ∫ x, g x ^ (3/2:ℝ) ≤ B.ε^(1/8:ℝ)) ∧
    (∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ 3) ∧
      ∫ x, g x ^ 3 ≤ J ∧ ∀ x, B.r₁ ≤ B.dist t x →
      |mixedRate B.c B.T B.V B.Y B.θ x t| ≤ g x + J*B.c ∧
      ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ g x + J*B.c) ∧
    (∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧
      Integrable (fun x ↦ g x ^ (3/2:ℝ)) ∧ ∫ x, g x ^ (3/2:ℝ) ≤ J ∧
      ∀ x, B.r₁ ≤ B.dist t x → |potentialRate B.c B.T B.V B.Y B.θ x t| ≤ g x + J*B.c^2) := by
  let U := baseTube B t
  let gd := U.indicator (fun _ ↦ C*B.c*B.ε)
  let gm := U.indicator (fun _ ↦ C*B.ε)
  let gp := potentialMajorant B t C
  have he := hb.positive.2.2.1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hJ := hC.trans hCJ
  have hJc := mul_le_mul_of_nonneg_right hCJ hc
  have hJc₂ := mul_le_mul_of_nonneg_right hCJ (sq_nonneg B.c)
  have hV : 0 ≤ baseVolumeConstant K B.d := by
    unfold baseVolumeConstant
    exact mul_nonneg (by positivity [Real.pi_pos]) (mul_nonneg (mul_self_nonneg K) (sq_nonneg _))
  obtain ⟨hd₀,hdM,hdI,hdB⟩ := defect_majorant_integral hb hC
  obtain ⟨hm₀,hmM,hmI,hmB⟩ := mixed_majorant_integral hb hC
  obtain ⟨hp₀,hpM,hpI,hpB⟩ := potential_majorant_integral hb hC he₁ hLog hLogPow hR
  refine ⟨⟨gd,hd₀,hdM,?_,hdI,?_⟩,⟨gm,hm₀,hmM,hmI,hmB.trans hMix,?_⟩,
    ⟨gp,hp₀,hpM,hpI,hpB.trans hPot,?_⟩⟩
  · intro x hr
    have H := hPw x (hRm.trans hr)
    by_cases hx : x ∈ U
    · rw [show gd x = C*B.c*B.ε from indicator_of_mem hx _]
      exact H.eDefectValue.trans (by linarith only [hJc₂,
        show C*(B.c^2+B.c*B.ε) = C*B.c^2 + C*B.c*B.ε by ring])
    · exact ((H.exterior hx).2.2.2.trans hJc₂).trans (le_add_of_nonneg_left (hd₀ x))
  · have H : |Real.log B.ε|^(3/2:ℝ) ≤ |Real.log B.ε|^2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hLog (by norm_num)
    exact (hdB.trans (mul_le_mul_of_nonneg_left H (by positivity))).trans hDef
  · intro x hr
    have H := hPw x hr
    by_cases hx : x ∈ U
    · rw [show gm x = C*B.ε from indicator_of_mem hx _]
      exact ⟨H.mixed.trans (by linarith only [hJc,
          show C*(B.c+B.ε) = C*B.c+C*B.ε by ring]),
        H.densityGrad.trans (le_add_of_nonneg_right (by positivity))⟩
    · exact ⟨(((H.exterior hx).1.trans hJc).trans (le_add_of_nonneg_left (hm₀ x))),
        (((H.exterior hx).2.1.trans hJc).trans (le_add_of_nonneg_left (hm₀ x)))⟩
  · intro x hr
    have H := hPw x hr
    by_cases hx : x ∈ U
    · have hrad : 1/2 < B.dist t x := (by norm_num : (1/2:ℝ) < 1).trans_le (hb.scales.2.1.trans hr)
      rw [show gp x = C * (B.c * B.ε^(1/8:ℝ)+phaseRateWeight B.ε (B.dist t x)) from
        potential_majorant_eq he hx hrad]
      exact H.potentialDecay.trans (by linarith only [hJc₂,
        show C*(B.c^2+B.c*B.ε^(1/8:ℝ)+phaseRateWeight B.ε (B.dist t x)) =
          C*B.c^2+C*(B.c*B.ε^(1/8:ℝ)+phaseRateWeight B.ε (B.dist t x)) by ring])
    · exact ((H.exterior hx).2.2.1.trans hJc₂).trans (le_add_of_nonneg_left (hp₀ x))

end GPFilament.LiftBackground
