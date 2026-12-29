/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCoefficientSmooth
import GPFilament.Linear.LiftRateRemainderTangential
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftTube

/-! # Phase and amplitude envelopes for the first coefficient derivative -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem rate_phase_projection {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : p.2 ∈ ball 0 B.R) {f : ℝ → ℂ} {M : ℝ}
    (hf : DifferentiableWithinAt ℝ f (Icc 0 B.T) t)
    (h : TimeBound (Icc 0 B.T) t (fun r ↦ ⟪Complex.I*centeredField B p p t,f r⟫_ℝ) M) :
    |⟪Complex.I*B.V (B.point t p.1 p.2) t,chartWeightedRate B t p f⟫_ℝ| ≤ (1+3*K/2)*M := by
  let S := Icc 0 B.T
  let Z := pointPhase B p t
  let V := centeredField B p p t
  let D := fieldDivergence (B.Y · t) (B.point t p.1 p.2)/2
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ (Complex.I*V)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hp' : p.2 ∈ ball 0 (8*B.d/B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact ball_subset_ball (by linarith [LiftGeometry.radius_pos H.toIsMovingTube]) hp
  have hZ : ‖Z‖ = 1 := pointPhase_norm B p t
  have hU (x y : ℂ) : ⟪Z*x,Z*y⟫_ℝ = ⟪x,y⟫_ℝ := by
    have he : Z.re^2+Z.im^2 = 1 := by
      rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hZ,one_pow]
    simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im]
    linear_combination (x.re*y.re+x.im*y.im)*he
  have hder := (L.hasFDerivAt.comp_hasDerivWithinAt t hf.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)
  change derivWithin (fun r ↦ ⟪Complex.I*V,f r⟫_ℝ) S t = ⟪Complex.I*V,derivWithin f S t⟫_ℝ at hder
  obtain ⟨z,hz,hzB⟩ := h.rate
  have hD : |D| ≤ 3*K/2 := by
    unfold D
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right (lift_divergence_le H _) (by norm_num)
  rw [centeredField_value H hp']
  unfold chartWeightedRate
  change |⟪Complex.I*(Z*V),Z*(derivWithin f S t-(D:ℂ)*f t)⟫_ℝ| ≤ _
  rw [show Complex.I*(Z*V) = Z*(Complex.I*V) by ring,hU,inner_sub_right,← Complex.real_smul,real_inner_smul_right,← hder,
    hz.derivWithin (uniqueDiffOn_Icc hT t ht)]
  have hz' : |z| ≤ M := by simpa only [Real.norm_eq_abs] using hzB
  have hval : |⟪Complex.I*V,f t⟫_ℝ| ≤ M := by simpa only [Real.norm_eq_abs] using h.value
  have hD' : |D*⟪Complex.I*V,f t⟫_ℝ| ≤ (3*K/2)*M := by
    rw [abs_mul]
    exact mul_le_mul hD hval (abs_nonneg _) ((abs_nonneg _).trans hD)
  exact ((abs_sub ..).trans (add_le_add hz' hD')).trans_eq (by ring)

set_option maxHeartbeats 850000 in
theorem first_rate_pointwise {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2, let p : Q := (s,y)
        let S₁ := chartWeightedRate B t p (centeredAxialFirst B i p)
        let S₂ := chartWeightedRate B t p (centeredAxialDrift B i p)
        ‖S₁‖ ≤ C*B.ε/(1+‖y‖) ∧ ‖S₂‖ ≤ C*(B.ε*|Real.log B.ε|)/(1+‖y‖) ∧
          chartFirstRate B t i p = S₁+S₂ ∧
          (B.r₁ ≤ ‖y‖ → |⟪Complex.I*B.V (B.point t s y) t,S₂⟫_ℝ| ≤ C*(B.ε*|Real.log B.ε|)/‖y‖^2) := by
  obtain ⟨A,hA,hAB⟩ := centered_weighted_time_bounds hw K P d hd
  obtain ⟨G,hG,hGB⟩ := centered_axial_drift_bounds hw K P d hd
  let k := max 0 K
  let C := (1+3*k/2)*(A+G)
  have hk₀ : 0 ≤ k := le_max_left _ _
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i p S₁ S₂
  have Ht := H t ht
  have hε := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hA' (i : Fin 2) := hAB H ht hBd he hc hl hs hm hpow s y hy i
  have hG' (i : Fin 2) := hGB H ht hBd he hc hl hs hm hpow s y hy i
  have hD (i : Fin 2) (j : Fin 4) : DifferentiableWithinAt ℝ (commutatorPaths B i p j) (Icc 0 B.T) t := by
    fin_cases j
    · exact ((hA' i).1.rate.choose_spec.1).differentiableWithinAt
    · exact ((hA' i).2.1.rate.choose_spec.1).differentiableWithinAt
    · exact ((hG' i).1.rate.choose_spec.1).differentiableWithinAt
    · exact ((hA' i).2.2.rate.choose_spec.1).differentiableWithinAt
  have hA₁ : (1+3*K/2)*A ≤ C := by unfold C; rw [hk]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hG) (by positivity [zero_le_one.trans (gram_background_K Ht)])
  have hG₁ : (1+3*K/2)*G ≤ C := by unfold C; rw [hk]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity [zero_le_one.trans (gram_background_K Ht)])
  refine ⟨(chartWeightedRate_bound Ht p (hA' i).2.1).trans ?_,(chartWeightedRate_bound Ht p (hG' i).1).trans ?_,
    chartFirstRate_eq hw H ht hm s hy i hD,?_⟩
  · rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA₁ hε.le) (by positivity)
  · rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG₁ (by positivity)) (by positivity)
  · intro hr
    have h := rate_phase_projection Ht (p := p) hy (hD i 2) ((hG' i).2 hr)
    refine h.trans ?_
    rw [← mul_div_assoc,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hG₁ (by positivity)) (sq_nonneg _)

end GPFilament.LiftRate

end
