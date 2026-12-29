/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.DiscGeometry

/-! # Uniform radial bounds for the lift coefficients -/

@[expose] public noncomputable section

open Set Metric MeasureTheory

namespace GPFilament.LiftSize

/-- On the rescaled tube, the logarithmic phase bound fits in an inverse-radius envelope. -/
theorem phase_log_le {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (h : ε * r ≤ 4) :
    ε * (1 + |Real.log (ε * r)|) ≤ 16 / r := by
  let x := ε * r
  have hx : 0 < x := mul_pos hε hr
  have hx₄ : x ≤ 4 := h
  apply (le_div_iff₀ hr).2
  calc
    ε * (1 + |Real.log (ε * r)|) * r = x + x * |Real.log x| := by dsimp [x]; ring
    _ ≤ 16 := by
      by_cases h₁ : x ≤ 1
      · rw [abs_of_nonpos (Real.log_nonpos hx.le h₁), ← Real.log_inv]
        have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
        have hm := mul_le_mul_of_nonneg_left hl hx.le
        rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hm
        linarith
      · rw [abs_of_nonneg (Real.log_nonneg (le_of_not_ge h₁))]
        have hl := (Real.log_le_sub_one_of_pos hx).trans (sub_le_sub_right hx₄ 1)
        have hm := (mul_le_mul_of_nonneg_left hl hx.le).trans
          (mul_le_mul_of_nonneg_right hx₄ (by norm_num))
        linarith

/-- A fixed power of the logarithm in a modulus jet is absorbed by the scale. -/
theorem modulus_log_le (P : ℕ) {ε r : ℝ} (hε : 0 ≤ ε) (hr : 1 ≤ r)
    (h : ε * r ≤ 4) : ε * (1 + Real.log r) ^ P ≤ 4 * (P.factorial : ℝ) * Real.exp 1 := by
  have hr₀ := zero_lt_one.trans_le hr
  have hP : (0 : ℝ) < P.factorial := by exact_mod_cast Nat.factorial_pos P
  have hh := (div_le_iff₀ hP).1
    (Real.pow_div_factorial_le_exp (x := 1 + Real.log r) (show 0 ≤ 1 + Real.log r by linarith [Real.log_nonneg hr]) P)
  rw [Real.exp_add, Real.exp_log hr₀] at hh
  calc
    _ ≤ ε * (Real.exp 1 * r * (P.factorial : ℝ)) := mul_le_mul_of_nonneg_left hh hε
    _ = ε * r * ((P.factorial : ℝ) * Real.exp 1) := by ring
    _ ≤ 4 * ((P.factorial : ℝ) * Real.exp 1) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg hP.le (Real.exp_pos _).le)
    _ = _ := by ring

/-- The inverse-radius envelope for the mass, regularized on the unit disc. -/
theorem inverse_radius_mass {R : ℝ} (hR : 1 ≤ R) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin 2)) R, (max 1 ‖y‖)⁻¹ ^ 2) =
      2 * Real.pi * (1 / 2 + Real.log R) := by
  let f (y : EuclideanSpace ℝ (Fin 2)) : ℝ := (max 1 ‖y‖)⁻¹ ^ 2
  have hf : Continuous f :=
    (continuous_const.max continuous_norm).inv₀ (fun y ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne') |>.pow 2
  have hi : IntegrableOn f (ball 0 R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [DiscCoercivity.integral_ball (zero_le_one.trans hR) hi]
  have hcut : (∫ r in (0 : ℝ)..R, r * ∫ t in (0 : ℝ)..2 * Real.pi, f (EuclideanSpace.polar r t)) =
      ∫ r in (0 : ℝ)..R, (2 * Real.pi) * (r * (max 1 r)⁻¹ ^ 2) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (zero_le_one.trans hR)] at hr
    dsimp only [f]
    simp [EuclideanSpace.norm_polar, abs_of_nonneg hr.1]
    ring
  rw [hcut, intervalIntegral.integral_const_mul]
  have hc : Continuous (fun r : ℝ ↦ r * (max 1 r)⁻¹ ^ 2) :=
    continuous_id.mul (((continuous_const.max continuous_id).inv₀ (fun r ↦
      (zero_lt_one.trans_le (le_max_left 1 r)).ne')).pow 2)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 R)]
  have h₀ : (∫ r in (0 : ℝ)..1, r * (max 1 r)⁻¹ ^ 2) = 1 / 2 := by
    calc
      _ = ∫ r in (0 : ℝ)..1, r := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le zero_le_one] at hr
        simp [max_eq_left hr.2]
      _ = _ := by
        simp
  have h₁ : (∫ r in (1 : ℝ)..R, r * (max 1 r)⁻¹ ^ 2) = Real.log R := by
    calc
      _ = ∫ r in (1 : ℝ)..R, r⁻¹ := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hR] at hr
        dsimp only
        rw [max_eq_right hr.1]
        field_simp [(zero_lt_one.trans_le hr.1).ne']
      _ = _ := by
        rw [integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR), div_one]
  rw [h₀, h₁]

/-- The first normal derivative of the added phase has a uniform inverse-radius bound. -/
theorem lift_phase_normal_le {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℂ} {t : ℝ}
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) (s : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖fderiv ℝ (fun z ↦ B.Θ s z t) y‖ ≤ 16 * K / ‖y‖ := by
  obtain ⟨hL, hLK, _, hε, hd₀, hr₁, _⟩ := H.scales
  have hr₀ : 0 < ‖y‖ := zero_lt_one.trans_le (hr₁.trans hr)
  have hK : 0 ≤ K := (hL.trans_le hLK).le
  have hR : 0 < B.R := div_pos (mul_pos (by norm_num) hd₀) hε
  have h2R : 8 * B.d / B.ε = 2 * B.R := by unfold FilamentData.R; ring
  have hy₂ : ‖y‖ < 8 * B.d / B.ε := by rw [h2R]; linarith
  have hy₄ : B.ε * ‖y‖ ≤ 4 := by
    have hh := (le_div_iff₀ hε).1 (show ‖y‖ ≤ 4 * B.d / B.ε from hy)
    linarith [hh]
  have hjet := H.phaseJets 1 0 0 (by decide) (by decide) (by decide) s y hr hy₂
  simp only [tubeJet, iteratedDerivWithin_zero, iteratedDeriv_zero, norm_iteratedFDeriv_one,
    Nat.zero_le, ite_true] at hjet
  calc
    _ ≤ K * B.ε * (1 + |Real.log (B.ε * ‖y‖)|) := hjet
    _ = K * (B.ε * (1 + |Real.log (B.ε * ‖y‖)|)) := by ring
    _ ≤ K * (16 / ‖y‖) := mul_le_mul_of_nonneg_left (phase_log_le hε hr₀ hy₄) hK
    _ = _ := by ring

/-- The spatial modulus jets have an inverse-radius envelope for each normal derivative. -/
theorem lift_modulus_jet_le {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℂ} {t : ℝ}
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) (hε₁ : B.ε ≤ 1)
    {i k : ℕ} (hik : i + k ≤ 3) (s : ℝ)
    {y : EuclideanSpace ℝ (Fin 2)} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T μ i k 0 s y t‖ ≤
      (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 4) * ‖y‖ ^ (-1 - i : ℝ) := by
  obtain ⟨hL, hLK, _, hε, hd₀, hr₁, _⟩ := H.scales
  have hr₀ : 0 < ‖y‖ := zero_lt_one.trans_le (hr₁.trans hr)
  have hK : 0 ≤ K := (hL.trans_le hLK).le
  have hR : 0 < B.R := div_pos (mul_pos (by norm_num) hd₀) hε
  have h2R : 8 * B.d / B.ε = 2 * B.R := by unfold FilamentData.R; ring
  have hy₂ : ‖y‖ < 8 * B.d / B.ε := by rw [h2R]; linarith
  have hy₄ : B.ε * ‖y‖ ≤ 4 := by
    have hh := (le_div_iff₀ hε).1 (show ‖y‖ ≤ 4 * B.d / B.ε from hy)
    linarith [hh]
  have hεr : B.ε ^ (15 / 8 : ℝ) ≤ 4 * ‖y‖ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (Real.rpow_le_self_of_le_one hε.le hε₁ (by norm_num)).trans ((le_div_iff₀ hr₀).2 hy₄)
  have hjet := H.modulusJets i k 0 hik (by decide) s y hr hy₂
  simp only [ite_true, add_zero] at hjet
  have h₁ : K * B.ε * (1 + Real.log ‖y‖) ^ P * ‖y‖ ^ (-1 - i : ℝ) ≤
      K * (4 * (P.factorial : ℝ) * Real.exp 1) * ‖y‖ ^ (-1 - i : ℝ) := by
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (modulus_log_le P hε.le (hr₁.trans hr) hy₄) hK)
      (Real.rpow_nonneg hr₀.le _)
  have h₂ : B.ε ^ (15 / 8 : ℝ) * ‖y‖ ^ (-i : ℝ) ≤ 4 * ‖y‖ ^ (-1 - i : ℝ) := by
    rw [sub_eq_add_neg, Real.rpow_add hr₀, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεr (Real.rpow_nonneg hr₀.le _)
  exact hjet.trans ((add_le_add h₁ h₂).trans_eq (by ring))

end GPFilament.LiftSize

end
