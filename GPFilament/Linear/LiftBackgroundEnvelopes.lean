/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundCore
import GPFilament.Approximation.InnerFieldValueBounds

/-! # Radial envelopes for the phase and logarithmic amplitude jets -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def radialLogConstant (P : ℕ) : ℝ := 2 ^ P * (Real.exp 1 * P.factorial)

theorem radial_log_le (P : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (1 + Real.log r) ^ P ≤ radialLogConstant P * r ^ (1/2 : ℝ) := by
  have hr₀ := zero_lt_one.trans_le hr
  let e := r ^ (-1/2 : ℝ)
  have he₀ : 0 < e := Real.rpow_pos_of_pos hr₀ _
  have he₁ : e ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)
  have hL : |Real.log e| = (1/2 : ℝ) * Real.log r := by
    rw [abs_of_nonpos (Real.log_nonpos he₀.le he₁)]
    change -Real.log (r ^ (-1/2 : ℝ)) = _
    rw [Real.log_rpow hr₀]
    ring
  have H := InnerField.eps_log_power_le he₀ he₁ P
  rw [hL] at H
  have H₁ : 1 + Real.log r ≤ 2 * (1 + (1/2 : ℝ) * Real.log r) := by linarith
  have H₂ := pow_le_pow_left₀ (by positivity [Real.log_nonneg hr]) H₁ P
  rw [mul_pow] at H₂
  refine H₂.trans ?_
  have h : (1 + (1/2 : ℝ) * Real.log r) ^ P ≤ Real.exp 1 * P.factorial / e :=
    (le_div_iff₀ he₀).mpr (by rwa [mul_comm])
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ) ^ P)).trans_eq ?_
  unfold radialLogConstant e
  rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hr₀.le, div_inv_eq_mul]
  ring

theorem modulus_envelope {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t)
    {i k q : ℕ} (hik : i+k ≤ 3) (hq : q ≤ 2)
    (s : ℝ) (y : ℝ²) (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    let r := ‖y‖
    ‖tubeJet B.T μ i k q s y t‖ ≤
      (K * radialLogConstant P * B.ε / r ^ (1/2 : ℝ) + B.ε ^ (15/8 : ℝ) +
        if q = 0 then 0 else
          B.ε ^ (17/8 - q : ℝ) * (r⁻¹ ^ 2 + if i = 0 then 1 else B.ε * r)) / r ^ i := by
  intro r
  have hr₁ : 1 ≤ r := h.scales.2.1.trans hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have he := h.positive.2.2.1
  have hK : 0 ≤ K := h.positive.1.le.trans h.scales.1
  have hn : r ^ (-(i : ℝ)) = (r ^ i)⁻¹ := by rw [Real.rpow_neg hr₀.le,Real.rpow_natCast]
  have h₁ : r ^ (-1 - i : ℝ) = r⁻¹ * (r ^ i)⁻¹ := by
    rw [sub_eq_add_neg,Real.rpow_add hr₀,hn,Real.rpow_neg hr₀.le,Real.rpow_one]
  have h₂ : r ^ (-2 - i : ℝ) = r⁻¹ ^ 2 * (r ^ i)⁻¹ := by
    rw [sub_eq_add_neg,Real.rpow_add hr₀,hn,Real.rpow_neg hr₀.le,Real.rpow_two,inv_pow]
  have h₃ : r ^ (1 - i : ℝ) = r * (r ^ i)⁻¹ := by
    rw [sub_eq_add_neg,Real.rpow_add hr₀,hn,Real.rpow_one]
  have hs : r ^ (1/2 : ℝ) * r⁻¹ = (r ^ (1/2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hr₀,← Real.rpow_neg hr₀.le]
    congr 1
    norm_num
  have H := h.modulusJets i k q hik hq s y hr hy
  change _ ≤ K * B.ε * (1 + Real.log r) ^ P * r ^ (-1 - i : ℝ) +
    B.ε ^ (15/8 : ℝ) * r ^ (-(i : ℝ)) + (if q = 0 then 0 else
      B.ε ^ (17/8 - q : ℝ) * (r ^ (-2 - i : ℝ) + if i = 0 then 1 else B.ε * r ^ (1 - i : ℝ))) at H
  refine H.trans ?_
  rw [h₁,hn]
  have hlog := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (radial_log_le P hr₁) (mul_nonneg hK he.le))
    (mul_nonneg (inv_nonneg.mpr hr₀.le) (inv_nonneg.mpr (pow_nonneg hr₀.le i)))
  calc
    _ ≤ K * B.ε * (radialLogConstant P * r ^ (1/2 : ℝ)) * (r⁻¹ * (r ^ i)⁻¹) +
        B.ε ^ (15/8 : ℝ) * (r ^ i)⁻¹ +
        (if q = 0 then 0 else B.ε ^ (17/8 - q : ℝ) *
          (r ^ (-2 - i : ℝ) + if i = 0 then 1 else B.ε * r ^ (1 - i : ℝ))) :=
      add_le_add (add_le_add hlog le_rfl) le_rfl
    _ = _ := by
      have hh : K * B.ε * (radialLogConstant P * r ^ (1/2 : ℝ)) * (r⁻¹ * (r ^ i)⁻¹) =
          K * radialLogConstant P * B.ε / r ^ (1/2 : ℝ) * (r ^ i)⁻¹ := by
        calc
          _ = (K * radialLogConstant P * B.ε) * (r ^ (1/2 : ℝ) * r⁻¹) * (r ^ i)⁻¹ := by ring
          _ = _ := by rw [hs]; rfl
      rw [hh,h₂,h₃]
      by_cases hq₀ : q = 0
      · simp only [hq₀,ite_true,add_zero,div_eq_mul_inv]
        ring
      · simp only [hq₀,ite_false]
        by_cases hi₀ : i = 0
        · simp only [hi₀,ite_true,pow_zero,inv_one,mul_one,div_one]
        · simp only [hi₀,ite_false,div_eq_mul_inv]
          ring

theorem phase_log_le {e r R : ℝ} (he : 0 < e) (hr : 1 ≤ r) (hR : e * r ≤ R)
    (hl : 1 ≤ |Real.log e|) :
    1 + |Real.log (e * r)| ≤ (2 + |Real.log R|) * |Real.log e| := by
  have her : 0 < e * r := mul_pos he (zero_lt_one.trans_le hr)
  have h₁ := Real.log_le_log he (by simpa using mul_le_mul_of_nonneg_left hr he.le :
    e ≤ e * r)
  have h₂ := Real.log_le_log her hR
  have hAbs : |Real.log (e * r)| ≤ |Real.log e| + |Real.log R| := by
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log e),abs_nonneg (Real.log R)],
      by linarith [le_abs_self (Real.log R),abs_nonneg (Real.log e)]⟩
  nlinarith only [hAbs,hl,mul_nonneg (abs_nonneg (Real.log R))
    (sub_nonneg.mpr hl)]


def modulusConstant (K : ℝ) (P : ℕ) (d : ℝ) : ℝ :=
  K * radialLogConstant P + 3 + 8*d

theorem modulus_constant_pos {K d : ℝ} (hK : 0 ≤ K) (hd : 0 < d) (P : ℕ) :
    0 < modulusConstant K P d := by
  unfold modulusConstant radialLogConstant
  positivity

theorem modulus_simple {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t) (he₁ : B.ε ≤ 1)
    {i k q : ℕ} (hik : i+k ≤ 3) (hq : q ≤ 2)
    (s : ℝ) (y : ℝ²) (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    ‖tubeJet B.T μ i k q s y t‖ ≤
      modulusConstant K P B.d * (if q ≤ 1 then B.ε else B.ε ^ (1/8 : ℝ)) / ‖y‖ ^ i := by
  let r := ‖y‖
  let E := if q ≤ 1 then B.ε else B.ε ^ (1/8 : ℝ)
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have hK := h.positive.1.le.trans h.scales.1
  have hP : 0 ≤ radialLogConstant P := by unfold radialLogConstant; positivity
  have hr₁ : 1 ≤ r := h.scales.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hE : B.ε ≤ E := by
    unfold E
    split_ifs
    · exact le_rfl
    · nth_rw 1 [← Real.rpow_one B.ε]
      exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hεR : B.ε * r ≤ 8*B.d := by
    rw [mul_comm]
    exact (le_div_iff₀ he).mp hy.le
  have h₀ : K * radialLogConstant P * B.ε / r ^ (1/2 : ℝ) ≤
      K * radialLogConstant P * E :=
    (div_le_self (by positivity)
      (Real.one_le_rpow hr₁ (by norm_num))).trans
        (mul_le_mul_of_nonneg_left hE (by positivity))
  have h₁ : B.ε ^ (15/8 : ℝ) ≤ E :=
    (Real.rpow_le_rpow_of_exponent_ge he he₁ (show (1:ℝ) ≤ 15/8 by norm_num)).trans
      (by rwa [Real.rpow_one])
  have hₚ : (if q = 0 then 0 else
        B.ε ^ (17/8 - q : ℝ) * (r⁻¹ ^ 2 + if i = 0 then 1 else B.ε * r)) ≤
      E * (2+8*B.d) := by
    by_cases hq₀ : q = 0
    · rw [ite_eq_left hq₀]
      positivity [he.le.trans hE]
    · have hqₑ : B.ε ^ (17/8 - q : ℝ) ≤ E := by
        by_cases hq₁ : q ≤ 1
        · have hq' : q = 1 := by omega
          change _ ≤ (if q ≤ 1 then B.ε else _)
          rw [ite_eq_left hq₁,hq',Nat.cast_one]
          simpa only [Real.rpow_one] using
            (Real.rpow_le_rpow_of_exponent_ge he he₁ (show (1:ℝ) ≤ 17/8 - 1 by norm_num))
        · have hq' : q = 2 := by omega
          change _ ≤ (if q ≤ 1 then B.ε else _)
          rw [ite_eq_right hq₁,hq',Nat.cast_ofNat,show (17/8 - (2:ℝ)) = 1/8 by norm_num]
      have hInv : r⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hr₀.le) ((inv_le_one₀ hr₀).mpr hr₁)
      have hI : (if i = 0 then 1 else B.ε * r) ≤ 1+8*B.d := by
        split_ifs <;> linarith
      rw [ite_eq_right hq₀]
      exact mul_le_mul hqₑ (by linarith only [hI,hInv]) (by positivity) (he.le.trans hE)
  refine (modulus_envelope h hik hq s y hr hy).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (add_le_add (add_le_add h₀ h₁) hₚ).trans_eq (by unfold modulusConstant; ring)

end GPFilament.LiftBackground
