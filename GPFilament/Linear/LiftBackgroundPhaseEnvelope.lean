/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundEnvelopes

/-! # A decaying majorant for the spatial derivative of the phase rate -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def phaseRateWeight (ε r : ℝ) : ℝ :=
  ε ^ (7/8 : ℝ) / r ^ (3/2 : ℝ) + ε ^ (17/8 : ℝ)

theorem modulus_rate_first_decay {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t) (he₁ : B.ε ≤ 1)
    (s : ℝ) (y : ℝ²) (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    let M := K * radialLogConstant P
    let C := (M+3)*(1+8*B.d)
    ‖tubeJet B.T μ 1 0 1 s y t‖ ≤ C * phaseRateWeight B.ε ‖y‖ ∧
      B.ε * ‖tubeJet B.T μ 0 1 1 s y t‖ ≤ C * phaseRateWeight B.ε ‖y‖ := by
  intro M C
  let r := ‖y‖
  let e := B.ε
  let L := e ^ (7/8 : ℝ) / r ^ (3/2 : ℝ)
  let N := e ^ (17/8 : ℝ)
  have he : 0 < e := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have hK := h.positive.1.le.trans h.scales.1
  have hM : 0 ≤ M := by unfold M radialLogConstant; positivity
  have hr₁ : 1 ≤ r := h.scales.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hl : 0 ≤ L := by unfold L; positivity
  have hn : 0 ≤ N := by unfold N; positivity
  have hR : e*r ≤ 8*B.d := by
    rw [mul_comm]
    exact (le_div_iff₀ he).mp hy.le
  have hR₂ : r ^ (3/2 : ℝ) ≤ r ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
  have hR₃ : r ^ (3/2 : ℝ) ≤ r ^ 3 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr₁ (by norm_num)
  have hE : e ≤ e ^ (7/8 : ℝ) := by
    nth_rw 1 [← Real.rpow_one e]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hE₁ : e ^ (9/8 : ℝ) ≤ e ^ (7/8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hE₂ : e ^ (15/8 : ℝ) ≤ e ^ (9/8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  have hE₃ : e * e ^ (9/8 : ℝ) = N := by
    unfold N
    rw [show e * e ^ (9/8 : ℝ) = e ^ (1:ℝ) * e ^ (9/8:ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add (show 0 < e from he),show (1+9/8:ℝ) = 17/8 by norm_num]
  have hL₁ : M * e / r ^ (1/2 : ℝ) / r ≤ M * L := by
    rw [div_div,show r ^ (1/2:ℝ) * r = r ^ (3/2:ℝ) by
      nth_rw 2 [← Real.rpow_one r]
      rw [← Real.rpow_add hr₀,show (1/2+1:ℝ) = 3/2 by norm_num],mul_div_assoc]
    unfold L
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hE (by positivity)) hM
  have hL₂ : e ^ (15/8 : ℝ) / r ≤ 8 * B.d * L := by
    calc
      _ = e ^ (7/8 : ℝ) * e * r ^ 2 / r / r ^ 2 := by
        have h : e ^ (7/8 : ℝ) * e = e ^ (15/8 : ℝ) := by
          rw [show e ^ (7/8:ℝ) * e = e ^ (7/8:ℝ) * e ^ (1:ℝ) by rw [Real.rpow_one],
            ← Real.rpow_add (show 0 < e from he),show (7/8+1:ℝ) = 15/8 by norm_num]
        rw [h]
        field_simp
      _ = e ^ (7/8 : ℝ) * (e*r) / r ^ 2 := by
        field_simp
      _ ≤ e ^ (7/8 : ℝ) * (8*B.d) / r ^ 2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hR (by positivity)) (by positivity)
      _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hr₀ _) hR₂).trans_eq
        (by unfold L; ring)
  have hL₃ : e ^ (9/8 : ℝ) * r⁻¹ ^ 2 / r ≤ L := by
    calc
      _ = e ^ (9/8 : ℝ) / r ^ 3 := by field_simp
      _ ≤ e ^ (7/8 : ℝ) / r ^ 3 := div_le_div_of_nonneg_right hE₁ (by positivity)
      _ ≤ L := div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hr₀ _) hR₃
  have hL₄ : e * (M * e / r ^ (1/2 : ℝ)) ≤ M*(8*B.d)*L := by
    calc
      _ = (e*r) * (M*e/r ^ (1/2 : ℝ)/r) := by field_simp
      _ ≤ (8*B.d) * (M*L) := mul_le_mul hR hL₁ (by positivity) (by positivity)
      _ = _ := by ring
  have hL₅ : e * (e ^ (15/8 : ℝ) + e ^ (9/8 : ℝ) * (r⁻¹ ^ 2 + 1)) ≤ 3*N := by
    have hh : r⁻¹ ^ 2 ≤ 1 :=
      pow_le_one₀ (inv_nonneg.mpr hr₀.le) ((inv_le_one₀ hr₀).mpr hr₁)
    refine (mul_le_mul_of_nonneg_left (add_le_add hE₂ (mul_le_mul_of_nonneg_left
      (add_le_add hh (le_refl (1:ℝ))) (Real.rpow_nonneg he.le _))) he.le).trans_eq ?_
    have heq : e ^ (9/8 : ℝ) + e ^ (9/8 : ℝ) * (1+1) = 3 * e ^ (9/8 : ℝ) := by ring
    rw [heq,mul_left_comm,hE₃]
  have hC₁ : M + 8*B.d + 1 ≤ C := by unfold C; nlinarith only [mul_nonneg hM hd.le,hd.le]
  have hC₂ : M*(8*B.d) ≤ C := by unfold C; nlinarith only [hM,hd.le]
  have hC₃ : 1 ≤ C := by linarith only [hC₁,hM,hd.le]
  have hC₄ : 3 ≤ C := by unfold C; nlinarith only [hM,hd.le,mul_nonneg hM hd.le]
  constructor
  · have H := modulus_envelope h (i := 1) (k := 0) (q := 1) (by decide) (by decide) s y hr hy
    simp only [Nat.one_ne_zero,ite_false,Nat.cast_one,show (17/8-(1:ℝ))=9/8 by norm_num,pow_one] at H
    refine H.trans ?_
    change (M*e/r^(1/2:ℝ) + e^(15/8:ℝ) + e^(9/8:ℝ)*(r⁻¹^2+e*r))/r ≤ C*(L+N)
    have h' : e ^ (9/8 : ℝ) * (e*r) / r = N := by
      rw [mul_div_assoc,mul_div_cancel_right₀ _ hr₀.ne',mul_comm,hE₃]
    rw [add_div,add_div,mul_add,add_div,h']
    exact (add_le_add (add_le_add hL₁ hL₂) (add_le_add hL₃ le_rfl)).trans
      (by rw [mul_add]; nlinarith only [mul_le_mul_of_nonneg_right hC₁ hl,
        mul_le_mul_of_nonneg_right hC₃ hn])
  · have H := modulus_envelope h (i := 0) (k := 1) (q := 1) (by decide) (by decide) s y hr hy
    simp only [Nat.one_ne_zero,ite_false,ite_true,Nat.cast_one,
      show (17/8-(1:ℝ))=9/8 by norm_num,pow_zero,div_one] at H
    refine (mul_le_mul_of_nonneg_left H he.le).trans ?_
    change e * (M*e/r^(1/2:ℝ) + e^(15/8:ℝ) + e^(9/8:ℝ)*(r⁻¹^2+1)) ≤ C*(L+N)
    rw [add_assoc,mul_add]
    refine (add_le_add hL₄ hL₅).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hC₂ hl) (mul_le_mul_of_nonneg_right hC₄ hn)

end GPFilament.LiftBackground
