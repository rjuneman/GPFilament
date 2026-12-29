/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeAmplitude
public import GPFilament.Linear.TerminalTubeCoreTime
import GPFilament.Linear.AmplitudeTimeSlab
import GPFilament.Approximation.ModulationTime

/-! # The amplitude and phase rates on the moving terminal tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem fast_cost_le {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hInv : c⁻¹ ≤ 2*ε⁻¹)
    (q : ℕ) {a : ℝ} :
    c⁻¹^q * ε^a ≤ (2:ℝ)^q * ε^(a-q:ℝ) := by
  calc
    _ ≤ (2*ε⁻¹)^q*ε^a := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hInv q) (Real.rpow_nonneg hε.le _)
    _ = _ := by
      rw [mul_pow, mul_assoc, inv_pow, ← Real.rpow_natCast ε, ← Real.rpow_neg hε.le,
        ← Real.rpow_add hε]
      congr 1
      ring_nf

theorem phase_cost_le {c ε A : ℝ} (hc : 0 < c) (hε : 0 < ε) (he₁ : ε ≤ 1) (hA : 0 ≤ A)
    (hInv : c⁻¹ ≤ 2*ε⁻¹) (hSmall : 8*A*ε^(1/8:ℝ) ≤ 1) {q : ℕ} (hq : q ≤ 2) :
    c⁻¹^q * (A*ε^(5/4:ℝ)) ≤ if q ≤ 1 then 1 else ε^(-7/8:ℝ)/2 := by
  calc
    _ = A*(c⁻¹^q * ε^(5/4:ℝ)) := by ring
    _ ≤ A*((2:ℝ)^q*ε^(5/4-q:ℝ)) := mul_le_mul_of_nonneg_left (fast_cost_le hc hε hInv q) hA
    _ ≤ _ := ?_
  interval_cases q
  · simp only [pow_zero,one_mul,Nat.cast_zero,sub_zero,ite_eq_left (by decide : (0:ℕ) ≤ 1)]
    have h := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num : (1/8:ℝ) ≤ 5/4)) hA
    have e := mul_nonneg hA (Real.rpow_nonneg hε.le (1/8:ℝ))
    nlinarith only [h,hSmall,e]
  · simp only [pow_one,Nat.cast_one,ite_eq_left (by decide : (1:ℕ) ≤ 1),
      show (5/4:ℝ)-1 = 1/4 by norm_num]
    have h := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num : (1/8:ℝ) ≤ 1/4)) hA
    have e := mul_nonneg hA (Real.rpow_nonneg hε.le (1/8:ℝ))
    nlinarith only [h,hSmall,e]
  · simp only [show ¬ (2:ℕ) ≤ 1 by decide,ite_false,Nat.cast_ofNat,
      show (5/4:ℝ)-2 = 1/8+(-7/8) by norm_num,Real.rpow_add hε]
    have h := mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hε.le (-7/8:ℝ))
    nlinarith only [h]

theorem amplitude_tube_rates {T T' c ε d A : ℝ}
    (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c) (hcT : c*T' = T)
    (hε : 0 < ε) (he₁ : ε ≤ 1) (hInv : c⁻¹ ≤ 2*ε⁻¹) (hCore : 9*ε ≤ d)
    {f : (ℝ × ℝ) → ℝ² → ℝ}
    (h₀ : JetBound 5 (uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d) (uncurry f) (A*ε^2))
    (h₁ : JetBound 4 (uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d)
      (uncurry (timeOp T' f)) (A*(ε^(9/4:ℝ)+c*ε^2))) :
    TimeJets T (univ ×ˢ ball (0 : ℝ²) 9) 3 (fun p t ↦ f (p.1,t/c) (ε • p.2))
      (A*ε^2) (3*A*ε^(5/4:ℝ)) (6*A*ε^(1/4:ℝ)) := by
  have hA := nonneg_of_mul_nonneg_left h₀.nonneg (pow_pos hε 2)
  have he : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  have hm (y : ℝ²) (hy : y ∈ ball (0 : ℝ²) 9) : ε • y ∈ ball 0 d := by
    rw [mem_ball_zero_iff, norm_smul,Real.norm_of_nonneg hε.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hε).trans_le (by linarith)
  have H := rescaled_spatial_timeJets hT hT' hc hcT isOpen_ball isOpen_ball he hm
    (h₀.of_le_order (by decide : 3 ≤ 5)) (h₁.of_le_order (by decide : 3 ≤ 4))
    (timeOp_jet hT' isOpen_ball h₁)
  have hE (a : ℝ) : ε⁻¹ * ε^(a+1) = ε^a := by
    rw [Real.rpow_add_one hε.ne', ← mul_assoc, mul_comm ε⁻¹, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
  have he₂ : ε^2 ≤ ε^(5/4:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε he₁ (by norm_num)
  have hC₁ : c⁻¹ * (ε^(9/4:ℝ)+c*ε^2) ≤ 3*ε^(5/4:ℝ) := by
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    have h := mul_le_mul_of_nonneg_right hInv (Real.rpow_nonneg hε.le (9/4:ℝ))
    rw [mul_assoc, show (9/4:ℝ) = 5/4+1 by norm_num, hE] at h
    linarith only [h,he₂]
  have hC₂ : c⁻¹^2 * (ε^(9/4:ℝ)+c*ε^2) ≤ 6*ε^(1/4:ℝ) := by
    rw [pow_two, mul_assoc]
    refine (mul_le_mul hInv hC₁ (mul_nonneg (inv_nonneg.mpr hc.le) (by positivity)) (by positivity)).trans_eq ?_
    rw [show (5/4:ℝ) = 1/4+1 by norm_num]
    calc
      _ = 6*(ε⁻¹*ε^(1/4+1:ℝ)) := by ring
      _ = _ := by rw [hE]
  refine H.mono le_rfl ?_ ?_
  · calc
      _ = A*(c⁻¹*(ε^(9/4:ℝ)+c*ε^2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hC₁ hA).trans_eq (by ring)
  · calc
      _ = A*(c⁻¹^2*(ε^(9/4:ℝ)+c*ε^2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hC₂ hA).trans_eq (by ring)

end GPFilament.TerminalTube
