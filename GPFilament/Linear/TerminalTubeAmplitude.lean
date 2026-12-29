/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeOuterJets
public import GPFilament.Approximation.StageResidualTubeGeometry
import GPFilament.Linear.AmplitudeTimeSlab
import GPFilament.Linear.TerminalTubeScales

/-! # Slow mixed bounds of the amplitude following the terminal tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slow_amplitude_jets {T T' c ε d A : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hc : 0 < c) (hcT : c*T' = T) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hInv : c⁻¹ ≤ 2*ε⁻¹)
    {f : (ℝ × ℝ) → ℝ² → ℝ}
    (h₀ : JetBound 5 (uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d) (uncurry f) (A*ε^2))
    (h₁ : JetBound 4 (uSet (Icc 0 T') ×ˢ ball (0 : ℝ²) d)
      (uncurry (timeOp T' f)) (A*(ε^(9/4:ℝ)+c*ε^2))) :
    ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², ε • y ∈ ball (0 : ℝ²) d →
      ‖tubeJet T (fun s y t ↦ f (s,t/c) (ε • y)) i k q s y t‖ ≤
        (8*A) * ε^i * ε^(if q = 0 then 2 else 9/4-q : ℝ) := by
  intro i k q hik hq s t ht y hy
  let D := ball (0 : ℝ²) d
  let V := (fun z : ℝ² ↦ ε • z) ⁻¹' D
  have hD : IsOpen D := isOpen_ball
  have hV : IsOpen V := hD.preimage (continuous_id.const_smul ε)
  have hF : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ f p (ε • y))) (uSet (Icc 0 T') ×ˢ V) :=
    h₀.smooth.comp (contDiff_fst.prodMk (contDiff_snd.const_smul ε)).contDiffOn
      (fun _ hp ↦ ⟨hp.1,hp.2⟩)
  have hτ : t/c ∈ Icc 0 T' := ModulationTime.div_mem hc hcT ht
  have H := slow_time_mixed_bound (s := s) hT hT' hc hcT hV hF ht (show y ∈ V from hy) i k q
  rw [tubeJet_normal_dilate hT' hτ hD h₀.smooth ε hy,
    norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le _)] at H
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left h₀.nonneg (pow_pos hε 2)
  have he₂ : ε^2 ≤ ε^(5/4:ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hE (a : ℝ) : ε⁻¹ * ε^(a+1) = ε^a := by
    rw [Real.rpow_add_one hε.ne', ← mul_assoc, mul_comm ε⁻¹, mul_assoc, inv_mul_cancel₀ hε.ne', mul_one]
  have hb₀ : ‖tubeJet T' (fun s y t ↦ f (s,t) y) i k 0 s (ε • y) (t/c)‖ ≤ A*ε^2 :=
    (tubeJet_bound hT' hD h₀.smooth hτ hy i k 0).trans (h₀.bound _ (by omega) _ ⟨⟨mem_univ _,hτ⟩,hy⟩)
  have hb₁ (u : ℕ) (hu : u ≤ 1) :
      ‖tubeJet T' (fun s y t ↦ f (s,t) y) i k (u+1) s (ε • y) (t/c)‖ ≤ A*(ε^(9/4:ℝ)+c*ε^2) := by
    rw [tubeJet_timeOp hT' hτ hD h₀.smooth hy]
    exact (tubeJet_bound hT' hD h₁.smooth hτ hy i k u).trans
      (h₁.bound _ (by omega) _ ⟨⟨mem_univ _,hτ⟩,hy⟩)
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
  interval_cases q
  · have H₀ := H.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb₀ (pow_nonneg hε.le _)) (pow_nonneg (inv_nonneg.mpr hc.le) _))
    simp only [pow_zero, one_mul, ite_true] at H₀ ⊢
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    exact H₀.trans (by
      have h := mul_nonneg (by positivity : 0 ≤ A*ε^i) (sq_nonneg ε)
      nlinarith only [h])
  · have H₁ := H.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb₁ 0 (by decide)) (pow_nonneg hε.le _))
      (pow_nonneg (inv_nonneg.mpr hc.le) _))
    simp only [pow_one, one_ne_zero, ite_false, Nat.cast_one, show (9/4:ℝ)-1 = 5/4 by norm_num] at H₁ ⊢
    refine H₁.trans ?_
    calc
      _ = (A*ε^i)*(c⁻¹*(ε^(9/4:ℝ)+c*ε^2)) := by ring
      _ ≤ (A*ε^i)*(3*ε^(5/4:ℝ)) := mul_le_mul_of_nonneg_left hC₁ (by positivity)
      _ ≤ _ := by
        have h := mul_nonneg (by positivity : 0 ≤ A*ε^i) (Real.rpow_nonneg hε.le (5/4:ℝ))
        nlinarith only [h]
  · have H₂ := H.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb₁ 1 le_rfl) (pow_nonneg hε.le _))
      (pow_nonneg (inv_nonneg.mpr hc.le) _))
    simp only [show (2:ℕ) ≠ 0 by decide, ite_false, Nat.cast_ofNat, show (9/4:ℝ)-2 = 1/4 by norm_num] at H₂ ⊢
    refine H₂.trans ?_
    calc
      _ = (A*ε^i)*(c⁻¹^2*(ε^(9/4:ℝ)+c*ε^2)) := by ring
      _ ≤ (A*ε^i)*(6*ε^(1/4:ℝ)) := mul_le_mul_of_nonneg_left hC₂ (by positivity)
      _ ≤ _ := by
        have h := mul_nonneg (by positivity : 0 ≤ A*ε^i) (Real.rpow_nonneg hε.le (1/4:ℝ))
        nlinarith only [h]

end GPFilament.TerminalTube
