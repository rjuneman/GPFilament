/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateMaterialJets
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftGramJets

/-! # The exterior spatial decay of the first modulus and phase rates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 600000 in
theorem exterior_modulus_rate_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) {i k : ℕ} (h : i+k ≤ 3) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T μ i k 1 s y t‖ ≤
      (K*(4*(P.factorial : ℝ)*Real.exp 1)+6)*B.ε*‖y‖⁻¹^i := by
  let r := ‖y‖
  let ε := B.ε
  let M := 4*(P.factorial : ℝ)*Real.exp 1
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hi : 0 ≤ r⁻¹ := inv_nonneg.mpr hr₀.le
  have hi₁ : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).mpr hr₁
  have he := H.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K H)
  obtain ⟨hεr,hyR⟩ := gram_scaled_radius H hd hy
  have hL : (1+Real.log r)^P*r⁻¹ ≤ M := by
    have h' := modulus_log_le P hi hr₁ (by rw [inv_mul_cancel₀ hr₀.ne']; norm_num : r⁻¹*r ≤ 4)
    simpa only [M,mul_comm] using h'
  have hpow (j : ℕ) : r ^ (-(j : ℝ)) = r⁻¹^j := by
    rw [Real.rpow_neg hr₀.le,Real.rpow_natCast,inv_pow]
  have hpow₁ : r ^ (-1-(i:ℝ)) = r⁻¹ * r⁻¹^i := by
    rw [sub_eq_add_neg,Real.rpow_add hr₀,Real.rpow_neg_one,hpow]
  have hpow₂ : r ^ (-2-(i:ℝ)) = r⁻¹^2 * r⁻¹^i := by
    rw [sub_eq_add_neg,Real.rpow_add hr₀,hpow,show r^(-2:ℝ) = r⁻¹^2 from hpow 2]
  have htail : (if i = 0 then 1 else ε*r^(1-(i:ℝ))) ≤ 4*r⁻¹^i := by
    by_cases hz : i = 0
    · subst i
      norm_num
    · rw [ite_eq_right hz,sub_eq_add_neg,Real.rpow_add hr₀,Real.rpow_one,hpow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hεr (pow_nonneg hi _)
  have hεx (p : ℝ) (hp : 1 ≤ p) : ε^p ≤ ε := Real.rpow_le_self_of_le_one he.le he₁ hp
  have hh := H.modulusJets i k 1 h (by decide) s y hr hyR
  norm_num only [Nat.one_ne_zero,ite_false,Nat.cast_ofNat,Nat.cast_one] at hh
  change ‖tubeJet B.T μ i k 1 s y t‖ ≤
    K*ε*(1+Real.log r)^P*r^(-1-(i:ℝ))+ε^(15/8:ℝ)*r^(-(i:ℝ))+
      ε^(9/8:ℝ)*(r^(-2-(i:ℝ))+(if i = 0 then 1 else ε*r^(1-(i:ℝ)))) at hh
  rw [hpow₁,hpow₂,hpow] at hh
  have h₀ : K*ε*(1+Real.log r)^P*(r⁻¹*r⁻¹^i) ≤ K*M*ε*r⁻¹^i := by
    have e := mul_le_mul_of_nonneg_left hL (mul_nonneg hK.le (mul_nonneg he.le (pow_nonneg hi i)))
    nlinarith only [e]
  have h₁ : ε^(15/8:ℝ)*r⁻¹^i ≤ ε*r⁻¹^i :=
    mul_le_mul_of_nonneg_right (hεx _ (by norm_num)) (pow_nonneg hi _)
  have h₂ : ε^(9/8:ℝ)*(r⁻¹^2*r⁻¹^i+(if i = 0 then 1 else ε*r^(1-(i:ℝ)))) ≤ 5*ε*r⁻¹^i := by
    have hz : r⁻¹^2 ≤ 1 := pow_le_one₀ hi hi₁
    have e := (add_le_add (mul_le_of_le_one_left (pow_nonneg hi i) hz) htail)
    exact (mul_le_mul (hεx _ (by norm_num)) e
      (by split <;> positivity) he.le).trans_eq (by ring)
  exact hh.trans ((add_le_add (add_le_add h₀ h₁) h₂).trans_eq (by unfold M; ring))

theorem exterior_phase_rate_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) {i k : ℕ} (hi : 1 ≤ i) (h : i+k ≤ 3) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T B.Θ i k 1 s y t‖ ≤
      K*B.ε*(if i = 1 then 1+|Real.log (B.ε*‖y‖)| else ‖y‖^(1-(i:ℝ))) := by
  simpa only [Nat.le_refl,ite_true] using H.phaseJets i k 1 hi h (by decide) s y hr
    (gram_scaled_radius H hd hy).2

end GPFilament.LiftRate

end
