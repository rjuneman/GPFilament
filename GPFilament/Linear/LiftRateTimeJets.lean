/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramJets
public import GPFilament.Linear.LiftGramParameter
import GPFilament.Linear.LiftEnergyRadial

/-! # Second material derivatives of the normal phase and modulus jets -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The time derivative of an evaluated first time jet is the evaluated second time jet. -/
theorem hasDerivWithin_tubeJet_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    {F : ℝ → ℝ² → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) (i : ℕ) (u : Fin i → ℝ²) :
    HasDerivWithinAt (fun τ ↦ tubeJet T F i 0 1 s y τ u)
      (tubeJet T F i 0 2 s y t u) (Icc 0 T) t := by
  let g (τ : ℝ) := iteratedFDeriv ℝ i (fun z ↦ F s z τ) y
  let L : (ℝ² [×i]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ u
  have hgOn : ContDiffOn ℝ ∞ g (Icc 0 T) :=
    (gram_multilinear_smooth hT hD hy hF i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun a ha ↦ ⟨mem_univ s,ha⟩)
  have hg' := hgOn.derivWithin (uniqueDiffOn_Icc hT) (m := ∞) (by simp)
  have hg := (hg'.differentiableOn (by simp) t ht).hasDerivWithinAt
  have H := L.hasFDerivAt.comp_hasDerivWithinAt t hg
  simpa only [tubeJet, iteratedDerivWithin_one, iteratedDerivWithin_zero, iteratedDeriv_zero, Function.comp_def,
    L,ContinuousMultilinearMap.apply_apply,show (2 : ℕ) = 1 + 1 by rfl,iteratedDerivWithin_succ,g] using H

/-- The nondecaying second normal phase rate is bounded by the small time-jet allowance. -/
theorem normal_phase_time₂ {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T B.Θ 1 0 2 s y t‖ ≤ B.ε ^ (1 / 8 : ℝ) := by
  simpa only [show ¬ (2 : ℕ) ≤ 1 by decide,ite_false] using
    H.phaseJets 1 0 2 (by decide) (by decide) (by decide) s y hr (gram_scaled_radius H hd hy).2

/-- The second time rate of the modulus has separate decaying and uniform terms. -/
theorem modulus_time₂_bounds {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    let M := K * (4 * (P.factorial : ℝ) * Real.exp 1) + 5
    ‖tubeJet B.T μ 0 0 2 s y t‖ ≤ M / ‖y‖ + B.ε ^ (1 / 8 : ℝ) ∧
      ‖tubeJet B.T μ 1 0 2 s y t‖ ≤ M / ‖y‖ ^ 2 + B.ε ^ (9 / 8 : ℝ) := by
  intro M
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  let r := ‖y‖
  let ε := B.ε
  have he := H.scales.2.2.2.1
  have hK := (zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans H.scales.2.2.2.2.2.2.1)).le
  have hr₁ : 1 ≤ r := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hL : K * ε * (1 + Real.log r) ^ P ≤ K * (4 * (P.factorial : ℝ) * Real.exp 1) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (modulus_log_le P he.le hr₁ hεr) hK
  have heA : ε ^ (15 / 8 : ℝ) ≤ ε :=
    Real.rpow_le_self_of_le_one he.le he₁ (by norm_num)
  have heB : ε ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one he.le he₁ (by norm_num)
  have hinv : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).mpr hr₁
  have hi₀ : 0 ≤ r⁻¹ := inv_nonneg.mpr hr₀.le
  have hm : ε ≤ 4 * r⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hr₀).2 hεr
  have hTail : ε ^ (1 / 8 : ℝ) * ε = ε ^ (9 / 8 : ℝ) := by
    calc
      _ = ε ^ (1/8:ℝ) * ε ^ (1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (show 0 < ε from he)]; norm_num
  have h₀ := H.modulusJets 0 0 2 (by decide) (by decide) s y hr hy'
  have h₁ := H.modulusJets 1 0 2 (by decide) (by decide) s y hr hy'
  norm_num only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,sub_zero,sub_self,neg_zero,Real.rpow_zero,
    mul_one,Nat.reduceEqDiff,ite_false,ite_true,Real.rpow_neg_one] at h₀ h₁
  change _ ≤ K*ε*(1+Real.log r)^P*r⁻¹ + ε^(15/8:ℝ) +
    ε^(1/8:ℝ)*(r^(-2:ℝ)+1) at h₀
  change _ ≤ K*ε*(1+Real.log r)^P*r^(-2:ℝ) + ε^(15/8:ℝ)*r⁻¹ +
    ε^(1/8:ℝ)*(r^(-3:ℝ)+ε) at h₁
  have hP (n : ℕ) : r ^ (-(n : ℝ)) = r⁻¹ ^ n := by
    rw [Real.rpow_neg hr₀.le,Real.rpow_natCast,inv_pow]
  have hP₂ : r^(-2:ℝ) = r⁻¹^2 := hP 2
  have hP₃ : r^(-3:ℝ) = r⁻¹^3 := hP 3
  rw [hP₂] at h₀
  rw [hP₂,hP₃,mul_add,hTail] at h₁
  constructor
  · have hh := mul_le_mul_of_nonneg_right hL hi₀
    have hh' : ε^(1/8:ℝ)*r⁻¹^2 ≤ r⁻¹ :=
      (mul_le_of_le_one_left (sq_nonneg _) heB).trans (by nlinarith only [mul_nonneg hi₀ (sub_nonneg.mpr hinv)])
    rw [div_eq_mul_inv]
    dsimp only [M]
    nlinarith only [h₀,hh,heA,hm,hh']
  · have hh := mul_le_mul_of_nonneg_right hL (sq_nonneg r⁻¹)
    have hh' := mul_le_mul_of_nonneg_right (heA.trans hm) hi₀
    have hh'' : ε^(1/8:ℝ)*r⁻¹^3 ≤ r⁻¹^2 := by
      exact (mul_le_of_le_one_left (pow_nonneg hi₀ _) heB).trans (by nlinarith only [mul_nonneg (sq_nonneg r⁻¹) (sub_nonneg.mpr hinv)])
    change _ ≤ M / r^2 + _
    rw [div_eq_mul_inv,← inv_pow]
    dsimp only [M]
    nlinarith only [h₁,hh,hh',hh'']

end GPFilament.LiftRate

end
