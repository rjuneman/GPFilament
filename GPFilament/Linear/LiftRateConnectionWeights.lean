/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateConnectionExterior
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftGramArea

/-! # The real weight and coefficient sums in the exterior connection -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem weighted_sum_components (a : ℝ²) (z : Fin 2 → ℂ) {A B : ℝ}
    (hre : ∀ i, |(z i).re| ≤ A) (him : ∀ i, |(z i).im| ≤ B) :
    |(∑ i, (a i : ℂ) * z i).re| ≤ 2 * ‖a‖ * A ∧
      |(∑ i, (a i : ℂ) * z i).im| ≤ 2 * ‖a‖ * B := by
  have he (f : Fin 2 → ℝ) (C : ℝ) (h : ∀ i, |f i| ≤ C) :
      |a 0 * f 0 + a 1 * f 1| ≤ 2 * ‖a‖ * C := by
    have hc := (abs_nonneg _).trans (h 0)
    have hh (i : Fin 2) : |a i * f i| ≤ ‖a‖*C := by
      rw [abs_mul]
      exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (h _) (abs_nonneg _) (norm_nonneg _)
    exact ((abs_add_le ..).trans (add_le_add (hh 0) (hh 1))).trans_eq (by ring)
  rw [Fin.sum_univ_two]
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero]
  exact ⟨he _ _ hre,he _ _ him⟩

theorem exteriorSum_time_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ a s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        let G := exteriorSum w B μ a s y t
        let j := exteriorSumRate w B μ a s y 1 t
        let J := exteriorSumRate w B μ a s y 2 t
        |G.re| ≤ C*‖a s‖/‖y‖^2 ∧ |G.im| ≤ C*‖a s‖/‖y‖ ∧
          |j.re| ≤ C*‖a s‖/‖y‖^2 ∧ |j.im| ≤ C*‖a s‖/‖y‖ ∧
          |J.re| ≤ C*‖a s‖*(‖y‖⁻¹^2+B.ε^(9/8:ℝ)) ∧
          |J.im| ≤ C*‖a s‖*(‖y‖⁻¹^2+B.ε^(1/8:ℝ)) := by
  obtain ⟨A,hA,hAB⟩ := LiftStatic.exterior_jet_time hw K P
  let M := K * (4 * (P.factorial : ℝ) * Real.exp 1) + 5
  let C := 2*(A+max M 0+2)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t H hd he a s y hr hy G j J
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hA' : 2*A ≤ C := by dsimp only [C]; linarith [le_max_right M 0]
  have hM : 2*M ≤ C := by dsimp only [C]; linarith [le_max_left M 0]
  have hC : 4 ≤ C := by dsimp only [C]; linarith [le_max_right M 0]
  have h₁ (i : Fin 2) := hAB H hd he s i y hr hy₀
  have h₂ (i : Fin 2) :
      |(exteriorJetRate w B μ s i y 1 t).re| ≤ A/‖y‖^2 ∧
        |(exteriorJetRate w B μ s i y 1 t).im| ≤ A/‖y‖ := by
    obtain ⟨v,hv,hvr,hvi⟩ := (h₁ i).2.2
    have h₀ := (exteriorJet_time_rates H hd s i hr hy₀).1
    have heq := (h₀.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hv.derivWithin (uniqueDiffOn_Icc hT t ht))
    rw [heq]
    exact ⟨hvr,hvi⟩
  have h₃ (i : Fin 2) := exteriorJet_time₂_bound hw H hd he s i hr hy₀
  have e₁ := weighted_sum_components (a s) (fun i ↦ gramExteriorJet w B μ i s t y)
    (fun i ↦ (h₁ i).1) (fun i ↦ (h₁ i).2.1)
  have e₂ := weighted_sum_components (a s) (fun i ↦ exteriorJetRate w B μ s i y 1 t)
    (fun i ↦ (h₂ i).1) (fun i ↦ (h₂ i).2)
  have e₃ := weighted_sum_components (a s) (fun i ↦ exteriorJetRate w B μ s i y 2 t)
    (fun i ↦ (h₃ i).1) (fun i ↦ (h₃ i).2)
  have hmono (k : ℝ) (hk : 0 ≤ k) : 2 * ‖a s‖ * (A/k) ≤ C*‖a s‖/k := by
    rw [show 2 * ‖a s‖ * (A/k) = (2*A)*‖a s‖/k by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (norm_nonneg _)) hk
  have H' {q f : ℝ} (hf : 0 ≤ f) (hq : 2*q ≤ C) :
      2 * ‖a s‖ * (M/‖y‖^2+q*f) ≤ C*‖a s‖*(‖y‖⁻¹^2+f) := by
    rw [div_eq_mul_inv,← inv_pow]
    have h₄ := mul_le_mul_of_nonneg_right hM (mul_nonneg (norm_nonneg (a s)) (sq_nonneg ‖y‖⁻¹))
    have h₅ := mul_le_mul_of_nonneg_right hq (mul_nonneg (norm_nonneg (a s)) hf)
    nlinarith only [h₄,h₅]
  have hp := H' (q := 1) (f := B.ε^(9/8:ℝ)) (Real.rpow_nonneg H.scales.2.2.2.1.le _)
    (show 2 * (1:ℝ) ≤ C by linarith only [hC])
  rw [one_mul] at hp
  have hq := H' (q := 2) (f := B.ε^(1/8:ℝ)) (Real.rpow_nonneg H.scales.2.2.2.1.le _)
    (show 2 * (2:ℝ) ≤ C by linarith only [hC])
  exact ⟨e₁.1.trans (hmono _ (sq_nonneg _)),e₁.2.trans (hmono _ (norm_nonneg _)),
    e₂.1.trans (hmono _ (sq_nonneg _)),e₂.2.trans (hmono _ (norm_nonneg _)),
    e₃.1.trans hp,e₃.2.trans hq⟩

theorem exteriorWeight_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    |connectionExteriorWeight B μ s y t| ≤
      B.c * ((3/2)*K) * Real.exp (2*(K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3)) := by
  have h := gram_modulus_zero_jet H hd he₁ (k := 0) (q := 0) (by decide) (by decide) s hr hy
  simp only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,norm_iteratedFDeriv_zero] at h
  have he : (μ s y t).re ≤ _ := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h)
  have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2 by norm_num))
  have hχ := pow_le_pow_left₀ (abs_nonneg _) (gram_cutoff_abs_le B y) 2
  rw [sq_abs,one_pow] at hχ
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  unfold connectionExteriorWeight
  simp only [abs_mul,abs_pow,abs_of_nonneg hc,abs_of_pos (Real.exp_pos _),sq_abs]
  have hCA := mul_le_mul_of_nonneg_left (gram_area_value H s hy).1 hc
  have hbase : 0 ≤ B.c * ((3/2)*K) := by
    positivity [(zero_lt_one.trans_le (gram_background_K H)).le]
  have hCAχ := mul_le_mul hCA hχ (sq_nonneg _) hbase
  exact (mul_le_mul hCAχ hh (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

end GPFilament.LiftRate

end
