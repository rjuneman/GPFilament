/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateConnectionDensity
public import GPFilament.Linear.LiftRateConnectionRadial
import GPFilament.Linear.LiftRateCoreBounds
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftGramArea

/-! # The bound for the connection density on the fixed core -/

@[expose] public noncomputable section

open Set Metric
open scoped InnerProductSpace ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem weighted_sum_norm (a : ℝ²) (z : Fin 2 → ℂ) {M : ℝ} (h : ∀ i, ‖z i‖ ≤ M) :
    ‖∑ i, (a i : ℂ) * z i‖ ≤ 2*‖a‖*M := by
  have hh (i : Fin 2) : ‖(a i : ℂ) * z i‖ ≤ ‖a‖*M := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (h _) (norm_nonneg _) (norm_nonneg _)
  rw [Fin.sum_univ_two]
  exact ((norm_add_le ..).trans (add_le_add (hh 0) (hh 1))).trans_eq (by ring)

theorem connectionDensity_core_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Function.Periodic a B.L →
      B.ε ≤ 1 → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        |derivWithin (fun r ↦ connectionDensity B a r (s,y)) (Icc 0 B.T) t| ≤
          C * B.c * ‖a s‖^2 * connectionWeight B.ε y := by
  obtain ⟨A,hA,hAB⟩ := coreTranslation_time_bounds hw
  let k := max 1 (2*K)
  let N := 4*A^2*(3/2*max K 0)*(3*max K 0+1)
  let C := N*k^3
  have hk : 1 ≤ k := le_max_left _ _
  have hk₀ := zero_lt_one.trans_le hk
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro P B μ H t ht a ha hp he₁ hsmall s y hy
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hK := gram_background_K Ht
  have he := Ht.scales.2.2.2.1
  have hyR : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
    linarith only [Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]))
  have hJ (i : Fin 2) := hAB Ht he₁ hsmall s i y hy
  have hf := weighted_sum_norm (a s) (fun i ↦ translationCore B t s i y) (fun i ↦ (hJ i).1)
  have hg := weighted_sum_norm (a s) (fun i ↦ coreRate B s i y t) (fun i ↦ (hJ i).2.1)
  have hh := weighted_sum_norm (a s) (fun i ↦ coreRate₂ B s i y t) (fun i ↦ (hJ i).2.2.1)
  let f := dephasedLift B a s y t
  let g := dephasedRate B a s y t
  let j := dephasedRate₂ B a s y t
  let b := fieldDivergence (B.Y · t) (B.point t s y)
  let a₀ := B.area t s y
  let n := 2*‖a s‖*A
  have hn : 0 ≤ n := by unfold n; positivity
  have hb : |b| ≤ 3*K := LiftStatic.lift_divergence_le Ht _
  have harea : |a₀| ≤ (3/2)*K := (gram_area_value Ht s (mem_ball_zero_iff.mp hyR).le).1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hIn (z : ℂ) (hz : ‖z‖ ≤ n) : |⟪Complex.I*z,f⟫_ℝ| ≤ n^2 := by
    have H := abs_real_inner_le_norm (Complex.I*z) f
    rw [norm_mul,Complex.norm_I,one_mul] at H
    exact H.trans ((mul_le_mul hz hf (norm_nonneg _) hn).trans_eq (by ring))
  have hD := (connectionDensity_derivative H ht ha hp s hyR).derivWithin (uniqueDiffOn_Icc hT t ht)
  change derivWithin (fun r ↦ connectionDensity B a r (s,y)) (Icc 0 B.T) t =
    B.c*a₀*(b*⟪Complex.I*g,f⟫_ℝ+⟪Complex.I*j,f⟫_ℝ) at hD
  have hraw : |derivWithin (fun r ↦ connectionDensity B a r (s,y)) (Icc 0 B.T) t| ≤ N*B.c*‖a s‖^2 := by
    rw [hD,abs_mul,abs_mul,abs_of_nonneg hc]
    have hh₁ : |b*⟪Complex.I*g,f⟫_ℝ| ≤ 3*K*n^2 := by
      rw [abs_mul]
      exact mul_le_mul hb (hIn g hg) (abs_nonneg _) (by positivity [hK])
    have h₁ := (abs_add_le (b*⟪Complex.I*g,f⟫_ℝ) ⟪Complex.I*j,f⟫_ℝ).trans
      (add_le_add hh₁ (hIn j hh))
    have h₂ : 0 ≤ B.c*((3/2)*K) := by positivity [hK]
    have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left harea hc) h₁ (abs_nonneg _) h₂
    refine h₃.trans_eq ?_
    have h := zero_le_one.trans hK
    simp only [N,max_eq_left h,n]
    ring
  have hyr : max 1 ‖y‖ ≤ k :=
    max_le_max le_rfl (hy.trans (mul_le_mul_of_nonneg_left Ht.scales.2.2.2.2.2.2.1 (by norm_num)))
  have hW : 1 ≤ k^3 * connectionWeight B.ε y := by
    have h₁ : k⁻¹ ≤ (max 1 ‖y‖)⁻¹ := inv_anti₀ (zero_lt_one.trans_le (le_max_left _ _)) hyr
    have h₂ := pow_le_pow_left₀ (inv_nonneg.mpr hk₀.le) h₁ 3
    have h₃ : (max 1 ‖y‖)⁻¹^3 ≤ connectionWeight B.ε y := by
      unfold connectionWeight
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have hh := mul_le_mul_of_nonneg_left (h₂.trans h₃) (pow_nonneg hk₀.le 3)
    rwa [mul_comm (k^3),← mul_pow,inv_mul_cancel₀ hk₀.ne',one_pow] at hh
  refine hraw.trans ?_
  have h := mul_le_mul_of_nonneg_left hW (show 0 ≤ N*B.c*‖a s‖^2 by positivity)
  dsimp only [C]
  nlinarith only [h]

end GPFilament.LiftRate

end
