/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.ProjectionsMomentRate
import GPFilament.Linear.ProjectionsTransverse
import GPFilament.Linear.ProjectionsSmooth
import GPFilament.Linear.Regional
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalDisc
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.RegionalCoreEnergy
import GPFilament.Linear.RegionalTubeEnergy

import GPFilament.Linear.LiftTube

/-! # Integration of the differentiated core measurements along the filament -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function
open scoped ContDiff

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem integrated_coreMoment_rate {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hc : Continuous χ)
    (hp : ∀ r, 0 ≤ χ r) {ρ : ℝ} (hχ : ∀ r, ρ ≤ r → χ r = 0) (K : ℝ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0,
      ∀ {P B μ t}, IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → B.ε ≤ 1 →
        B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
        ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h → ∀ i,
          B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, (B.ε * deriv (fun u ↦ B.coreMoment t w χ h i u) s) ^ 2) ≤
            C * (B.longForm t h + B.ε ^ 2 * B.transverseEnergy t w h) := by
  obtain ⟨A,hA,D,hD,hRate⟩ := coreMoment_rate hw hc hχ K
  obtain ⟨d₀,hd₀,hMass⟩ := GPFilament.core_mass hw (K := K)
  obtain ⟨R₀,hR₀,hI⟩ := Regional.splitEnergy_integrable hw
  obtain ⟨e₁,he₁,hs₁⟩ := Regional.eventually_log_small (M := D) (η := 1 / 2)
    (p := 7 / 8) (q := 0) (by norm_num) (by norm_num)
  obtain ⟨e₂,he₂,hs₂⟩ := Regional.eventually_log_small (M := 1 + max K 0) (η := 1)
    (p := 1 / 4) (q := 0) zero_lt_one (by norm_num)
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨M,e₃,he₃,hMass'⟩ := hMass d hd
  let R₁ := max R₀ (max 1 ρ)
  let e₄ := 4 * d / R₁
  have hR₁ : 0 < R₁ := hR₀.trans_le (le_max_left _ _)
  have he₄ : 0 < e₄ := div_pos (by positivity [hd.1]) hR₁
  let C := A * (1 + max M 0)
  refine ⟨C,by dsimp only [C]; positivity,min e₁ (min e₂ (min e₃ e₄)),
    lt_min he₁ (lt_min he₂ (lt_min he₃ he₄)),?_⟩
  intro P B μ t H hBd he he' hmod h hh i
  have hstat := H.toIsRateBackground.toIsStaticBackground
  have hε := H.scales.2.2.2.1
  have hK := Regional.scales hstat |>.1
  have hLL := H.scales.1.le
  have hR : R₁ ≤ B.R := by
    have hh := he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [FilamentData.R,hBd]
    apply (le_div_iff₀ hε).2
    exact (mul_comm R₁ B.ε).le.trans ((le_div_iff₀ hR₁).1 hh)
  have hD₁ : D * B.ε ^ (7 / 8 : ℝ) ≤ 1 / 2 := by
    have hs := hs₁ hε (he.trans (min_le_left _ _))
    rw [Real.rpow_zero,mul_one] at hs
    exact (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Real.log B.ε)])).trans hs
  have hδine : (B.ε ^ (7 / 8 : ℝ) + K * B.ε * |Real.log B.ε|) ^ 2 * |Real.log B.ε| ≤ 1 := by
    let L := |Real.log B.ε|
    let b := B.ε ^ (1 / 2 : ℝ)
    let δ := B.ε ^ (7 / 8 : ℝ) + K * B.ε * L
    have hL : 0 ≤ L := abs_nonneg _
    have hb : 0 ≤ b := Real.rpow_nonneg hε.le _
    have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
    have hεb : B.ε ≤ b := by
      nth_rw 1 [← Real.rpow_one B.ε]
      exact Real.rpow_le_rpow_of_exponent_ge hε he' (by norm_num)
    have hδb : δ ≤ b * (1 + max K 0 * L) := by
      dsimp only [δ]
      have h := Real.rpow_le_rpow_of_exponent_ge hε he' (by norm_num : (1 / 2 : ℝ) ≤ 7 / 8)
      rw [max_eq_left hK.le]
      nlinarith only [h,mul_le_mul_of_nonneg_right hεb (show 0 ≤ K * L by positivity)]
    have hbL : b * (1 + max K 0 * L) * √L ≤ 1 := by
      have ht : √L ≤ 1 + L := by
        nlinarith only [sq_nonneg (√L - 1),Real.sq_sqrt hL]
      have h₂ : b * (1 + max K 0 * L) * √L ≤ (1 + max K 0) * b * (1 + L) ^ 2 := by
        have hm : 1 + max K 0 * L ≤ (1 + max K 0) * (1 + L) := by
          nlinarith only [le_max_right K 0,hL]
        exact ((mul_le_mul (mul_le_mul_of_nonneg_left hm hb) ht (Real.sqrt_nonneg _)
          (by positivity : 0 ≤ b * ((1 + max K 0) * (1 + L)))).trans_eq (by ring))
      have hsmall' : (1 + max K 0) * b * (1 + L) ^ 2 ≤ 1 := by
        change (1 + max K 0) * B.ε ^ (1 / 2 : ℝ) * (1 + |Real.log B.ε|) ^ 2 ≤ 1
        have h₄ := hs₂ hε (he.trans ((min_le_right _ _).trans (min_le_left _ _)))
        rw [Real.rpow_zero,mul_one] at h₄
        have hpow := pow_le_one₀ (show 0 ≤ (1 + max K 0) * B.ε ^ (1 / 4 : ℝ) *
          (1 + |Real.log B.ε|) by positivity) h₄ (n := 2)
        rw [show B.ε ^ (1 / 2 : ℝ) = (B.ε ^ (1 / 4 : ℝ)) ^ 2 by
          rw [← Real.rpow_natCast,← Real.rpow_mul hε.le]; norm_num]
        have hK' : 1 ≤ 1 + max K 0 := le_add_of_nonneg_right (le_max_right _ _)
        nlinarith only [hpow,mul_nonneg (mul_nonneg (zero_le_one.trans hK') (sub_nonneg.mpr hK'))
          (sq_nonneg (B.ε ^ (1 / 4 : ℝ) * (1 + |Real.log B.ε|)))]
      exact h₂.trans hsmall'
    have hδL := (mul_le_mul_of_nonneg_right hδb (Real.sqrt_nonneg _)).trans hbL
    have h := pow_le_one₀ (mul_nonneg hδ (Real.sqrt_nonneg _)) hδL (n := 2)
    rwa [mul_pow,Real.sq_sqrt hL] at h
  let L (s : ℝ) := ∫ y in ball 0 B.R, Regional.longDensity B t h (s,y)
  let E (s : ℝ) := splitEnergy w B.R (B.reduced t w h s)
  let F (s : ℝ) := ∫ y in ball (0 : ℝ²) (4 * B.r₁), ‖B.reduced t w h s y‖ ^ 2
  let δ := B.ε ^ (7 / 8 : ℝ) + K * B.ε * |Real.log B.ε|
  let m (s : ℝ) := B.coreMoment t w χ h i s
  have hIs : IntervalIntegrable E volume 0 B.L :=
    splitEnergy_integrable_slice hw hstat hmod hR₀ ((le_max_left _ _).trans hR) hI hh.1
  obtain ⟨Z,hZ,hZE⟩ := Regional.extend_reduced hstat hw hmod hh.1
  have hFR : 4 * B.r₁ ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hIF : IntervalIntegrable F volume 0 B.L := by
    have h₁ : IntegrableOn (fun p : ℝ × ℝ² ↦ ‖Z p‖ ^ 2)
        (uIoc 0 B.L ×ˢ ball 0 (4 * B.r₁)) :=
      (hZ.continuous.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ²) (4 * B.r₁))) |>.mono_set
          (prod_mono (by rw [uIoc_of_le hLL]; exact Ioc_subset_Icc_self) ball_subset_closedBall)
    have heq : F = fun s ↦ ∫ y in ball (0 : ℝ²) (4 * B.r₁), ‖Z (s,y)‖ ^ 2 := by
      funext s
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      exact congrArg (fun q : ℂ ↦ ‖q‖ ^ 2) (hZE s (ball_subset_closedBall (ball_subset_ball hFR hy))).symm
    rw [heq]
    exact Regional.intervalIntegrable_nested measurableSet_ball h₁
  obtain ⟨a,ha,haV⟩ := Regional.lower_V_off_core hw
  have hIL : IntervalIntegrable L volume 0 B.L := by
    have hs : Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R ⊆ univ ×ˢ ball 0 (Regional.radius B) := by
      intro p hp
      refine ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt ?_)⟩
      rw [Regional.radius,LiftGeometry.radius_eq]
      linarith [Regional.scales hstat |>.2.2.2.1]
    exact Regional.intervalIntegrable_nested measurableSet_ball
      (((Regional.longDensity_continuousOn hstat ha (haV hstat hmod) hh.1).mono hs).integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall (0 : ℝ²) B.R)) |>.mono_set
          (prod_mono (by rw [uIoc_of_le hLL]; exact Ioc_subset_Icc_self) ball_subset_closedBall))
  have hm := coreMoment_smooth hstat hw hmod hc hp hh.1 i
  have him : IntervalIntegrable (fun s ↦ deriv m s ^ 2) volume 0 B.L :=
    ((hm.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.continuous.pow 2).intervalIntegrable _ _
  have hpoint (s : ℝ) : deriv m s ^ 2 ≤ A * (B.ε⁻¹ * L s + E s + δ ^ 2 * F s) :=
    hRate H hmod he' hD₁ ((le_max_right _ _).trans hR) hh.1 i s
  have htime : (∫ s in (0 : ℝ)..B.L, deriv m s ^ 2) ≤
      ∫ s in (0 : ℝ)..B.L, A * (B.ε⁻¹ * L s + E s + δ ^ 2 * F s) :=
    intervalIntegral.integral_mono_on hLL him
      ((((hIL.const_mul _).add hIs).add (hIF.const_mul _)).const_mul _) (fun s _ ↦ hpoint s)
  have hsum₁ := intervalIntegral.integral_add ((hIL.const_mul B.ε⁻¹).add hIs) (hIF.const_mul (δ ^ 2))
  have hsum₂ := intervalIntegral.integral_add (hIL.const_mul B.ε⁻¹) hIs
  rw [intervalIntegral.integral_const_mul,hsum₁,hsum₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at htime
  have hL : (∫ s in (0 : ℝ)..B.L, L s) = B.longForm t h := (Regional.longFormOn_eq _ _).symm
  have hE : B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, E s) ≤ B.transverseEnergy t w h := by
    unfold E FilamentData.transverseEnergy
    exact le_add_of_nonneg_right (integral_nonneg (fun _ ↦ by positivity))
  have hF := hMass' hstat hBd (he.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hh
  have hLong := Regional.longForm_nonneg hstat h
  have hTrans := Regional.transverseEnergy_nonneg hstat h
  have hFar := Regional.farForm_nonneg hstat h
  have hF' : B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, F s) ≤
      max M 0 * |Real.log B.ε| * (B.transverseEnergy t w h + B.farForm t h) :=
    hF.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
      (add_nonneg hTrans hFar))
  have hfar := Regional.farForm_le_longForm hstat ha (haV hstat hmod) hh.1
  have hε₂ : B.ε ^ 2 ≤ 1 := pow_le_one₀ hε.le he'
  simp_rw [mul_pow]
  rw [intervalIntegral.integral_const_mul]
  change B.ε⁻¹ * (B.ε ^ 2 * (∫ s in (0 : ℝ)..B.L, deriv m s ^ 2)) ≤ _
  rw [hL] at htime
  calc
    _ ≤ B.ε⁻¹ * (B.ε ^ 2 * (A * (B.ε⁻¹ * B.longForm t h +
        (∫ s in (0 : ℝ)..B.L, E s) + δ ^ 2 * (∫ s in (0 : ℝ)..B.L, F s)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htime (sq_nonneg _)) (inv_nonneg.mpr hε.le)
    _ = A * (B.longForm t h + B.ε ^ 2 * (B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, E s)) +
        B.ε ^ 2 * δ ^ 2 * (B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, F s))) := by field_simp [hε.ne']
    _ ≤ A * (B.longForm t h + B.ε ^ 2 * B.transverseEnergy t w h +
        B.ε ^ 2 * δ ^ 2 * (max M 0 * |Real.log B.ε| *
          (B.transverseEnergy t w h + B.farForm t h))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left hF' (by positivity))) hA
    _ ≤ _ := by
      have hh' : B.ε ^ 2 * (B.transverseEnergy t w h + B.farForm t h) ≤
          B.ε ^ 2 * B.transverseEnergy t w h + B.longForm t h := by
        rw [mul_add]
        exact add_le_add le_rfl ((mul_le_of_le_one_left hFar hε₂).trans hfar)
      have hd' := mul_le_mul_of_nonneg_right hδine
        (show 0 ≤ B.ε ^ 2 * max M 0 * (B.transverseEnergy t w h + B.farForm t h) by positivity)
      have hf' := mul_le_mul_of_nonneg_left hh' (le_max_right M 0)
      dsimp only [C]
      nlinarith only [mul_le_mul_of_nonneg_left hd' hA,mul_le_mul_of_nonneg_left hf' hA]

end GPFilament.Projections

end
