/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftGramIntegral
import GPFilament.Linear.LiftGramBounds
public import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftEnergyMass

/-! # The longitudinal energy of the lifts -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem lift_long_density_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → ∀ s (y : ℝ²), y ∈ ball 0 B.R →
        Regional.longDensity B t (B.lift t a) (s,y) ≤
          C * B.ε⁻¹ * (‖B.ε • deriv a s‖ ^ 2 + B.ε ^ 2 * ‖a s‖ ^ 2) * energyRadiusWeight y ^ 2 := by
  obtain ⟨A,hA,hraw⟩ := lift_raw_tangent_bound hw K
  obtain ⟨D,hD,hquot⟩ := lift_quotient_tangent_bound hw K P
  let L := A + D
  let C := 15 * max K 0 * L ^ 2
  have hL : 0 ≤ L := add_nonneg hA hD
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro B μ t H hd he hs he' a ha hp s y hy
  let h := B.lift t a
  let V := B.V (B.point t s y) t
  let χ := B.cut ‖y‖
  let G := energyRadiusWeight y
  let M := L * B.ε * (‖deriv a s‖ + ‖a s‖) * G
  let u := ‖fderiv ℝ h (B.point t s y) (B.tangent t s)‖
  let v := ‖fderiv ℝ (quotient (B.V · t) h) (B.point t s y) (B.tangent t s)‖
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hε := H.toIsMovingTube.positive.2.2.1
  have hχ := Regional.cut_mem B ‖y‖
  have hM : 0 ≤ M := by dsimp [M,G]; positivity [energy_weight_nonneg y]
  have hp₁ : (1 - χ) * u ^ 2 ≤ M ^ 2 := by
    by_cases hr : 2 * B.r₁ ≤ ‖y‖
    · have hχ' : χ = 1 := Regional.cut_one H.toIsRateBackground.toIsStaticBackground hr
      rw [hχ',sub_self,zero_mul]
      exact sq_nonneg _
    · have hu : u ≤ M := (hraw H hs ha hp s y (le_of_not_ge hr) hy).trans (by
        dsimp [M,G]
        gcongr <;> first | exact energy_weight_nonneg y | exact le_add_of_nonneg_right hD)
      exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith [hχ.1])).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu 2)
  have hp₂ : χ * (‖V‖ ^ 2 * v ^ 2) ≤ 4 * M ^ 2 := by
    by_cases hr : ‖y‖ ≤ B.r₁
    · have hχ' : χ = 0 := Regional.cut_zero H.toIsRateBackground.toIsStaticBackground (norm_nonneg _) hr
      rw [hχ',zero_mul]
      positivity
    · have hr' := le_of_not_ge hr
      have hv : v ≤ M := (hquot H hd he ha hp s y hr' hy).trans (by
        dsimp [M,G]
        gcongr <;> first | exact energy_weight_nonneg y | exact le_add_of_nonneg_left hA)
      have hrB : ‖y‖ < Regional.radius B := by
        simpa [Regional.radius,LiftGeometry.radius_eq] using (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
      have hV : ‖V‖ ≤ 2 := by
        rw [show V = B.V (B.point t s y) t from rfl,Regional.norm_V_point H.toIsRateBackground.toIsStaticBackground s hrB]
        have hh := (Regional.modulus_bounds H.toIsRateBackground.toIsStaticBackground hw he' s hrB hr').2
        linarith [hw.lt_one (zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr'))]
      refine (mul_le_of_le_one_left (by positivity) hχ.2).trans ?_
      exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hV 2)
        (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg _) (by norm_num)).trans_eq (by ring)
  have hj : Regional.jac B t (s,y) = B.ε⁻¹ * B.area t s y := by
    unfold Regional.jac Regional.lam Exterior.tubeJacobian FilamentData.area
    ring
  have ht := H.scales.2.2.2.2.2.2.2.2
  have harea := lift_area_bounds H.toIsMovingTube ht s (mem_ball_zero_iff.mp hy).le
  have hj₁ : Regional.jac B t (s,y) ≤ B.ε⁻¹ * (3 / 2 * K) := by
    rw [hj]
    exact mul_le_mul_of_nonneg_left (harea.2.trans
      (mul_le_mul_of_nonneg_left H.speed_mem.2 (by norm_num))) (inv_nonneg.mpr hε.le)
  have hS : ‖deriv a s‖ + ‖a s‖ ≥ 0 := by positivity
  have hsq : (‖deriv a s‖ + ‖a s‖) ^ 2 ≤ 2 * (‖deriv a s‖ ^ 2 + ‖a s‖ ^ 2) := by
    nlinarith only [sq_nonneg (‖deriv a s‖ - ‖a s‖)]
  change Regional.jac B t (s,y) * ((1 - χ) * u ^ 2 + χ * (‖V‖ ^ 2 * v ^ 2)) ≤ _
  calc
    _ ≤ (B.ε⁻¹ * (3 / 2 * K)) * (M ^ 2 + 4 * M ^ 2) :=
      mul_le_mul hj₁ (add_le_add hp₁ hp₂) (by positivity [sub_nonneg.mpr hχ.2,hχ.1]) (by positivity)
    _ = (B.ε⁻¹ * (3 / 2 * K) * 5 * L ^ 2 * B.ε ^ 2 * G ^ 2) *
        (‖deriv a s‖ + ‖a s‖) ^ 2 := by dsimp [M]; ring
    _ ≤ (B.ε⁻¹ * (3 / 2 * K) * 5 * L ^ 2 * B.ε ^ 2 * G ^ 2) *
        (2 * (‖deriv a s‖ ^ 2 + ‖a s‖ ^ 2)) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by
      simp only [C,max_eq_left hK,norm_smul,Real.norm_of_nonneg hε.le]
      change _ = (15 * K * L ^ 2) * B.ε⁻¹ *
        ((B.ε * ‖deriv a s‖) ^ 2 + B.ε ^ 2 * ‖a s‖ ^ 2) * G ^ 2
      ring

set_option maxHeartbeats 850000 in
theorem lift_long_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 / 4 → B.ε ≤ Real.exp (-1) →
      K * B.ε * |Real.log B.ε| ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        B.longForm t (B.lift t a) ≤ C * |Real.log B.ε| *
          (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.ε ^ 2 * B.coeffSq a) := by
  obtain ⟨C,hC,hpoint⟩ := lift_long_density_bound hw K P
  refine ⟨C * (6 * Real.pi),by positivity,?_⟩
  intro B μ t H hd he he' hs hε a ha hp
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he₀ := H.toIsMovingTube.positive.2.2.1
  have hR := gram_radius_ge_one H
  have hstat := H.toIsRateBackground.toIsStaticBackground
  have hR' : B.R < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith
  obtain ⟨δ,hδ,hδV⟩ := Regional.lower_V_off_core hw
  have hh := lift_contDiff_slice H.toIsMovingTube ht ha hp
  let f := Regional.longDensity B t (B.lift t a)
  have hcont := Regional.longDensity_continuousOn hstat hδ (hδV hstat hε) hh
  have hsub : Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R ⊆ univ ×ˢ ball 0 (Regional.radius B) := by
    intro p hp
    exact ⟨mem_univ _,mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hR')⟩
  have hic : IntegrableOn f (Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R) :=
    (hcont.mono hsub).integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hi : IntegrableOn f (uIoc 0 B.L ×ˢ ball 0 B.R) :=
    hic.mono_set (prod_mono (by rw [uIoc_of_le H.scales.1.le]; exact Ioc_subset_Icc_self)
      ball_subset_closedBall)
  let A (s : ℝ) := ‖B.ε • deriv a s‖ ^ 2 + B.ε ^ 2 * ‖a s‖ ^ 2
  have hA (s : ℝ) : 0 ≤ A s := by dsimp [A]; positivity
  have hAc : Continuous A :=
    (((ha.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.continuous.const_smul B.ε).norm.pow 2).add
      ((ha.continuous.norm.pow 2).const_mul _)
  let J := 2 * Real.pi * (1 / 2 + Real.log B.R)
  have hJ : 0 ≤ J := by dsimp [J]; positivity [Real.log_nonneg hR]
  have hbound (s : ℝ) : (∫ y in ball 0 B.R, f (s,y)) ≤ C * B.ε⁻¹ * A s * J := by
    have hg : Continuous (fun y : ℝ² ↦ energyRadiusWeight y ^ 2) :=
      ((continuous_const.max continuous_norm).inv₀ (fun y ↦
        (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne')).pow 2
    have hG : IntegrableOn (fun y : ℝ² ↦ (C * B.ε⁻¹ * A s) * energyRadiusWeight y ^ 2)
        (ball 0 B.R) :=
      ((hg.const_mul _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hf (y : ℝ²) (hy : y ∈ ball 0 B.R) : ‖f (s,y)‖ ≤
        (C * B.ε⁻¹ * A s) * energyRadiusWeight y ^ 2 := by
      have hf₀ : 0 ≤ f (s,y) := Regional.longDensity_nonneg hstat (B.lift t a) (s,y)
        ((mem_ball_zero_iff.mp hy).le.trans hR'.le)
      rw [Real.norm_of_nonneg hf₀]
      exact hpoint H hd (he.trans (by norm_num)) hs hε ha hp s y hy
    refine (le_abs_self _).trans ((norm_integral_le_of_norm_le
      (f := fun y : ℝ² ↦ f (s,y)) hG ((ae_restrict_iff' measurableSet_ball).2
        (Filter.Eventually.of_forall hf))).trans_eq ?_)
    rw [integral_const_mul]
    change _ * (∫ y in ball (0 : ℝ²) B.R, (max 1 ‖y‖)⁻¹ ^ 2) = _
    rw [inverse_radius_mass hR]
  have hlog : Real.log B.ε ≤ -1 :=
    (Real.log_le_log he₀ he').trans_eq (Real.log_exp _)
  have hlog₄ : Real.log 4 ≤ |Real.log B.ε| := by
    have hh := Real.log_le_log he₀ he
    rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num,Real.log_inv] at hh
    linarith [neg_le_abs (Real.log B.ε)]
  have hlogR : Real.log B.R ≤ 2 * |Real.log B.ε| := by
    unfold FilamentData.R
    have hpos : 0 < 4 * B.d := mul_pos (by norm_num) H.toIsMovingTube.positive.2.2.2
    rw [Real.log_div hpos.ne' he₀.ne']
    have hh := Real.log_le_log hpos (show 4 * B.d ≤ 4 by linarith)
    linarith [neg_le_abs (Real.log B.ε)]
  have hJ' : J ≤ 6 * Real.pi * |Real.log B.ε| := by
    dsimp [J]
    have hh : 1 / 2 + Real.log B.R ≤ 3 * |Real.log B.ε| := by
      linarith [neg_le_abs (Real.log B.ε)]
    exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)
  rw [FilamentData.longForm,Regional.longFormOn_eq]
  change (∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R, f (s,y)) ≤ _
  calc
    _ ≤ ∫ s in (0 : ℝ)..B.L, (C * B.ε⁻¹ * J) * A s := by
      exact intervalIntegral.integral_mono_on H.scales.1.le
        (Regional.intervalIntegrable_nested measurableSet_ball hi)
        ((hAc.const_mul _).intervalIntegrable 0 B.L) (fun s _ ↦ (hbound s).trans_eq (by ring))
    _ = C * J * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.ε ^ 2 * B.coeffSq a) := by
      rw [intervalIntegral.integral_const_mul]
      unfold A FilamentData.coeffSq
      have h₁ : IntervalIntegrable (fun s : ℝ ↦ ‖B.ε • deriv a s‖ ^ 2) volume 0 B.L :=
        (((ha.of_le (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).deriv'.continuous.const_smul B.ε).norm.pow 2).intervalIntegrable _ _
      have h₂ : IntervalIntegrable (fun s : ℝ ↦ B.ε ^ 2 * ‖a s‖ ^ 2) volume 0 B.L :=
        ((ha.continuous.norm.pow 2).const_mul (B.ε ^ 2)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul]
      ring
    _ ≤ _ := by
      have hcoeff (u : ℝ → ℝ²) : 0 ≤ B.coeffSq u := by
        unfold FilamentData.coeffSq
        exact mul_nonneg (inv_nonneg.mpr he₀.le) (intervalIntegral.integral_nonneg H.scales.1.le fun _ _ ↦ sq_nonneg _)
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ' hC)
        (add_nonneg (hcoeff (fun s ↦ B.ε • deriv a s)) (mul_nonneg (sq_nonneg B.ε) (hcoeff a)))
      exact h.trans_eq (by ring)

end GPFilament.LiftSize

end
