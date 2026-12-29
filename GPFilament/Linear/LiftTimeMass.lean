/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftTimeBounds
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.ProjectionsSizes

/-! # Integrating the inverse-radius bound over the moving tube -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function
open scoped ContDiff Interval

namespace GPFilament.LiftTime

open LiftSize Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem log_ge_one {ε : ℝ} (he : 0 < ε) (heL : ε ≤ Real.exp (-1)) :
    1 ≤ |Real.log ε| := by
  have hh := (Real.log_le_log he heL).trans_eq (Real.log_exp _)
  linarith only [hh,neg_le_abs (Real.log ε)]

theorem radius_log_le {B : FilamentData} (he : 0 < B.ε) (hd : 0 < B.d) (hd₁ : B.d ≤ 1)
    (he₄ : B.ε ≤ 1 / 4) (heL : B.ε ≤ Real.exp (-1)) :
    1 / 2 + Real.log B.R ≤ 3 * |Real.log B.ε| := by
  have h := projection_log_radius he he₄ hd hd₁
  change Real.log B.R ≤ _ at h
  linarith only [h, log_ge_one he heL]

theorem disc_sq_bound {R M : ℝ} (hR : 1 ≤ R) {f : ℝ² → ℝ}
    (hf : ContinuousOn f (closedBall 0 R))
    (h : ∀ y ∈ ball (0 : ℝ²) R, f y ≤ M * (max 1 ‖y‖)⁻¹ ^ 2) :
    (∫ y in ball 0 R, f y) ≤ M * (2 * Real.pi * (1 / 2 + Real.log R)) := by
  have hw : Continuous (fun y : ℝ² ↦ (max 1 ‖y‖)⁻¹ ^ 2) :=
    ((continuous_const.max continuous_norm).inv₀ (fun y ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne')).pow 2
  calc
    _ ≤ ∫ y in ball 0 R, M * (max 1 ‖y‖)⁻¹ ^ 2 :=
      setIntegral_mono_on
        ((hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
        (((hw.const_mul _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
          ball_subset_closedBall) measurableSet_ball h
    _ = _ := by rw [integral_const_mul, inverse_radius_mass hR]

theorem material_mass_bound {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd₁ : B.d ≤ 1) (he₄ : B.ε ≤ 1 / 4) (heL : B.ε ≤ Real.exp (-1))
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {A : ℝ} (_hA : 0 ≤ A)
    (h : ∀ s i y, y ∈ ball (0 : ℝ²) B.R → ‖basisRate B t i s y‖ ≤ A * (max 1 ‖y‖)⁻¹) :
    (∫ x, ‖materialLift B a t x‖ ^ 2) ≤ (36 * max K 0 * A ^ 2 * Real.pi) *
      |Real.log B.ε| * B.coeffSq a := by
  let Z := materialLift B a t
  let F (s : ℝ) (y : ℝ²) := B.area t s y * ‖Z (B.point t s y)‖ ^ 2
  let M := 6 * max K 0 * A ^ 2
  let L := |Real.log B.ε|
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he := H.scales.2.2.2.1
  have hd := H.scales.2.2.2.2.1
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hs : Continuous (fun p : ℝ × ℝ² ↦ F p.1 p.2) := by
    have harea := (LiftGeometry.area_smooth H.toIsMovingTube).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) (fun p : ℝ × ℝ² ↦ ⟨mem_univ p,ht⟩)
    exact harea.mul (((materialLift_smooth H ha hp).continuous.comp
      (Regional.point_smooth Hs).continuous).norm.pow 2)
  have hi : IntervalIntegrable (fun s : ℝ ↦ ∫ y in ball 0 B.R, F s y) volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball
      ((hs.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (Set.prod_mono (by rw [uIoc_of_le H.scales.1.le]; exact Ioc_subset_Icc_self)
          ball_subset_closedBall))
  have hdisc (s : ℝ) : ∫ y in ball 0 B.R, F s y ≤ (M * 2 * Real.pi * (3 * L)) * ‖a s‖ ^ 2 := by
    refine (disc_sq_bound hR ((hs.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (M := M * ‖a s‖ ^ 2) fun y hy ↦ ?_).trans ?_
    · have harea := lift_area_bounds H.toIsMovingTube ht s (mem_ball_zero_iff.mp hy).le
      have hA₀ : 0 ≤ (3 / 2 : ℝ) * max K 0 := by positivity
      have hz : ‖Z (B.point t s y)‖ ≤ 2 * ‖a s‖ * (A * (max 1 ‖y‖)⁻¹) := by
        rw [show Z = materialLift B a t from rfl,materialLift_sum H ha hp s hy, Fin.sum_univ_two]
        have hj (i : Fin 2) : ‖(a s i : ℂ) * basisRate B t i s y‖ ≤ ‖a s‖ * (A * (max 1 ‖y‖)⁻¹) := by
          rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
          exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (h s i y hy) (norm_nonneg _) (norm_nonneg _)
        exact ((norm_add_le _ _).trans (add_le_add (hj 0) (hj 1))).trans_eq (by ring)
      exact (mul_le_mul (harea.2.trans (mul_le_mul_of_nonneg_left (H.speed_mem.2.trans (le_max_left K 0))
        (by norm_num))) (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _)
          hA₀).trans_eq (by dsimp only [M]; ring)
    · calc
        _ ≤ (M * ‖a s‖ ^ 2) * (2 * Real.pi * (3 * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (radius_log_le he hd hd₁ he₄ heL)
            (by positivity)) (by dsimp only [M]; positivity)
        _ = _ := by ring
  rw [tube_integral H.toIsMovingTube ht (f := fun x ↦ ‖Z x‖ ^ 2)
    ((materialLift_smooth H ha hp).continuous.norm.pow 2)
    (fun x hx ↦ by simp [Z, materialLift_zero H hp hx])]
  calc
    _ ≤ B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, (M * 2 * Real.pi * (3 * L)) * ‖a s‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on H.scales.1.le hi
        ((ha.continuous.norm.pow 2).const_mul _ |>.intervalIntegrable _ _)
        (fun s _ ↦ hdisc s)) (inv_nonneg.mpr he.le)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; unfold FilamentData.coeffSq M L; ring

end GPFilament.LiftTime

end
