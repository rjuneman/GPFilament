/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticDerivRemainder
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.ExteriorIntegral

/-! # The measurement bounds in the coefficient normalization -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.SymplecticDeriv

open LiftSize LiftStatic LiftTime Projections Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem tube_mass_le {K B t} (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    {f : ℝ³ → ℝ} (hf : Continuous f) (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R,
      B.area t s y * f (B.point t s y)) ≤ ∫ x, f x := by
  let S := {x | Exterior.axisDist (B.curve t) x < B.R}
  let jac := Exterior.tubeJacobian (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t)
  have hρ := LiftGeometry.large_tube H ht
  have hR := LiftGeometry.radius_pos H
  have hInt : IntegrableOn (fun p ↦ jac p * f (B.point t p.1 p.2)) (Ico 0 B.L ×ˢ ball 0 B.R) :=
    (((Exterior.tubeJacobian_continuous hρ.framed).mul
      (hf.comp (tubePoint_smooth hρ.framed).continuous)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (Set.prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  calc
    _ = ∫ s in Ico 0 B.L, ∫ y in ball 0 B.R, jac (s,y) * f (B.point t s y) := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le H.positive.1.le,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      unfold jac Exterior.tubeJacobian FilamentData.area
      ring
    _ = ∫ x in S, f x := (Exterior.integral_tube_nested hρ hR (by linarith) hInt).symm
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hn)

theorem normalized_integral_bound {B : FilamentData} (he : 0 < B.ε) (hL : 0 ≤ B.L)
    {f q : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 B.L) (hq : IntervalIntegrable q volume 0 B.L)
    {C : ℝ} (h : ∀ s ∈ Icc 0 B.L, f s ≤ C * q s) :
    B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, f s) ≤ C * (B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, q s) := by
  calc
    _ ≤ B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, C * q s) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hL hf (hq.const_mul C) h)
        (inv_nonneg.mpr he.le)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

set_option maxHeartbeats 650000 in
theorem moment_mass_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d ≤ 1 →
      B.ε ≤ 1 / 4 → B.ε ≤ Real.exp (-1) →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
        B.coeffSq (B.symplecticMoment t h) ≤ C * |Real.log B.ε| * ∫ x, ‖h x‖ ^ 2 := by
  obtain ⟨A,hA,hAB⟩ := lift_translation_le hw K P
  let N := √(3 / 2 * max K 0) * A
  let C := N ^ 2 * (2 * Real.pi) * 6
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B μ t H hd he₄ heL h hh
  have he := H.scales.2.2.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he₁ : B.ε ≤ 1 := he₄.trans (by norm_num)
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  let L := |Real.log B.ε|
  let F (s : ℝ) (y : ℝ²) := B.area t s y * ‖h (B.point t s y)‖ ^ 2
  let f (s : ℝ) := ∫ y in ball 0 B.R, F s y
  let p := B.symplecticMoment t h
  have hAcont := (area_smooth_slice H.toIsMovingTube ht).continuous
  have hF : Continuous (fun q : Q ↦ F q.1 q.2) :=
    hAcont.mul ((hh.1.continuous.comp (Regional.point_smooth H.toIsRateBackground.toIsStaticBackground).continuous).norm.pow 2)
  have hfc : Continuous f := disc_continuous hF
  have hfn (s : ℝ) : 0 ≤ f s := setIntegral_nonneg measurableSet_ball fun y hy ↦ by
    have := (lift_area_bounds H.toIsMovingTube ht s (mem_ball_zero_iff.mp hy).le).1
    exact mul_nonneg ((by positivity [gram_speed_pos H] : 0 ≤ speed B.γ t / 2).trans this) (sq_nonneg _)
  have hmeasure (i : Fin 2) (s : ℝ) : (p s i) ^ 2 ≤ N ^ 2 * (2 * Real.pi) * (3 * L) * f s := by
    let T (y : ℝ²) := B.area t s y * ⟪Complex.I * B.translation t i s y,h (B.point t s y)⟫_ℝ
    have hm : p s i = ∫ y in ball 0 B.R, T y := rfl
    rw [hm]
    let X (y : ℝ²) : Q := (s,y)
    have hX : Continuous X := continuous_const.prodMk continuous_id
    have hF' := hF.comp hX
    change Continuous (F s) at hF'
    refine (disc_weighted_measurement (f := T) (q := F s) hR hN hF'.continuousOn
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)).trans ?_
    · have hAn := (lift_area_bounds H.toIsMovingTube ht s (mem_ball_zero_iff.mp hy).le).1
      change 0 ≤ B.area t s y * ‖h (B.point t s y)‖ ^ 2
      exact mul_nonneg ((by positivity [gram_speed_pos H] : 0 ≤ speed B.γ t / 2).trans hAn) (sq_nonneg _)
    · have harea := lift_area_bounds H.toIsMovingTube ht s (mem_ball_zero_iff.mp hy).le
      have hAn : 0 ≤ B.area t s y := (by positivity [gram_speed_pos H] : 0 ≤ speed B.γ t / 2).trans harea.1
      have hAr : B.area t s y ≤ 3 / 2 * max K 0 := harea.2.trans
        (mul_le_mul_of_nonneg_left (H.speed_mem.2.trans (le_max_left K 0)) (by norm_num))
      have hT := hAB H hd he₁ s i y hy
      dsimp only [T]
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hAn]
      have hinner := abs_real_inner_le_norm (Complex.I * B.translation t i s y) (h (B.point t s y))
      rw [norm_mul,Complex.norm_I,one_mul] at hinner
      change B.area t s y * |⟪Complex.I * B.translation t i s y,h (B.point t s y)⟫_ℝ| ≤ _
      calc
        _ ≤ B.area t s y * (‖B.translation t i s y‖ * ‖h (B.point t s y)‖) :=
          mul_le_mul_of_nonneg_left hinner hAn
        _ = √(B.area t s y) * ‖B.translation t i s y‖ * √(F s y) := by
          unfold F
          rw [Real.sqrt_mul hAn, Real.sqrt_sq (norm_nonneg _)]
          nlinarith only [congrArg (fun z : ℝ ↦ z * ‖B.translation t i s y‖ * ‖h (B.point t s y)‖)
            (Real.sq_sqrt hAn)]
        _ ≤ N * weight y * √(F s y) := mul_le_mul_of_nonneg_right
          ((mul_le_mul (Real.sqrt_le_sqrt hAr) hT (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by
            dsimp only [N,weight]; ring)) (Real.sqrt_nonneg _)
    · change N ^ 2 * (2 * Real.pi * (1 / 2 + Real.log B.R)) * f s ≤ _
      have h := mul_le_mul_of_nonneg_right (radius_log_le he H.scales.2.2.2.2.1 hd he₄ heL) (hfn s)
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ N ^ 2 * (2 * Real.pi) by positivity)]
  have hp := (symplecticMoment_smooth H.toIsMovingTube ht hh).continuous
  have hpoint (s : ℝ) : ‖p s‖ ^ 2 ≤ (C * L) * f s := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    have h := add_le_add (hmeasure 0 s) (hmeasure 1 s)
    exact h.trans_eq (by dsimp only [C]; ring)
  have hInt : Integrable (fun x ↦ ‖h x‖ ^ 2) := by
    simpa only [norm_iteratedFDeriv_zero] using hh.2 0
  exact (normalized_integral_bound he H.scales.1.le (hp.norm.pow 2 |>.intervalIntegrable _ _)
    (hfc.intervalIntegrable _ _) (fun s _ ↦ hpoint s)).trans
      (mul_le_mul_of_nonneg_left (tube_mass_le H.toIsMovingTube ht (hh.1.continuous.norm.pow 2)
        hInt (fun _ ↦ sq_nonneg _)) (by positivity))

end GPFilament.SymplecticDeriv

end
