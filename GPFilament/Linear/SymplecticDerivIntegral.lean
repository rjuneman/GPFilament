/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticDerivBounds
public import GPFilament.Linear.LiftTimeMass
import GPFilament.Linear.DiscPhaseRadial
public import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube

/-! # The disc Cauchy–Schwarz bounds for the symplectic measurements -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.SymplecticDeriv

open LiftTime LiftSize LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

def weight (y : ℝ²) : ℝ := (max 1 ‖y‖)⁻¹

theorem weight_continuous : Continuous weight :=
  (continuous_const.max continuous_norm).inv₀ (fun y ↦
    (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne')

theorem weight_nonneg (y : ℝ²) : 0 ≤ weight y := by unfold weight; positivity

theorem disc_integrable {R : ℝ} {f : ℝ² → ℝ} (hf : ContinuousOn f (closedBall 0 R)) :
    IntegrableOn f (ball 0 R) :=
  (hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem disc_continuous {R : ℝ} {f : Q → ℝ} (hf : Continuous f) :
    Continuous (fun s : ℝ ↦ ∫ y in ball 0 R, f (s,y)) := by
  have hc := continuous_parametric_integral_of_continuous (μ := volume.restrict (ball (0 : ℝ²) R))
    (f := fun s y ↦ f (s,y)) hf (isCompact_closedBall (0 : ℝ²) R)
  have he (s : ℝ) : ∫ y in ball (0 : ℝ²) R, f (s,y) = ∫ y in closedBall (0 : ℝ²) R, f (s,y) ∂(volume.restrict (ball (0 : ℝ²) R)) := by
    rw [Measure.restrict_restrict measurableSet_closedBall, inter_eq_right.mpr ball_subset_closedBall]
  simp_rw [he]
  exact hc

theorem disc_weighted_measurement {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C)
    {f q : ℝ² → ℝ} (hq : ContinuousOn q (closedBall 0 R))
    (hqn : ∀ y ∈ ball (0 : ℝ²) R, 0 ≤ q y)
    (hf : ∀ y ∈ ball (0 : ℝ²) R, ‖f y‖ ≤ C * weight y * √(q y)) :
    (∫ y in ball 0 R, f y) ^ 2 ≤ C ^ 2 * (2 * Real.pi * (1 / 2 + Real.log R)) *
      ∫ y in ball 0 R, q y := by
  let M := 2 * Real.pi * (1 / 2 + Real.log R)
  let Q₀ := ∫ y in ball 0 R, q y
  have hM : 0 ≤ M := by dsimp only [M]; positivity [Real.log_nonneg hR]
  have hQ : 0 ≤ Q₀ := setIntegral_nonneg measurableSet_ball hqn
  have hi : IntegrableOn (fun y ↦ C * (weight y * √(q y))) (ball 0 R) :=
    disc_integrable ((weight_continuous.continuousOn.mul
      (continuous_sqrt.comp_continuousOn hq)).const_mul C)
  have hp := norm_integral_le_of_norm_le hi (by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
    exact (hf y hy).trans_eq (by ring))
  rw [integral_const_mul] at hp
  have hCS := DiscPhase.integral_cauchy (μ := volume) (isCompact_closedBall (0 : ℝ²) R)
    measurableSet_ball ball_subset_closedBall measure_ball_lt_top
    weight_continuous.continuousOn (continuous_sqrt.comp_continuousOn hq)
  have he : (∫ y in ball (0 : ℝ²) R, √(q y) ^ 2) = Q₀ := by
    exact setIntegral_congr_fun measurableSet_ball (fun y hy ↦ Real.sq_sqrt (hqn y hy))
  change (∫ y in ball 0 R, |weight y| * |√(q y)|) ≤
    √(∫ y in ball 0 R, weight y ^ 2) * √(∫ y in ball 0 R, √(q y) ^ 2) at hCS
  simp only [abs_of_nonneg (weight_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _),he] at hCS
  rw [show (∫ y in ball (0 : ℝ²) R, weight y ^ 2) = M from inverse_radius_mass hR] at hCS
  have h := pow_le_pow_left₀ (norm_nonneg _) (hp.trans (mul_le_mul_of_nonneg_left hCS hC)) 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow,mul_pow,Real.sq_sqrt hM,Real.sq_sqrt hQ] at h
  exact h.trans_eq (by ring)

theorem longTest_pointwise {w K P B μ t m} (H : IsLiftBackground w K P B μ t)
    (hm : 0 < m) (hlower : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (i : Fin 2) (p : Q)
    (hp : ‖p.2‖ < Regional.radius B) {A : ℝ}
    (hT : ‖test B t i p‖ ≤ A * weight p.2) :
    ‖longTest B t m i h p‖ ≤ (A * √(3 * K * B.ε⁻¹)) * weight p.2 *
      √(Regional.longDensity B t h p) := by
  let α := B.cut ‖p.2‖
  let J := Regional.jac B t p
  let X := uncurry (B.point t)
  let x := X p
  let v := fderiv ℝ h x (B.tangent t p.1)
  let z := fderiv ℝ (regularizedQuotient B t m h) x (B.tangent t p.1)
  let Q₀ := ‖B.V x t‖ * ‖z‖
  let L := Regional.longDensity B t h p
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hε := H.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hJ : 0 ≤ J := (by positivity : 0 ≤ (1 / (2 * K)) * B.ε⁻¹).trans
    (Regional.jac_bounds Hs p hp.le).1
  have hJ' : J ≤ 3 / 2 * K * B.ε⁻¹ :=
    (Regional.jac_bounds Hs p hp.le).2.trans_eq (by ring)
  have hα := Regional.cut_mem B ‖p.2‖
  have hα₁ := sub_nonneg.mpr hα.2
  have hL : 0 ≤ L := Regional.longDensity_nonneg Hs h p hp.le
  have hLeq : L = J * ((1 - α) * ‖v‖ ^ 2 + α * Q₀ ^ 2) := by
    dsimp only [L,Regional.longDensity,Regional.longGrad,Q₀]
    change J * ((1 - α) * ‖v‖ ^ 2 + α * (‖B.V x t‖ ^ 2 *
      ‖fderiv ℝ (quotient (B.V · t) h) x (B.tangent t p.1)‖ ^ 2)) = _
    rw [mul_pow]
    by_cases hα₀ : α = 0
    · simp [hα₀]
    · have hrad : B.r₁ < ‖p.2‖ := lt_of_not_ge (fun hr ↦ hα₀ (Regional.cut_zero Hs (norm_nonneg _) hr))
      have hx : B.r₁ < B.dist t x := by
        change B.r₁ < B.dist t (B.point t p.1 p.2)
        rwa [Regional.dist_point Hs p.1 hp]
      rw [← (quotient_eventually Hs hm hlower h hx).fderiv_eq]
  have hQ : 0 ≤ Q₀ := by dsimp only [Q₀]; positivity
  have hmain_nonneg : 0 ≤ J * ((1 - α) * ‖v‖ + α * Q₀) :=
    mul_nonneg hJ (add_nonneg (mul_nonneg hα₁ (norm_nonneg _)) (mul_nonneg hα.1 hQ))
  have hmain : J * ((1 - α) * ‖v‖ + α * Q₀) ≤ √(3 * K * B.ε⁻¹) * √L := by
    apply (sq_le_sq₀ hmain_nonneg (by positivity : 0 ≤ √(3 * K * B.ε⁻¹) * √L)).mp
    conv_rhs => rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 3 * K * B.ε⁻¹),Real.sq_sqrt hL]
    have h0 := mul_nonneg (sub_nonneg.mpr hα.2) hα.1
    have hh : ((1 - α) * ‖v‖ + α * Q₀) ^ 2 ≤ 2 * ((1 - α) * ‖v‖ ^ 2 + α * Q₀ ^ 2) := by
      nlinarith only [sq_nonneg ((1 - α) * ‖v‖ - α * Q₀),
        mul_nonneg h0 (sq_nonneg ‖v‖),mul_nonneg h0 (sq_nonneg Q₀)]
    calc
      _ = J ^ 2 * ((1 - α) * ‖v‖ + α * Q₀) ^ 2 := by ring
      _ ≤ J ^ 2 * (2 * ((1 - α) * ‖v‖ ^ 2 + α * Q₀ ^ 2)) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = 2 * J * L := by rw [hLeq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hJ']) hL
  have ha := along_axis_pullback H p (hh.differentiable (by simp) x)
  have hb := along_axis_pullback H p
    ((regularizedQuotient_smooth Hs hm hh).differentiable (by simp) x)
  let T := test B t i p
  change ‖(1 - α) * ⟪T,along (axis B t) (h ∘ X) p⟫_ℝ + α *
    ⟪T,rotatedField B t x * along (axis B t) (regularizedQuotient B t m h ∘ X) p⟫_ℝ‖ ≤ _
  rw [ha,hb]
  change ‖(1 - α) * ⟪T,J • v⟫_ℝ + α * ⟪T,rotatedField B t x * (J • z)⟫_ℝ‖ ≤ _
  have h1 := abs_real_inner_le_norm T (J • v)
  rw [norm_smul,Real.norm_of_nonneg hJ] at h1
  have h2 := abs_real_inner_le_norm T (rotatedField B t x * (J • z))
  rw [norm_mul,norm_smul,Real.norm_of_nonneg hJ] at h2
  change |⟪T,rotatedField B t x * (J • z)⟫_ℝ| ≤ _ at h2
  rw [rotatedField,norm_mul,Complex.norm_I,one_mul] at h2
  rw [Real.norm_eq_abs]
  calc
    _ ≤ (1 - α) * (‖T‖ * (J * ‖v‖)) + α * (‖T‖ * (‖B.V x t‖ * (J * ‖z‖))) := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg hα₁,abs_of_nonneg hα.1]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 hα₁) (mul_le_mul_of_nonneg_left h2 hα.1)
    _ = ‖T‖ * (J * ((1 - α) * ‖v‖ + α * Q₀)) := by dsimp only [Q₀]; ring
    _ ≤ (A * weight p.2) * (√(3 * K * B.ε⁻¹) * √L) :=
      mul_le_mul hT hmain hmain_nonneg ((norm_nonneg _).trans hT)
    _ = _ := by ring

end GPFilament.SymplecticDeriv

end
