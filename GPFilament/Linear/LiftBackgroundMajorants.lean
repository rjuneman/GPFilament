/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundWeightedVolume
public import GPFilament.Linear.LiftBackgroundPhaseEnvelope

/-! # Integral bounds for the mixed, potential and exterior defect envelopes -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ENNReal Interval

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem rpow_add_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a+b)^p ≤ 2^p*(a^p+b^p) := by
  calc
    (a+b)^p ≤ (2*max a b)^p := Real.rpow_le_rpow (add_nonneg ha hb)
      (by linarith [le_max_left a b,le_max_right a b]) hp
    _ = 2^p*(max a b)^p := Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
      rcases le_total a b with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (by positivity)

theorem mixed_majorant_integral {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t C : ℝ} (h : IsTubeBackground w K P B μ t) (hC : 0 ≤ C) :
    let g := (baseTube B t).indicator (fun _ ↦ C*B.ε)
    (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ 3) ∧
      (∫ x, g x ^ 3) ≤ C^3 * baseVolumeConstant K B.d := by
  intro g
  have he := h.positive.2.2.1
  obtain ⟨h₀,hg,hi,hh⟩ := flat_majorant_int h
    (show 0 ≤ C*B.ε by positivity) (show (0:ℝ) < 3 by norm_num)
  simp only [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hi hh
  refine ⟨h₀,hg,hi,hh.trans_eq ?_⟩
  rw [mul_pow,mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ he.ne')]

theorem defect_majorant_integral {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t C : ℝ} (h : IsTubeBackground w K P B μ t) (hC : 0 ≤ C) :
    let g := (baseTube B t).indicator (fun _ ↦ C*B.c*B.ε)
    (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ (3/2:ℝ)) ∧
      (∫ x, g x ^ (3/2:ℝ)) ≤
        C^(3/2:ℝ) * baseVolumeConstant K B.d * B.ε^(3/2:ℝ) * |Real.log B.ε|^(3/2:ℝ) := by
  intro g
  have he := h.positive.2.2.1
  obtain ⟨h₀,hg,hi,hh⟩ := flat_majorant_int h
    (show 0 ≤ C*B.c*B.ε by unfold FilamentData.c; positivity) (by norm_num : (0:ℝ) < 3/2)
  refine ⟨h₀,hg,hi,hh.trans_eq ?_⟩
  have H : C*B.c*B.ε = C*|Real.log B.ε| * (B.ε^3) := by unfold FilamentData.c; ring
  rw [H,Real.mul_rpow (mul_nonneg hC (abs_nonneg _)) (by positivity),
    Real.mul_rpow hC (abs_nonneg _),← Real.rpow_natCast_mul he.le]
  have hP : B.ε^( (3:ℕ) * (3/2:ℝ)) = B.ε^3 * B.ε^(3/2:ℝ) := by
    rw [← Real.rpow_natCast (x := B.ε) (n := 3),← Real.rpow_add he]
    norm_num
  rw [hP]
  field_simp

/-- Flat and radial summands of the pointwise potential envelope on the base tube. -/
def potentialMajorant (B : FilamentData) (t C : ℝ) (x : ℝ³) : ℝ :=
  (baseTube B t).indicator (fun _ ↦ C * B.ε^(17/8:ℝ) * (|Real.log B.ε|+1)) x +
    {x : ℝ³ | 1/2 < B.dist t x ∧ B.dist t x < 8*B.d/B.ε}.indicator
      (fun x ↦ C * (B.ε^(7/8:ℝ) / (max (1/2) (B.dist t x))^(3/2:ℝ))) x

theorem potential_majorant_eq {B : FilamentData} {t C : ℝ} {x : ℝ³}
    (he : 0 < B.ε) (hx : x ∈ baseTube B t) (hr : 1/2 < B.dist t x) :
    potentialMajorant B t C x =
      C * (B.c * B.ε^(1/8:ℝ) + phaseRateWeight B.ε (B.dist t x)) := by
  have hx' : x ∈ {x : ℝ³ | 1/2 < B.dist t x ∧ B.dist t x < 8*B.d/B.ε} := ⟨hr,hx⟩
  rw [potentialMajorant,indicator_of_mem hx,indicator_of_mem hx',max_eq_right hr.le,
    phaseRateWeight,FilamentData.c]
  have H : B.ε^2 * B.ε^(1/8:ℝ) = B.ε^(17/8:ℝ) := by
    rw [← Real.rpow_two,← Real.rpow_add he]
    norm_num
  rw [mul_right_comm (B.ε^2),H]
  ring

theorem potential_majorant_integral {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t C : ℝ} (h : IsTubeBackground w K P B μ t) (hC : 0 ≤ C)
    (he₁ : B.ε ≤ 1) (hLog : 1 ≤ |Real.log B.ε|) (hLogPow : B.ε^(3/16:ℝ)*|Real.log B.ε|^2 ≤ 1)
    (hb : 1/2 < 8*B.d/B.ε) :
    let g := potentialMajorant B t C
    let J := (3*Real.pi)*(K*K)*((1/2 : ℝ)^(-1/4:ℝ) / (1/4))
    (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ (3/2:ℝ)) ∧
      (∫ x, g x ^ (3/2:ℝ)) ≤
        2^(3/2:ℝ) * (C^(3/2:ℝ)*2^(3/2:ℝ)*baseVolumeConstant K B.d + C^(3/2:ℝ)*J) := by
  intro g J
  let L := |Real.log B.ε|
  let p : ℝ := 3/2
  let U := {x : ℝ³ | 1/2 < B.dist t x ∧ B.dist t x < 8*B.d/B.ε}
  let a := (baseTube B t).indicator (fun _ ↦ C * B.ε^(17/8:ℝ) * (L+1))
  let b₀ (x : ℝ³) := C * (B.ε^(7/8:ℝ) / (max (1/2) (B.dist t x))^(3/2:ℝ))
  let b := U.indicator b₀
  have he := h.positive.2.2.1
  have hJ : 0 ≤ J := by
    dsimp [J]
    exact mul_nonneg (mul_nonneg (by positivity [Real.pi_pos]) (mul_self_nonneg K))
      (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num))
  have hU : MeasurableSet U := ((isOpen_lt continuous_const
    (Exterior.continuous_axisDist (B.curve t))).inter
    (isOpen_lt (Exterior.continuous_axisDist (B.curve t)) continuous_const)).measurableSet
  have hU₀ (x : ℝ³) : 0 < max (1/2) (B.dist t x) := (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_left _ _)
  have hb₀ : Continuous b₀ := by
    have H := (continuous_const (y := (1/2:ℝ))).max (Exterior.continuous_axisDist (B.curve t))
    refine continuous_const.mul (continuous_const.div (H.rpow_const (fun x ↦ Or.inl (hU₀ x).ne')) ?_)
    exact fun x ↦ (Real.rpow_pos_of_pos (hU₀ x) _).ne'
  have hbN (x : ℝ³) : 0 ≤ b x := indicator_nonneg (fun _ _ ↦ by
    dsimp only [b₀]
    positivity) x
  have hbM : Measurable b := hb₀.measurable.indicator hU
  obtain ⟨haN,haM,haI,haB⟩ := flat_majorant_int h
    (show 0 ≤ C*B.ε^(17/8:ℝ)*(L+1) by positivity) (show 0 < p by norm_num [p])
  have haBound : (∫ x, a x ^ p) ≤ C^p*2^p*baseVolumeConstant K B.d := by
    have hL : L+1 ≤ 2*L := by dsimp [L]; linarith
    have hL₂ : (L+1)^p ≤ 2^p * L^2 := by
      refine (Real.rpow_le_rpow (by positivity) hL (by norm_num [p])).trans ?_
      rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hLog (by norm_num [p])
    have hE : (B.ε^(17/8:ℝ))^p = B.ε^3*B.ε^(3/16:ℝ) := by
      rw [← Real.rpow_mul he.le,← Real.rpow_natCast,← Real.rpow_add he]
      congr 1
      norm_num [p]
    have hVol : 0 ≤ baseVolumeConstant K B.d := by
      unfold baseVolumeConstant
      exact mul_nonneg (by positivity [Real.pi_pos]) (mul_nonneg (mul_self_nonneg K) (sq_nonneg _))
    refine haB.trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hC (by positivity),hE]
    calc
      _ = C^p * baseVolumeConstant K B.d * (B.ε^(3/16:ℝ)*(L+1)^p) := by
        field_simp
      _ ≤ C^p * baseVolumeConstant K B.d * (B.ε^(3/16:ℝ)*(2^p*L^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL₂ (by positivity)) (by positivity)
      _ = (C^p*2^p*baseVolumeConstant K B.d)*(B.ε^(3/16:ℝ)*L^2) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hLogPow
  have hbE : (fun x ↦ b x ^ p) =
      U.indicator (fun x ↦ (C^p*B.ε^(21/16:ℝ))*decay (B.dist t x)) := by
    funext x
    by_cases hx : x ∈ U
    · rw [show b x = b₀ x from indicator_of_mem hx _,indicator_of_mem hx]
      dsimp only [b₀]
      rw [
        Real.mul_rpow hC (by positivity),Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul he.le,← Real.rpow_mul (hU₀ x).le]
      norm_num [p,decay]
      rw [Real.rpow_neg (hU₀ x).le]
      ring
    · rw [show b x = 0 from indicator_of_notMem hx _,indicator_of_notMem hx,
        Real.zero_rpow (by norm_num [p])]
  obtain ⟨hbI,hbB⟩ := tube_decay_integral h hb
  have hbInt : Integrable (fun x ↦ b x ^ p) := by
    rw [hbE]
    exact (show IntegrableOn (fun x ↦ (C^p*B.ε^(21/16:ℝ))*decay (B.dist t x)) U volume from hbI.const_mul (C^p*B.ε^(21/16:ℝ))).integrable_indicator hU
  have hbBound : (∫ x, b x ^ p) ≤ C^p*J := by
    rw [hbE,integral_indicator hU,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hbB (by positivity)).trans ?_
    have hPow : B.ε^(21/16:ℝ) = B.ε*B.ε^(5/16:ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one B.ε]
      rw [← Real.rpow_add he]
      norm_num
    calc
      _ = C^p*J*B.ε^(5/16:ℝ) := by dsimp only [J]; rw [hPow]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (Real.rpow_le_one he.le he₁ (by norm_num))
  have hgM : Measurable g := haM.add hbM
  have hgNonneg (x : ℝ³) : 0 ≤ g x := add_nonneg (haN x) (hbN x)
  have hBound (x : ℝ³) : g x ^ p ≤ 2^p*(a x ^ p + b x ^ p) :=
    rpow_add_le (haN x) (hbN x) (by norm_num [p])
  have hIntegrable := (haI.add hbInt).const_mul ((2:ℝ)^p)
  have hgInt : Integrable (fun x ↦ g x ^ p) := hIntegrable.mono'
    (((Real.continuous_rpow_const (by norm_num [p])).measurable.comp hgM).aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦
      by rw [Real.norm_of_nonneg (Real.rpow_nonneg (hgNonneg x) _)]; exact hBound x)
  refine ⟨hgNonneg,hgM,hgInt,(integral_mono hgInt hIntegrable hBound).trans ?_⟩
  rw [integral_const_mul]
  change 2^p * (∫ x, a x ^ p + b x ^ p) ≤ _
  rw [integral_add haI hbInt]
  exact mul_le_mul_of_nonneg_left (add_le_add haBound hbBound) (by positivity)

end GPFilament.LiftBackground
