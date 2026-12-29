/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TubePairingDisc
import GPFilament.Linear.DiscPhaseRadial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Radial envelopes for the tube pairing -/

@[expose] public noncomputable section

open Set MeasureTheory Real

namespace GPFilament

open TubePairing

private theorem logWeight_continuous {R : ℝ} :
    ContinuousOn (fun r : ℝ ↦ 1 + Real.log (R/r)) (Icc 1 R) :=
  continuousOn_const.add (Real.continuousOn_log.comp
    (continuousOn_const.div continuousOn_id (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne'))
    (fun _ hr ↦ div_ne_zero (zero_lt_one.trans_le (hr.1.trans hr.2)).ne'
      (zero_lt_one.trans_le hr.1).ne'))

private theorem logWeight_ge_one {R r : ℝ} (hr : r ∈ Icc 1 R) :
    1 ≤ 1 + Real.log (R/r) :=
  le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ (zero_lt_one.trans_le hr.1)).mpr (by simpa using hr.2)))

private theorem integral_compare {R : ℝ} (hR : 1 ≤ R) {p q : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 1 R)) (hq : ContinuousOn q (Icc 1 R))
    (hle : ∀ r ∈ Icc 1 R, p r ≤ q r) :
    (∫ r in (1 : ℝ)..R, p r) ≤ ∫ r in (1 : ℝ)..R, q r :=
  intervalIntegral.integral_mono_on hR (hp.intervalIntegrable_of_Icc hR)
    (hq.intervalIntegrable_of_Icc hR) hle

private theorem weighted_square_add {R : ℝ} (hR : 1 ≤ R) {p q w : ℝ → ℝ}
    (hp : ContinuousOn p (Icc 1 R)) (hq : ContinuousOn q (Icc 1 R))
    (hw : ContinuousOn w (Icc 1 R)) (hw₀ : ∀ r ∈ Icc 1 R, 0 ≤ w r) :
    √(∫ r in (1 : ℝ)..R, (p r+q r)^2*w r) ≤
      √(∫ r in (1 : ℝ)..R, p r^2*w r) + √(∫ r in (1 : ℝ)..R, q r^2*w r) := by
  let A := ∫ r in (1 : ℝ)..R, p r^2*w r
  let B := ∫ r in (1 : ℝ)..R, q r^2*w r
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hR fun r hr ↦ mul_nonneg (sq_nonneg _) (hw₀ r hr)
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg hR fun r hr ↦ mul_nonneg (sq_nonneg _) (hw₀ r hr)
  let f (r : ℝ) := p r*√(w r)
  let g (r : ℝ) := q r*√(w r)
  have eA : (∫ r in (1 : ℝ)..R, f r^2) = A := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR] at hr
    dsimp only [f]
    rw [mul_pow,Real.sq_sqrt (hw₀ r hr)]
  have eB : (∫ r in (1 : ℝ)..R, g r^2) = B := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR] at hr
    dsimp only [g]
    rw [mul_pow,Real.sq_sqrt (hw₀ r hr)]
  have hcs := DiscPhase.interval_cauchy hR (hp.mul (continuous_sqrt.comp_continuousOn hw))
    (hq.mul (continuous_sqrt.comp_continuousOn hw))
  change (∫ r in (1 : ℝ)..R, |f r| * |g r|) ≤
    √(∫ r in (1 : ℝ)..R, f r^2)*√(∫ r in (1 : ℝ)..R, g r^2) at hcs
  rw [eA,eB] at hcs
  have hcross : (∫ r in (1 : ℝ)..R, p r*q r*w r) ≤ √A*√B :=
    (integral_compare hR ((hp.mul hq).mul hw)
      ((hp.mul (continuous_sqrt.comp_continuousOn hw)).abs.mul
        (hq.mul (continuous_sqrt.comp_continuousOn hw)).abs) (fun r hr ↦ by
          change p r*q r*w r ≤ |f r| * |g r|
          rw [← abs_mul]
          have he : f r*g r = p r*q r*w r := by
            dsimp only [f,g]
            rw [show p r*√(w r)*(q r*√(w r)) = p r*q r*(√(w r))^2 by ring,Real.sq_sqrt (hw₀ r hr)]
          rw [he]
          exact le_abs_self _)).trans hcs
  have he : (∫ r in (1 : ℝ)..R, (p r+q r)^2*w r) =
      A+B+2*(∫ r in (1 : ℝ)..R, p r*q r*w r) := by
    calc
      _ = ∫ r in (1 : ℝ)..R, (p r^2*w r+q r^2*w r)+2*(p r*q r*w r) := by
        apply intervalIntegral.integral_congr
        intro r _
        ring
      _ = _ := by
        have hiA : IntervalIntegrable (fun r ↦ p r^2*w r) volume 1 R :=
          ((hp.pow 2).mul hw).intervalIntegrable_of_Icc hR
        have hiB : IntervalIntegrable (fun r ↦ q r^2*w r) volume 1 R :=
          ((hq.pow 2).mul hw).intervalIntegrable_of_Icc hR
        have hiC : IntervalIntegrable (fun r ↦ p r*q r*w r) volume 1 R :=
          ((hp.mul hq).mul hw).intervalIntegrable_of_Icc hR
        rw [intervalIntegral.integral_add (hiA.add hiB) (hiC.const_mul 2),
          intervalIntegral.integral_add hiA hiB,intervalIntegral.integral_const_mul]
  change √_ ≤ √A+√B
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [he]
  nlinarith only [hcross,Real.sq_sqrt hA,Real.sq_sqrt hB]

private theorem weighted_square_scale {R c : ℝ} (hc : 0 ≤ c) (p w : ℝ → ℝ) :
    √(∫ r in (1 : ℝ)..R, (c*p r)^2*w r) = c*√(∫ r in (1 : ℝ)..R, p r^2*w r) := by
  simp_rw [mul_pow,mul_assoc]
  rw [intervalIntegral.integral_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc]

/-- L10: the sizes of the phase and of the amplitude of a source are monotone, homogeneous and subadditive. -/
theorem pairing_size_calculus {R : ℝ} (hR : 1 ≤ R) {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc 1 R)) (hq : ContinuousOn q (Icc 1 R)) (hp₀ : ∀ r ∈ Icc 1 R, 0 ≤ p r) (hq₀ : ∀ r ∈ Icc 1 R, 0 ≤ q r) :
    ((∀ r ∈ Icc 1 R, p r ≤ q r) → phaseSize R p ≤ phaseSize R q ∧ amplitudeSize R p ≤ amplitudeSize R q) ∧
    (∀ c ≥ 0, phaseSize R (fun r ↦ c * p r) = c * phaseSize R p ∧ amplitudeSize R (fun r ↦ c * p r) = c * amplitudeSize R p) ∧
    phaseSize R (fun r ↦ p r + q r) ≤ phaseSize R p + phaseSize R q ∧ amplitudeSize R (fun r ↦ p r + q r) ≤ amplitudeSize R p + amplitudeSize R q := by
  let W (r : ℝ) := √(1+Real.log (R/r))
  have hW : ContinuousOn W (Icc 1 R) := continuous_sqrt.comp_continuousOn logWeight_continuous
  have hi {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 1 R)) :
      IntervalIntegrable (fun r ↦ p r*W r*r) volume 1 R :=
    ((hp.mul hW).mul continuousOn_id).intervalIntegrable_of_Icc hR
  constructor
  · intro hle
    have hs (n : ℕ) : (∫ r in (1 : ℝ)..R, p r^2*r^n) ≤ ∫ r in (1 : ℝ)..R, q r^2*r^n :=
      integral_compare hR ((hp.pow 2).mul (continuousOn_id.pow n)) ((hq.pow 2).mul (continuousOn_id.pow n))
        (fun r hr ↦ mul_le_mul_of_nonneg_right ((sq_le_sq₀ (hp₀ r hr) (hq₀ r hr)).mpr (hle r hr))
          (pow_nonneg (zero_le_one.trans hr.1) n))
    exact ⟨add_le_add (integral_compare hR ((hp.mul hW).mul continuousOn_id) ((hq.mul hW).mul continuousOn_id)
      (fun r hr ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle r hr) (Real.sqrt_nonneg _))
        (zero_le_one.trans hr.1))) (Real.sqrt_le_sqrt (hs 3)),
      Real.sqrt_le_sqrt (by simpa only [pow_one] using hs 1)⟩
  constructor
  · intro c hc
    constructor
    · unfold phaseSize
      have he : (∫ r in (1 : ℝ)..R, c*p r*W r*r) = c*(∫ r in (1 : ℝ)..R, p r*W r*r) := by
        simp_rw [mul_assoc]
        rw [intervalIntegral.integral_const_mul]
      change (∫ r in (1 : ℝ)..R, c*p r*W r*r) + _ = _
      rw [he,weighted_square_scale hc p (fun r ↦ r^3),mul_add]
    · exact weighted_square_scale hc p id
  constructor
  · have he : (∫ r in (1 : ℝ)..R, (p r+q r)*W r*r) =
        (∫ r in (1 : ℝ)..R, p r*W r*r)+(∫ r in (1 : ℝ)..R, q r*W r*r) := by
      simp_rw [add_mul]
      exact intervalIntegral.integral_add (hi hp) (hi hq)
    have h : √(∫ r in (1 : ℝ)..R, (p r+q r)^2*r^3) ≤
        √(∫ r in (1 : ℝ)..R, p r^2*r^3) + √(∫ r in (1 : ℝ)..R, q r^2*r^3) :=
      weighted_square_add hR hp hq (continuousOn_id.pow 3)
      (fun r hr ↦ pow_nonneg (zero_le_one.trans hr.1) 3)
    unfold phaseSize
    change (∫ r in (1 : ℝ)..R, (p r+q r)*W r*r) + _ ≤ _
    rw [he]
    dsimp only [W]
    linarith only [h]
  · exact weighted_square_add hR hp hq continuousOn_id (fun _ hr ↦ zero_le_one.trans hr.1)

private theorem logWeight_sq_le {R r : ℝ} (hr : r ∈ Icc 1 R) :
    (1+Real.log (R/r))^2 ≤ 4*(R/r) := by
  have hx : 0 < R/r := div_pos (zero_lt_one.trans_le (hr.1.trans hr.2)) (zero_lt_one.trans_le hr.1)
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  rw [Real.log_sqrt hx.le] at hl
  have h : 1+Real.log (R/r) ≤ 2*√(R/r) := by linarith
  calc
    _ ≤ (2*√(R/r))^2 := pow_le_pow_left₀ (zero_le_one.trans (logWeight_ge_one hr)) h 2
    _ = _ := by rw [mul_pow,Real.sq_sqrt hx.le]; norm_num

private theorem invSquare_integral {R : ℝ} (hR : 1 ≤ R) :
    (∫ r in (1 : ℝ)..R, r⁻¹ ^ 2) ≤ 1 := by
  have hzero : (0 : ℝ) ∉ uIcc 1 R := by rw [uIcc_of_le hR]; norm_num
  have h := integral_rpow (a := 1) (b := R) (r := -2) (.inr ⟨by norm_num,hzero⟩)
  norm_num [show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one] at h
  simp only [inv_pow]
  rw [h]
  linarith [inv_nonneg.mpr (zero_le_one.trans hR)]

private theorem invSqrt_integral {R : ℝ} :
    (∫ r in (1 : ℝ)..R, r ^ (-(1/2) : ℝ)) = 2*(√R-1) := by
  rw [integral_rpow (Or.inl (by norm_num)),show (-(1/2):ℝ)+1=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.one_rpow]
  ring

private theorem inverse_sizes {R : ℝ} (hR : 1 ≤ R) :
    phaseSize R (fun r ↦ r⁻¹) ≤ 3*R ∧ amplitudeSize R (fun r ↦ r⁻¹) = √(Real.log R) := by
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hW := continuous_sqrt.comp_continuousOn (logWeight_continuous (R := R))
  have hsqrt : ContinuousOn (fun r : ℝ ↦ r^(-(1/2):ℝ)) (Icc 1 R) :=
    continuousOn_id.rpow_const (fun _ hr ↦ Or.inl (zero_lt_one.trans_le hr.1).ne')
  have h₁ := integral_compare hR ((hinv.mul hW).mul continuousOn_id) (hsqrt.const_mul (√R))
    (fun r hr ↦ by
      have hr₀ := zero_lt_one.trans_le hr.1
      have h := Real.log_le_sub_one_of_pos (div_pos hpos hr₀)
      calc
        r⁻¹*√(1+Real.log (R/r))*r = √(1+Real.log (R/r)) := by field_simp
        _ ≤ √(R/r) := Real.sqrt_le_sqrt (by linarith)
        _ = √R*r^(-(1/2):ℝ) := by rw [Real.sqrt_div hpos.le,Real.rpow_neg hr₀.le,← Real.sqrt_eq_rpow,div_eq_mul_inv])
  rw [intervalIntegral.integral_const_mul,invSqrt_integral] at h₁
  have h₁' : (∫ r in (1 : ℝ)..R, r⁻¹*√(1+Real.log (R/r))*r) ≤ 2*R := by
    refine h₁.trans ?_
    nlinarith only [Real.sq_sqrt hpos.le,Real.sqrt_nonneg R]
  have h₂ := integral_compare hR ((hinv.pow 2).mul (continuousOn_id.pow 3))
    (continuousOn_const (c := R)) (fun r hr ↦ by
      calc
        r⁻¹ ^ 2*r^3 = r := by field_simp [(zero_lt_one.trans_le hr.1).ne']
        _ ≤ R := hr.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₂
  have h₂' : √(∫ r in (1 : ℝ)..R, r⁻¹ ^ 2*r^3) ≤ R :=
    Real.sqrt_le_iff.mpr ⟨hpos.le,h₂.trans (by nlinarith)⟩
  refine ⟨(add_le_add h₁' h₂').trans_eq (by ring),?_⟩
  unfold amplitudeSize
  congr 1
  have hlog : (∫ r in (1 : ℝ)..R, r⁻¹) = Real.log R :=
    (integral_inv_of_pos zero_lt_one hpos).trans (by rw [div_one])
  rw [← hlog]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hR] at hr
  field_simp [(zero_lt_one.trans_le hr.1).ne']

private theorem pure_log_sizes {R : ℝ} (hR : 1 ≤ R) :
    phaseSize R (fun r ↦ 1+Real.log (R/r)) ≤ 6*R^2 ∧
      amplitudeSize R (fun r ↦ 1+Real.log (R/r)) ≤ 2*R := by
  let L (r : ℝ) := 1+Real.log (R/r)
  have hL : ContinuousOn L (Icc 1 R) := logWeight_continuous
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have hprod (r : ℝ) (hr : r ∈ Icc 1 R) : L r^2*r ≤ 4*R := by
    have hr₀ := zero_lt_one.trans_le hr.1
    exact (mul_le_mul_of_nonneg_right (logWeight_sq_le hr) hr₀.le).trans_eq (by field_simp)
  have h₁ := integral_compare hR ((hL.mul (continuous_sqrt.comp_continuousOn hL)).mul continuousOn_id)
    (continuousOn_const (c := 4*R)) (fun r hr ↦ by
      have hL₁ : 1 ≤ L r := logWeight_ge_one hr
      have hs : √(L r) ≤ L r := Real.sqrt_le_self_iff.mpr (Or.inr hL₁)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hL₁))
        (zero_le_one.trans hr.1)).trans (by simpa only [pow_two] using hprod r hr))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₁
  have h₁' : (∫ r in (1 : ℝ)..R, L r*√(L r)*r) ≤ 4*R^2 := h₁.trans (by nlinarith)
  have h₂ := integral_compare hR ((hL.pow 2).mul (continuousOn_id.pow 3))
    (continuousOn_const (c := 4*R^3)) (fun r hr ↦ by
      calc
        L r^2*r^3 = (L r^2*r)*r^2 := by ring
        _ ≤ (4*R)*R^2 := mul_le_mul (hprod r hr)
          (pow_le_pow_left₀ (zero_le_one.trans hr.1) hr.2 2) (sq_nonneg _) (by positivity)
        _ = _ := by ring)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₂
  have h₂' : √(∫ r in (1 : ℝ)..R, L r^2*r^3) ≤ 2*R^2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,h₂.trans (by nlinarith only [pow_nonneg hpos.le 3])⟩
  have h₃ := integral_compare hR ((hL.pow 2).mul continuousOn_id)
    (continuousOn_const (c := 4*R)) hprod
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₃
  exact ⟨(add_le_add h₁' h₂').trans_eq (by ring),Real.sqrt_le_iff.mpr ⟨by positivity,h₃.trans (by nlinarith)⟩⟩

private theorem inverse_cube_sizes {R : ℝ} (hR : 1 ≤ R) :
    phaseSize R (fun r ↦ r⁻¹ ^ 3) ≤ 2*√(1+Real.log R) ∧
      amplitudeSize R (fun r ↦ r⁻¹ ^ 3) ≤ 1 := by
  let B := 1+Real.log R
  have hB : 1 ≤ B := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hW := continuous_sqrt.comp_continuousOn (logWeight_continuous (R := R))
  have hinv : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have h₁ := integral_compare hR (((hinv.pow 3).mul hW).mul continuousOn_id)
    ((hinv.pow 2).const_mul (√B)) (fun r hr ↦ by
      have hr₀ := zero_lt_one.trans_le hr.1
      have hlog : 1+Real.log (R/r) ≤ B :=
        add_le_add_right (Real.log_le_log (div_pos (zero_lt_one.trans_le hR) hr₀)
          (div_le_self (zero_le_one.trans hR) hr.1)) _
      calc
        r⁻¹ ^ 3*√(1+Real.log (R/r))*r = √(1+Real.log (R/r))*r⁻¹ ^ 2 := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlog) (sq_nonneg _))
  rw [intervalIntegral.integral_const_mul] at h₁
  change _ ≤ √B*(∫ r in (1 : ℝ)..R, r⁻¹ ^ 2) at h₁
  have h₁' : (∫ r in (1 : ℝ)..R, r⁻¹ ^ 3*√(1+Real.log (R/r))*r) ≤ √B :=
    h₁.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (invSquare_integral hR) (Real.sqrt_nonneg B))
  have h₂ (n : ℕ) (hn : n ≤ 4) :
      (∫ r in (1 : ℝ)..R, (r⁻¹ ^ 3)^2*r^n) ≤ 1 := by
    refine (integral_compare hR (((hinv.pow 3).pow 2).mul (continuousOn_id.pow n)) (hinv.pow 2) ?_).trans
      (invSquare_integral hR)
    intro r hr
    have hpow : r^n ≤ r^4 := pow_le_pow_right₀ hr.1 hn
    calc
      _ ≤ (r⁻¹ ^ 3)^2*r^4 := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = r⁻¹ ^ 2 := by field_simp [(zero_lt_one.trans_le hr.1).ne']
  have h₂' : √(∫ r in (1 : ℝ)..R, (r⁻¹ ^ 3)^2*r^3) ≤ 1 :=
    (Real.sqrt_le_sqrt (h₂ 3 (by norm_num))).trans_eq Real.sqrt_one
  have h₃' : √(∫ r in (1 : ℝ)..R, (r⁻¹ ^ 3)^2*r) ≤ 1 := by
    simpa only [pow_one,Real.sqrt_one] using Real.sqrt_le_sqrt (h₂ 1 (by norm_num))
  have hs : 1 ≤ √B := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB
  exact ⟨(add_le_add h₁' (h₂'.trans hs)).trans_eq (by ring),h₃'⟩

private theorem polynomial_log_sizes {R : ℝ} (hR : 1 ≤ R) (P : ℕ) :
    phaseSize R (fun r ↦ r⁻¹ ^ 2 * (1+Real.log r)^P) ≤ 2*(1+Real.log R)^(P+2) ∧
      amplitudeSize R (fun r ↦ r⁻¹ * (1+Real.log r)^P) ≤ (1+Real.log R)^(P+1) := by
  let B := 1+Real.log R
  let p (r : ℝ) := r⁻¹ ^ 2
  let q (r : ℝ) := r⁻¹
  let L (r : ℝ) := 1+Real.log r
  have hB : 1 ≤ B := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hc : 0 ≤ B^P := pow_nonneg (zero_le_one.trans hB) P
  have hq : ContinuousOn q (Icc 1 R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hp : ContinuousOn p (Icc 1 R) := hq.pow 2
  have hL : ContinuousOn L (Icc 1 R) :=
    continuousOn_const.add (Real.continuousOn_log.mono (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne'))
  have hL₁ (r : ℝ) (hr : r ∈ Icc 1 R) : 1 ≤ L r := le_add_of_nonneg_right (Real.log_nonneg hr.1)
  have hL₂ (r : ℝ) (hr : r ∈ Icc 1 R) : L r ≤ B :=
    add_le_add_right (Real.log_le_log (zero_lt_one.trans_le hr.1) hr.2) _
  have hpn : ∀ r ∈ Icc 1 R, 0 ≤ p r := fun r _ ↦ sq_nonneg (q r)
  have hqn : ∀ r ∈ Icc 1 R, 0 ≤ q r := fun _ hr ↦ inv_nonneg.mpr (zero_le_one.trans hr.1)
  have compare {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 1 R)) (hn : ∀ r ∈ Icc 1 R, 0 ≤ f r) :
      phaseSize R (fun r ↦ f r*L r^P) ≤ B^P*phaseSize R f ∧
        amplitudeSize R (fun r ↦ f r*L r^P) ≤ B^P*amplitudeSize R f := by
    have hs := (pairing_size_calculus hR hf hf hn hn).2.1 (B^P) hc
    obtain ⟨h₁,h₂⟩ := (pairing_size_calculus hR (hf.mul (hL.pow P)) (hf.const_mul (B^P))
      (fun r hr ↦ mul_nonneg (hn r hr) (pow_nonneg (zero_le_one.trans (hL₁ r hr)) P))
      (fun r hr ↦ mul_nonneg hc (hn r hr))).1 (fun r hr ↦
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hL₁ r hr)) (hL₂ r hr) P)
          (hn r hr)).trans_eq (mul_comm _ _))
    exact ⟨h₁.trans_eq hs.1,h₂.trans_eq hs.2⟩
  have hlog : (∫ r in (1 : ℝ)..R, q r) = Real.log R := by
    exact (integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hR)).trans (by rw [div_one])
  have hW := continuous_sqrt.comp_continuousOn (logWeight_continuous (R := R))
  have hP₁ := integral_compare hR ((hp.mul hW).mul continuousOn_id) (hq.const_mul B) (fun r hr ↦ by
    have hr₀ := zero_lt_one.trans_le hr.1
    have h : 1+Real.log (R/r) ≤ B := add_le_add_right
      (Real.log_le_log (div_pos (zero_lt_one.trans_le hR) hr₀) (div_le_self (zero_le_one.trans hR) hr.1)) _
    calc
      p r*√(1+Real.log (R/r))*r = √(1+Real.log (R/r))*q r := by
        dsimp only [p,q]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt h).trans
        (Real.sqrt_le_self_iff.mpr (Or.inr hB))) (hqn r hr))
  rw [intervalIntegral.integral_const_mul,hlog] at hP₁
  change (∫ r in (1 : ℝ)..R, p r*√(1+Real.log (R/r))*r) ≤ _ at hP₁
  have hP₂ : (∫ r in (1 : ℝ)..R, p r^2*r^3) = Real.log R := by
    rw [← hlog]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR] at hr
    dsimp only [p,q]
    field_simp [(zero_lt_one.trans_le hr.1).ne']
  have hS : √(Real.log R) ≤ B :=
    (Real.sqrt_le_sqrt (by dsimp only [B]; linarith)).trans (Real.sqrt_le_self_iff.mpr (Or.inr hB))
  have hP : phaseSize R p ≤ 2*B^2 := by
    unfold phaseSize
    rw [hP₂]
    have hlogB : Real.log R ≤ B := by dsimp only [B]; linarith
    have hB₂ := mul_le_mul_of_nonneg_left hlogB (zero_le_one.trans hB)
    have hBB := mul_le_mul_of_nonneg_right hB (zero_le_one.trans hB)
    nlinarith only [hP₁,hS,hB₂,hBB]
  have hQ : amplitudeSize R q ≤ B := (inverse_sizes hR).2.le.trans hS
  constructor
  · exact ((compare hp hpn).1.trans (mul_le_mul_of_nonneg_left hP hc)).trans_eq
      (by rw [pow_add]; ring)
  · exact ((compare hq hqn).2.trans (mul_le_mul_of_nonneg_left hQ hc)).trans_eq
      (by rw [pow_succ])

/-- L10: the sizes that occur in the estimates for the lifts. The radius is `R = 4d/ε`. -/
theorem pairing_envelopes : ∃ C, ∀ {R : ℝ}, 1 ≤ R →
    phaseSize R (fun r ↦ r⁻¹) ≤ C * R ∧ phaseSize R (fun r ↦ 1 + Real.log (R / r)) ≤ C * R ^ 2 ∧ phaseSize R (fun r ↦ r⁻¹ ^ 3) ≤ C * √(1 + Real.log R) ∧
    amplitudeSize R (fun r ↦ r⁻¹) ≤ √(Real.log R) ∧ amplitudeSize R (fun r ↦ 1 + Real.log (R / r)) ≤ C * R ∧ amplitudeSize R (fun r ↦ r⁻¹ ^ 3) ≤ C ∧
    ∀ P : ℕ, phaseSize R (fun r ↦ r⁻¹ ^ 2 * (1 + Real.log r) ^ P) ≤ C * (1 + Real.log R) ^ (P + 2) ∧
      amplitudeSize R (fun r ↦ r⁻¹ * (1 + Real.log r) ^ P) ≤ C * (1 + Real.log R) ^ (P + 1) := by
  refine ⟨6,fun {R} hR ↦ ?_⟩
  obtain ⟨hp₁,hq₁⟩ := inverse_sizes hR
  obtain ⟨hp₂,hq₂⟩ := pure_log_sizes hR
  obtain ⟨hp₃,hq₃⟩ := inverse_cube_sizes hR
  have hB : 0 ≤ 1+Real.log R := by linarith [Real.log_nonneg hR]
  refine ⟨hp₁.trans (by linarith),hp₂,hp₃.trans (by linarith [Real.sqrt_nonneg (1+Real.log R)]),
    hq₁.le,hq₂.trans (by linarith),hq₃.trans (by norm_num),fun P ↦ ?_⟩
  obtain ⟨hp,hq⟩ := polynomial_log_sizes hR P
  exact ⟨hp.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hB _)),
    hq.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 6) (pow_nonneg hB (P+1)))⟩

/-- The logarithm `L(εr) = 1 + |log (εr)|` of the paper, in terms of `R = 4d/ε`. -/
theorem physical_log_le {ε d r : ℝ} (hε : 0 < ε) (hd : 0 < d) (hr : 1 ≤ r) (hrR : r ≤ 4 * d / ε) :
    1 + |Real.log (ε * r)| ≤ (1 + |Real.log (4 * d)|) * (1 + Real.log (4 * d / ε / r)) := by
  have hr₀ := zero_lt_one.trans_le hr
  have h₄ : 0 < 4*d := by positivity
  let x := 4*d/ε/r
  have hx : 1 ≤ x := (le_div_iff₀ hr₀).mpr (by simpa using hrR)
  have hl := Real.log_nonneg hx
  have he : Real.log (ε*r) = Real.log (4*d) - Real.log x := by
    rw [← Real.log_div h₄.ne' (zero_lt_one.trans_le hx).ne']
    congr 1
    dsimp only [x]
    field_simp
  change 1 + |Real.log (ε*r)| ≤ (1+|Real.log (4*d)|)*(1+Real.log x)
  rw [he]
  have h := abs_add_le (Real.log (4*d)) (-(Real.log x))
  rw [← sub_eq_add_neg,abs_neg,abs_of_nonneg hl] at h
  nlinarith only [h,mul_nonneg (abs_nonneg (Real.log (4*d))) hl]

end GPFilament
