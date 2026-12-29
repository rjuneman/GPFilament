/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! # The homogeneous Sobolev bound in dimension three -/

@[expose] public section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff FourierTransform LineDeriv SchwartzMap ENNReal RealInnerProductSpace

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace SobolevEmbedding

/-- The Cauchy–Schwarz inequality in terms of squared integrals. -/
theorem integral_mul_le_sqrt {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfi : Integrable (fun x ↦ f x ^ 2) μ) (hgi : Integrable (fun x ↦ g x ^ 2) μ) :
    (∫ x, |f x * g x| ∂μ) ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using (memLp_two_iff_integrable_sq hf).mpr hfi)
    (by simpa using (memLp_two_iff_integrable_sq hg).mpr hgi)
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs, abs_mul] using h

/-- Products of two square-integrable real functions are integrable. -/
theorem integrable_mul_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hfi : Integrable (fun x ↦ f x ^ 2) μ) (hgi : Integrable (fun x ↦ g x ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine ((hfi.add hgi).const_mul (1/2 : ℝ)).mono' (hf.mul hg) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  change |f x| * |g x| ≤ (1/2) * (f x ^ 2 + g x ^ 2)
  have h := sq_nonneg (|f x| - |g x|)
  nlinarith only [h, sq_abs (f x), sq_abs (g x)]

private def radialWeight (x : ℝ³) : ℝ := (‖x‖ * (1 + ‖x‖))⁻¹

private theorem radialWeight_sq : Integrable fun x ↦ radialWeight x ^ 2 := by
  change Integrable (fun x : ℝ³ ↦ ((‖x‖ * (1+‖x‖))⁻¹)^2)
  rw [integrable_fun_norm_addHaar volume (f := fun r : ℝ ↦ ((r * (1+r))⁻¹)^2)]
  have hi : IntegrableOn (fun r : ℝ ↦ (1+r)^(-2 : ℝ)) (Ioi 0) := by
    simpa only [add_comm] using (integrableOn_add_rpow_Ioi_of_lt
      (a := -2) (m := 1) (c := 0) (by norm_num) (by norm_num))
  refine hi.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  have hr' : 0 < r := hr
  have hh : 0 < 1+r := by linarith
  simp only [show Module.finrank ℝ ℝ³ - 1 = 2 by simp, smul_eq_mul, Real.rpow_neg hh.le, Real.rpow_two]
  field_simp [hr'.ne', hh.ne']

private def e (i : Fin 3) : ℝ³ := EuclideanSpace.single i 1

private theorem e_norm (i : Fin 3) : ‖e i‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]

private theorem fourier_dir (f : 𝓢(ℝ³, ℂ)) (i : Fin 3) (ξ : ℝ³) :
    (𝓕 (∂_{e i} f)) ξ = (2 * Real.pi * Complex.I) * (ξ i : ℂ) * (𝓕 f) ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have ht : (inner ℝ · (e i)).HasTemperateGrowth := ((innerSL ℝ).flip (e i)).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht]
  simp [e, EuclideanSpace.inner_single_right, mul_assoc]

private theorem fourier_sq_one (f : 𝓢(ℝ³, ℂ)) (ξ : ℝ³) :
    ((2 * Real.pi) * ‖ξ‖ * ‖(𝓕 f) ξ‖)^2 = ∑ i : Fin 3, ‖(𝓕 (∂_{e i} f)) ξ‖^2 := by
  calc
    _ = ((2 * Real.pi) * ‖(𝓕 f) ξ‖)^2 * ∑ i : Fin 3, (ξ i)^2 := by
      rw [← EuclideanSpace.real_norm_sq_eq]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [fourier_dir, Complex.norm_I, abs_of_nonneg Real.pi_pos.le, mul_pow]
      ring

private theorem fourier_sq_two (f : 𝓢(ℝ³, ℂ)) (ξ : ℝ³) :
    (((2 * Real.pi)^2) * ‖ξ‖^2 * ‖(𝓕 f) ξ‖)^2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ‖(𝓕 (∂_{e j} (∂_{e i} f))) ξ‖^2 := by
  simp_rw [← fourier_sq_one (∂_{e _} f)]
  calc
    _ = ((2 * Real.pi) * ‖ξ‖)^2 * (((2 * Real.pi) * ‖ξ‖ * ‖(𝓕 f) ξ‖)^2) := by ring
    _ = _ := by
      rw [fourier_sq_one, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem dir_norm_le (f : 𝓢(ℝ³, ℂ)) (i : Fin 3) (x : ℝ³) :
    ‖(∂_{e i} f) x‖ ≤ ‖fderiv ℝ (f : ℝ³ → ℂ) x‖ := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simpa only [e_norm, mul_one] using (fderiv ℝ (f : ℝ³ → ℂ) x).le_opNorm (e i)

private theorem dir_dir_norm_le (f : 𝓢(ℝ³, ℂ)) (i j : Fin 3) (x : ℝ³) :
    ‖(∂_{e j} (∂_{e i} f)) x‖ ≤ ‖iteratedFDeriv ℝ 2 (f : ℝ³ → ℂ) x‖ := by
  have he : ((∂_{e i} f : 𝓢(ℝ³,ℂ)) : ℝ³ → ℂ) = fun y ↦ fderiv ℝ (f : ℝ³ → ℂ) y (e i) :=
    funext fun y ↦ SchwartzMap.lineDerivOp_apply_eq_fderiv (e i) f y
  let v : Fin 2 → ℝ³ := ![e j,e i]
  have hv : ∀ a, ‖v a‖ ≤ 1 := by intro a; fin_cases a <;> simp [v, e_norm]
  have hd : (∂_{e j} (∂_{e i} f)) x = iteratedFDeriv ℝ 2 (f : ℝ³ → ℂ) x v := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, he,
      DifferentiableAt.iteratedFDeriv_succ_apply_left'
        ((f.smooth ⊤).differentiable_iteratedFDeriv (m := 1) (by simp) x)]
    simp [v, iteratedFDeriv_one_apply]
  rw [hd]
  exact ((iteratedFDeriv ℝ 2 (f : ℝ³ → ℂ) x).le_opNorm_mul_prod_of_le hv).trans_eq (by simp)

private theorem schwartz_sq (f : 𝓢(ℝ³, ℂ)) : Integrable (fun x ↦ ‖f x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2 (by simp))

private theorem first_energy (f : 𝓢(ℝ³, ℂ)) (hf : Integrable fun x ↦ ‖fderiv ℝ (f : ℝ³ → ℂ) x‖ ^ 2) :
    Integrable (fun ξ ↦ ((2 * Real.pi) * ‖ξ‖ * ‖(𝓕 f) ξ‖)^2) ∧
      ∫ ξ, ((2 * Real.pi) * ‖ξ‖ * ‖(𝓕 f) ξ‖)^2 ≤ 3 * ∫ x, ‖fderiv ℝ (f : ℝ³ → ℂ) x‖^2 := by
  simp_rw [fourier_sq_one]
  refine ⟨integrable_finsetSum _ fun i _ ↦ schwartz_sq (𝓕 (∂_{e i} f)), ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ schwartz_sq (𝓕 (∂_{e i} f))]
  simp only [SchwartzMap.integral_norm_sq_fourier]
  exact (Finset.sum_le_sum fun i _ ↦ integral_mono (schwartz_sq (∂_{e i} f)) hf
    (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (dir_norm_le f i x) 2)).trans_eq (by simp)

private theorem second_energy (f : 𝓢(ℝ³, ℂ)) (hf : Integrable fun x ↦ ‖iteratedFDeriv ℝ 2 (f : ℝ³ → ℂ) x‖ ^ 2) :
    Integrable (fun ξ ↦ (((2 * Real.pi)^2) * ‖ξ‖^2 * ‖(𝓕 f) ξ‖)^2) ∧
      ∫ ξ, (((2 * Real.pi)^2) * ‖ξ‖^2 * ‖(𝓕 f) ξ‖)^2 ≤ 9 * ∫ x, ‖iteratedFDeriv ℝ 2 (f : ℝ³ → ℂ) x‖^2 := by
  simp_rw [fourier_sq_two]
  have h i j := schwartz_sq (𝓕 (∂_{e j} (∂_{e i} f)))
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h i j, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ h i j]
  simp_rw [integral_finsetSum _ (fun j _ ↦ h _ j), SchwartzMap.integral_norm_sq_fourier]
  exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ integral_mono
    (schwartz_sq (∂_{e j} (∂_{e i} f))) hf
    (fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (dir_dir_norm_le f i j x) 2)).trans_eq (by simp; ring)

end SobolevEmbedding

open SobolevEmbedding in
/-- The first and second derivative energies control the uniform norm of a compactly supported function. -/
theorem sup_le_energy : ∃ C : ℝ, ∀ {h : ℝ³ → ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → ∀ x,
    |h x| ≤ C * (√(∫ y, ‖fderiv ℝ h y‖ ^ 2) + √(∫ y, ‖iteratedFDeriv ℝ 2 h y‖ ^ 2)) := by
  let W := √(∫ ξ, radialWeight ξ ^ 2)
  refine ⟨6 * W, ?_⟩
  intro h hh hc x
  let f : 𝓢(ℝ³, ℂ) := (hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hh)
  have heq₁ (x : ℝ³) : ‖fderiv ℝ (f : ℝ³ → ℂ) x‖ = ‖fderiv ℝ h x‖ := by
    change ‖fderiv ℝ (Complex.ofRealLI ∘ h) x‖ = _
    simpa only [norm_iteratedFDeriv_one] using
      Complex.ofRealLI.norm_iteratedFDeriv_comp_left hh.contDiffAt (i := 1) (by simp) (x := x)
  have heq₂ (x : ℝ³) : ‖iteratedFDeriv ℝ 2 (f : ℝ³ → ℂ) x‖ = ‖iteratedFDeriv ℝ 2 h x‖ :=
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hh.contDiffAt (i := 2) (by simp)
  have h₁ : Integrable (fun y ↦ ‖fderiv ℝ h y‖ ^ 2) :=
    ((hh.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport (by
      have hs := (hc.fderiv (𝕜 := ℝ)).norm
      simpa only [pow_two] using (hs.mul_right (f' := fun y ↦ ‖fderiv ℝ h y‖)))
  have h₂ : Integrable (fun y ↦ ‖iteratedFDeriv ℝ 2 h y‖ ^ 2) :=
    ((hh.continuous_iteratedFDeriv (by simp)).norm.pow 2).integrable_of_hasCompactSupport
      (by
        have hs := (hc.iteratedFDeriv (𝕜 := ℝ) 2).norm
        simpa only [pow_two] using (hs.mul_right (f' := fun y ↦ ‖iteratedFDeriv ℝ 2 h y‖)))
  obtain ⟨ha, ha'⟩ := first_energy f (by simpa only [heq₁] using h₁)
  obtain ⟨hb, hb'⟩ := second_energy f (by simpa only [heq₂] using h₂)
  let a (ξ : ℝ³) := (2 * Real.pi) * ‖ξ‖ * ‖(𝓕 f) ξ‖
  let b (ξ : ℝ³) := (2 * Real.pi)^2 * ‖ξ‖^2 * ‖(𝓕 f) ξ‖
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hprod (g : ℝ³ → ℝ) (hg : Continuous g) (hi : Integrable (fun x ↦ g x ^ 2)) :
      Integrable (fun x ↦ radialWeight x * g x) ∧
        ∫ x, |radialWeight x * g x| ≤ W * √(∫ x, g x ^ 2) := by
    have hme : AEStronglyMeasurable radialWeight volume := by
      unfold radialWeight
      exact (by fun_prop : Measurable (fun x : ℝ³ ↦ (‖x‖ * (1+‖x‖))⁻¹)).aestronglyMeasurable
    exact ⟨integrable_mul_of_sq hme hg.aestronglyMeasurable radialWeight_sq hi,
      integral_mul_le_sqrt hme hg.aestronglyMeasurable radialWeight_sq hi⟩
  obtain ⟨hai,haB⟩ := hprod a (by unfold a; fun_prop) ha
  obtain ⟨hbi,hbB⟩ := hprod b (by unfold b; fun_prop) hb
  have hnorm : (∫ ξ, ‖(𝓕 f) ξ‖) ≤ W * (√(∫ ξ, a ξ ^ 2) + √(∫ ξ, b ξ ^ 2)) := by
    refine (integral_mono_ae (𝓕 f).integrable.norm (hai.norm.add hbi.norm) ?_).trans ?_
    · filter_upwards [volume.ae_ne (0 : ℝ³)] with ξ hξ
      have hr : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hs : 1 ≤ (2 * Real.pi)^2 := by nlinarith
      have hwa : (‖ξ‖ * (1+‖ξ‖)) * ‖(𝓕 f) ξ‖ ≤ a ξ + b ξ := by
        dsimp only [a,b]
        have h₁ := mul_le_mul_of_nonneg_right hπ (norm_nonneg ξ)
        have h₂ := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖ξ‖)
        nlinarith only [mul_le_mul_of_nonneg_right (add_le_add h₁ h₂) (norm_nonneg ((𝓕 f) ξ))]
      have hn : 0 ≤ radialWeight ξ := by unfold radialWeight; positivity
      have hi := mul_le_mul_of_nonneg_left hwa hn
      have he : radialWeight ξ * (‖ξ‖ * (1+‖ξ‖) * ‖(𝓕 f) ξ‖) = ‖(𝓕 f) ξ‖ := by
        unfold radialWeight
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      rw [he, mul_add] at hi
      change _ ≤ |radialWeight ξ * a ξ| + |radialWeight ξ * b ξ|
      exact hi.trans (add_le_add (le_abs_self _) (le_abs_self _))
    · change (∫ x, ‖radialWeight x * a x‖ + ‖radialWeight x * b x‖) ≤ _
      rw [integral_add hai.norm hbi.norm, mul_add]
      exact add_le_add haB hbB
  have hi : |h x| ≤ ∫ ξ, ‖(𝓕 f) ξ‖ := by
    have he := SchwartzMap.norm_fourierInv_apply_le_toLp_one (𝓕 f) x
    rw [FourierTransform.fourierInv_fourier_eq, SchwartzMap.norm_toLp_one] at he
    change ‖(h x : ℂ)‖ ≤ _ at he
    simpa only [Complex.norm_real, Real.norm_eq_abs] using he
  let E₁ := ∫ y, ‖fderiv ℝ h y‖ ^ 2
  let E₂ := ∫ y, ‖iteratedFDeriv ℝ 2 h y‖ ^ 2
  have hnine : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have hs₁ : √(∫ ξ, a ξ ^ 2) ≤ 3 * √E₁ := by
    have hh' : (∫ ξ, a ξ ^ 2) ≤ 9 * E₁ := by
      have hh₀ : (∫ ξ, a ξ^2) ≤ 3*E₁ := by simpa only [a,E₁,heq₁] using ha'
      exact hh₀.trans (mul_le_mul_of_nonneg_right (by norm_num) (integral_nonneg (fun _ ↦ sq_nonneg _)))
    exact (Real.sqrt_le_sqrt hh').trans_eq (by rw [Real.sqrt_mul (by norm_num : 0 ≤ (9 : ℝ)), hnine])
  have hs₂ : √(∫ ξ, b ξ ^ 2) ≤ 3 * √E₂ := by
    have hh' : (∫ ξ, b ξ ^ 2) ≤ 9 * E₂ := by simpa only [b,E₂,heq₂] using hb'
    exact (Real.sqrt_le_sqrt hh').trans_eq (by rw [Real.sqrt_mul (by norm_num : 0 ≤ (9 : ℝ)), hnine])
  calc
    _ ≤ W * (√(∫ ξ, a ξ ^ 2) + √(∫ ξ, b ξ ^ 2)) := hi.trans hnorm
    _ ≤ W * (3 * √E₁ + 3 * √E₂) := mul_le_mul_of_nonneg_left (add_le_add hs₁ hs₂) hW
    _ = (3 * W) * (√E₁ + √E₂) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end GPFilament

end
