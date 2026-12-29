/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormMaterial
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The real and imaginary residual identities differentiated along the motion -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace GPFilament.PhaseForm

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => Spacetime
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

abbrev wgt (v : P → ℂ) (p : P) := ‖v p‖^2
abbrev U (v : P → ℂ) (i : Fin 3) (p : P) := sp i v p / v p
abbrev A (v : P → ℂ) (i : Fin 3) (p : P) := (U v i p).re
abbrev B (v : P → ℂ) (i : Fin 3) (p : P) := (U v i p).im
abbrev D (c : ℝ) (v : P → ℂ) (y : P → ℝ³) (i : Fin 3) (p : P) := 2 * B v i p - c * yc y i p
abbrev logMat (v : P → ℂ) (y : P → ℝ³) (p : P) := mat y v p / v p
abbrev ell (v : P → ℂ) (y : P → ℝ³) (p : P) := (logMat v y p).re
abbrev q (v : P → ℂ) (y : P → ℝ³) (θ : P → ℝ) (p : P) := (logMat v y p).im - θ p
abbrev k (v : P → ℂ) (y : P → ℝ³) (p : P) := 2 * ell v y p + divY y p
abbrev rateF (c : ℝ) (v : P → ℂ) (y : P → ℝ³) (θ : P → ℝ) (i : Fin 3) (p : P) :=
  c * tm (yc y i) p - 2 * sp i θ p + 2 * ∑ j, (strain y i j p + strain y j i p) * B v j p
abbrev fluxC (v : P → ℂ) (y : P → ℝ³) (i : Fin 3) (p : P) :=
  sp i (ell v y) p - ∑ j, (strain y i j p + strain y j i p) * A v j p
abbrev rr (c : ℝ) (v : P → ℂ) (p : P) :=
  -c * (tm v p / v p).im + (∑ i, (sp i (A v i) p + A v i p^2 - B v i p^2)) + 1 - wgt v p
abbrev ri (c : ℝ) (v : P → ℂ) (p : P) :=
  c * (tm v p / v p).re + ∑ i, (sp i (B v i) p + 2 * A v i p * B v i p)

private theorem hA {v : P → ℂ} {p : P} (hv : ContDiffAt ℝ ∞ v p) (hn : v p ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (A v i) p :=
  Complex.reCLM.contDiff.contDiffAt.comp p (smooth_divAt (pd_smooth hv _) hv hn)

private theorem hB {v : P → ℂ} {p : P} (hv : ContDiffAt ℝ ∞ v p) (hn : v p ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (B v i) p :=
  Complex.imCLM.contDiff.contDiffAt.comp p (smooth_divAt (pd_smooth hv _) hv hn)

private theorem hD {c : ℝ} {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hn : v p ≠ 0) (i : Fin 3) :
    ContDiffAt ℝ ∞ (D c v y i) p :=
  (contDiffAt_const.mul (hB hv hn i)).sub (contDiffAt_const.mul (yc_smooth hy i))

private theorem hEll {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hn : v p ≠ 0) :
    ContDiffAt ℝ ∞ (ell v y) p := Complex.reCLM.contDiff.contDiffAt.comp p
      (smooth_divAt (mat_smooth hv hy) hv hn)

private theorem hq {v : P → ℂ} {y : P → ℝ³} {θ : P → ℝ} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hθ : ContDiffAt ℝ ∞ θ p) (hn : v p ≠ 0) :
    ContDiffAt ℝ ∞ (q v y θ) p := (Complex.imCLM.contDiff.contDiffAt.comp p
      (smooth_divAt (mat_smooth hv hy) hv hn)).sub hθ

private theorem hdiv {y : P → ℝ³} {p : P} (hy : ContDiffAt ℝ ∞ y p) : ContDiffAt ℝ ∞ (divY y) p :=
  ContDiffAt.sum fun i _ ↦ pd_smooth (yc_smooth hy i) _

private theorem hk {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hn : v p ≠ 0) : ContDiffAt ℝ ∞ (k v y) p :=
  (contDiffAt_const.mul (hEll hv hy hn)).add (hdiv hy)

private theorem hwgt {v : P → ℂ} {p : P} (hv : ContDiffAt ℝ ∞ v p) : ContDiffAt ℝ ∞ (wgt v) p := by
  change ContDiffAt ℝ ∞ (fun p ↦ ‖v p‖^2) p
  simp_rw [← real_inner_self_eq_norm_sq,Moving.real_inner_complex]
  have hr : ContDiffAt ℝ ∞ (fun x ↦ (v x).re) p := Complex.reCLM.contDiff.contDiffAt.comp p hv
  have hi : ContDiffAt ℝ ∞ (fun x ↦ (v x).im) p := Complex.imCLM.contDiff.contDiffAt.comp p hv
  exact (hr.mul hr).add (hi.mul hi)

private theorem hrr {c : ℝ} {v : P → ℂ} {p : P} (hv : ContDiffAt ℝ ∞ v p) (hn : v p ≠ 0) :
    ContDiffAt ℝ ∞ (rr c v) p := by
  refine (((contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp p
    (smooth_divAt (pd_smooth hv _) hv hn))).add (ContDiffAt.sum fun i (_ : i ∈ Finset.univ) ↦
    (((pd_smooth (hA hv hn i) _).add ((hA hv hn i).pow 2))).sub ((hB hv hn i).pow 2))).add
    contDiffAt_const).sub (hwgt hv)

private theorem hri {c : ℝ} {v : P → ℂ} {p : P} (hv : ContDiffAt ℝ ∞ v p) (hn : v p ≠ 0) :
    ContDiffAt ℝ ∞ (ri c v) p :=
  (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp p
    (smooth_divAt (pd_smooth hv _) hv hn))).add (ContDiffAt.sum fun i _ ↦
      (pd_smooth (hB hv hn i) _).add ((contDiffAt_const.mul (hA hv hn i)).mul (hB hv hn i)))

private theorem mat_U {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hn : v p ≠ 0) (i : Fin 3) :
    mat y (U v i) p = sp i (logMat v y) p - ∑ j, strain y i j p • U v j p := by
  have h₁ : mat y (U v i) p = mat y (sp i v) p / v p - U v i p * logMat v y p :=
    direction_div ((pd_smooth hv (e i,0)).differentiableAt (by simp)) (hv.differentiableAt (by simp)) hn (y p,1)
  have h₂ : sp i (logMat v y) p = sp i (mat y v) p / v p - logMat v y p * U v i p :=
    direction_div ((mat_smooth hv hy).differentiableAt (by simp)) (hv.differentiableAt (by simp)) hn (e i,0)
  rw [h₁,h₂]
  rw [sp_mat hv hy i]
  simp only [U,Fin.sum_univ_three,Complex.real_smul,add_div, mul_div_assoc]
  ring

private theorem mat_A {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hn : v p ≠ 0) (i : Fin 3) :
    mat y (A v i) p = sp i (ell v y) p - ∑ j, strain y i j p * A v j p := by
  have hU := smooth_divAt (pd_smooth hv (e i,0)) hv hn
  have hL := smooth_divAt (mat_smooth hv hy) hv hn
  change pd (y p,1) (fun p ↦ Complex.reCLM (U v i p)) p =
    pd (e i,0) (fun p ↦ Complex.reCLM (logMat v y p)) p - _
  rw [pd_map _ (hU.differentiableAt (by simp)),pd_map _ (hL.differentiableAt (by simp))]
  change (mat y (U v i) p).re = (sp i (logMat v y) p).re - _
  rw [mat_U hv hy hn]
  simp [Complex.sub_re,Complex.re_sum]

private theorem mat_B {v : P → ℂ} {y : P → ℝ³} {θ : P → ℝ} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hθ : ContDiffAt ℝ ∞ θ p) (hn : v p ≠ 0)
    (i : Fin 3) : mat y (B v i) p = sp i (q v y θ) p + sp i θ p - ∑ j, strain y i j p * B v j p := by
  have hU := smooth_divAt (pd_smooth hv (e i,0)) hv hn
  have hL := smooth_divAt (mat_smooth hv hy) hv hn
  have hl : DifferentiableAt ℝ (fun p ↦ (logMat v y p).im) p :=
    Complex.imCLM.differentiableAt.comp p (hL.differentiableAt (by simp))
  change pd (y p,1) (fun p ↦ Complex.imCLM (U v i p)) p =
    pd (e i,0) (fun p ↦ (logMat v y p).im - θ p) p + _ - _
  rw [pd_sub hl (hθ.differentiableAt (by simp)),sub_add_cancel,pd_map _ (hU.differentiableAt (by simp))]
  change (mat y (U v i) p).im = pd (e i,0) (fun x ↦ Complex.imCLM (logMat v y x)) p - _
  rw [pd_map _ (hL.differentiableAt (by simp))]
  change (mat y (U v i) p).im = (sp i (logMat v y) p).im - _
  rw [mat_U hv hy hn]
  simp [Complex.sub_im,Complex.im_sum]

private theorem mat_wgt {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hn : v p ≠ 0) : mat y (wgt v) p = 2 * wgt v p * ell v y p := by
  change pd (y p,1) (fun p ↦ ‖v p‖^2) p = _
  simp_rw [← real_inner_self_eq_norm_sq]
  unfold pd
  rw [fderiv_inner_apply ℝ (hv.differentiableAt (by simp)) (hv.differentiableAt (by simp)),
    real_inner_comm (fderiv ℝ v p (y p,1))]
  change _ = 2 * ⟪v p,v p⟫_ℝ * (fderiv ℝ v p (y p,1) / v p).re
  rw [real_div,real_inner_self_eq_norm_sq]
  field_simp [norm_ne_zero_iff.mpr hn]
  rw [real_inner_comm]
  ring

/-- The material derivative of a divergence, with the strain part written as a flux. -/
private theorem mat_div {y : P → ℝ³} {p : P} (hy : ContDiffAt ℝ ∞ y p)
    {f : Fin 3 → P → ℝ} (hf : ∀ i, ContDiffAt ℝ ∞ (f i) p) :
    mat y (fun p ↦ ∑ i, sp i (f i) p) p =
      (∑ i, sp i (fun p ↦ mat y (f i) p - ∑ j, strain y j i p * f j p) p) + ∑ i, sp i (divY y) p * f i p := by
  have hM (i : Fin 3) := (mat_smooth (hf i) hy).differentiableAt (by simp)
  have hZ (i j : Fin 3) := (pd_smooth (yc_smooth hy i) (e j,0)).differentiableAt (by simp)
  have hF (i : Fin 3) := (hf i).differentiableAt (by simp)
  have hprod (i j : Fin 3) : DifferentiableAt ℝ (fun p ↦ strain y j i p * f j p) p := (hZ i j).mul (hF j)
  have hd (i : Fin 3) : sp i (fun p ↦ mat y (f i) p - ∑ j, strain y j i p * f j p) p =
      sp i (mat y (f i)) p - sp i (fun p ↦ ∑ j, strain y j i p * f j p) p :=
    pd_sub (hM i) (DifferentiableAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hprod i j)
  have hsum (i : Fin 3) : sp i (fun p ↦ ∑ j, strain y j i p * f j p) p =
      ∑ j, sp i (fun p ↦ strain y j i p * f j p) p :=
    pd_sum Finset.univ (fun j _ ↦ hprod i j)
  have hm (i j : Fin 3) : sp i (fun p ↦ strain y j i p * f j p) p =
      strain y j i p * sp i (f j) p + sp i (strain y j i) p * f j p := pd_mul (hZ i j) (hF j)
  have hdiv' (i : Fin 3) : sp i (divY y) p = ∑ j, sp i (strain y j j) p :=
    pd_sum Finset.univ (fun j _ ↦ hZ j j)
  have hsum₀ : mat y (fun p ↦ ∑ i, sp i (f i) p) p = ∑ i, mat y (sp i (f i)) p :=
    pd_sum Finset.univ (fun i _ ↦ (pd_smooth (hf i) (e i,0)).differentiableAt (by simp))
  have hmat (i : Fin 3) := sp_mat (hf i) hy i
  rw [hsum₀]
  simp only [hd]
  simp only [hsum,hm,hdiv',hmat]
  simp only [Fin.sum_univ_three,smul_eq_mul]
  have hc (i j : Fin 3) : sp i (strain y j i) p = sp j (strain y i i) p := pd_comm (yc_smooth hy i)
  rw [hc 0 1, hc 0 2, hc 1 0, hc 1 2, hc 2 0, hc 2 1]
  ring

private theorem fluxC_eq {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiff ℝ ∞ v) (hy : ContDiff ℝ ∞ y) (hn : v p ≠ 0) :
    ∀ᶠ z in 𝓝 p, ∀ i, mat y (A v i) z - (∑ j, strain y j i z * A v j z) = fluxC v y i z := by
  have hnv := hv.continuous.continuousAt.eventually_ne hn
  filter_upwards [hnv] with z hz i
  simp only [mat_A hv.contDiffAt hy.contDiffAt hz,fluxC,Fin.sum_univ_three]
  ring

private theorem shift_fluxD_eq {c : ℝ} {v : P → ℂ} {y : P → ℝ³} {θ : P → ℝ} {p : P}
    (hv : ContDiff ℝ ∞ v) (hy : ContDiff ℝ ∞ y) (hθ : ContDiff ℝ ∞ θ) (hn : v p ≠ 0) :
    ∀ᶠ z in 𝓝 p, ∀ i, mat y (D c v y i) z - (∑ j, strain y j i z * D c v y j z) =
      2 * sp i (q v y θ) z - rateF c v y θ i z := by
  have hnv := hv.continuous.continuousAt.eventually_ne hn
  filter_upwards [hnv] with z hz i
  have hb := (hB hv.contDiffAt hz i).differentiableAt (by simp)
  have hcy := (yc_smooth (hy.contDiffAt (x := z)) i).differentiableAt (by simp)
  have h₁ : DifferentiableAt ℝ (fun z ↦ 2 * B v i z) z := (differentiableAt_const _).mul hb
  have h₂ : DifferentiableAt ℝ (fun z ↦ c * yc y i z) z := (differentiableAt_const _).mul hcy
  have he : mat y (D c v y i) z = 2 * mat y (B v i) z - c * mat y (yc y i) z :=
    (pd_sub h₁ h₂).trans (congrArg₂ (· - ·) (pd_const_mul hb 2) (pd_const_mul hcy c))
  rw [he,mat_B hv.contDiffAt hy.contDiffAt hθ.contDiffAt hz,mat_expand y (yc y i)]
  simp only [rateF,Fin.sum_univ_three,smul_eq_mul]
  ring

theorem ell_expand {v : P → ℂ} {y : P → ℝ³} {p : P} :
    ell v y p = (tm v p / v p).re + ∑ i, yc y i p * A v i p := by
  change (mat y v p / v p).re = _
  rw [mat_expand,add_div,Finset.sum_div]
  simp only [Complex.add_re,Complex.re_sum,Complex.real_smul,mul_div_assoc,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem q_expand {v : P → ℂ} {y : P → ℝ³} {θ : P → ℝ} {p : P} :
    q v y θ p = (tm v p / v p).im + (∑ i, yc y i p * B v i p) - θ p := by
  change (mat y v p / v p).im - θ p = _
  rw [mat_expand,add_div,Finset.sum_div]
  simp only [Complex.add_im,Complex.im_sum,Complex.real_smul,mul_div_assoc,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero]

private theorem hRateF {c : ℝ} {v : P → ℂ} {y : P → ℝ³} {θ : P → ℝ} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hθ : ContDiffAt ℝ ∞ θ p) (hn : v p ≠ 0)
    (i : Fin 3) : ContDiffAt ℝ ∞ (rateF c v y θ i) p :=
  ((contDiffAt_const.mul (pd_smooth (yc_smooth hy i) _)).sub
    (contDiffAt_const.mul (pd_smooth hθ _))).add (contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦
      ((pd_smooth (yc_smooth hy j) _).add (pd_smooth (yc_smooth hy i) _)).mul (hB hv hn j)))

private theorem mat_div_A {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiff ℝ ∞ v) (hy : ContDiff ℝ ∞ y) (hn : v p ≠ 0) :
    mat y (fun p ↦ ∑ i, sp i (A v i) p) p = (∑ i, sp i (fluxC v y i) p) + ∑ i, sp i (divY y) p * A v i p := by
  have h (i : Fin 3) : (fun p ↦ mat y (A v i) p - ∑ j, strain y j i p * A v j p) =ᶠ[𝓝 p] fluxC v y i :=
    (fluxC_eq hv hy hn).mono (fun x hx ↦ hx i)
  have he (i : Fin 3) := congrArg (fun A : P →L[ℝ] ℝ ↦ A (e i,0)) (h i).fderiv_eq
  rw [mat_div hy.contDiffAt (fun i ↦ hA hv.contDiffAt hn i)]
  simp only [he]

private theorem mat_div_D {c : ℝ} {v : P → ℂ} {y : P → ℝ³} {θ : P → ℝ} {p : P}
    (hv : ContDiff ℝ ∞ v) (hy : ContDiff ℝ ∞ y) (hθ : ContDiff ℝ ∞ θ) (hn : v p ≠ 0) :
    mat y (fun p ↦ ∑ i, sp i (D c v y i) p) p =
      (∑ i, (2 * sp i (sp i (q v y θ)) p - sp i (rateF c v y θ i) p)) + ∑ i, sp i (divY y) p * D c v y i p := by
  have h (i : Fin 3) : (fun p ↦ mat y (D c v y i) p - ∑ j, strain y j i p * D c v y j p) =ᶠ[𝓝 p]
      fun p ↦ 2 * sp i (q v y θ) p - rateF c v y θ i p :=
    (shift_fluxD_eq (c := c) hv hy hθ hn).mono (fun x hx ↦ hx i)
  have hd (i : Fin 3) := (pd_smooth (hq hv.contDiffAt hy.contDiffAt hθ.contDiffAt hn) (e i,0)).differentiableAt
    (by simp)
  have hF (i : Fin 3) := (hRateF (c := c) hv.contDiffAt hy.contDiffAt hθ.contDiffAt hn i).differentiableAt (by simp)
  have he (i : Fin 3) : sp i (fun p ↦ mat y (D c v y i) p - ∑ j, strain y j i p * D c v y j p) p =
      2 * sp i (sp i (q v y θ)) p - sp i (rateF c v y θ i) p := by
    have H := congrArg (fun A : P →L[ℝ] ℝ ↦ A (e i,0)) (h i).fderiv_eq
    exact H.trans ((pd_sub ((differentiableAt_const (2 : ℝ)).mul (hd i)) (hF i)).trans
      (by erw [pd_const_mul (hd i) 2]))
  rw [mat_div hy.contDiffAt (fun i ↦ hD hv.contDiffAt hy.contDiffAt hn i)]
  simp only [he]

private theorem sp_D {c : ℝ} {v : P → ℂ} {y : P → ℝ³} {p : P}
    (hv : ContDiffAt ℝ ∞ v p) (hy : ContDiffAt ℝ ∞ y p) (hn : v p ≠ 0) (i j : Fin 3) :
    sp i (D c v y j) p = 2 * sp i (B v j) p - c * strain y i j p := by
  have hb := (hB hv hn j).differentiableAt (by simp)
  have hyj := (yc_smooth hy j).differentiableAt (by simp)
  exact (pd_sub ((differentiableAt_const (2 : ℝ)).mul hb) ((differentiableAt_const c).mul hyj)).trans
    (by erw [pd_const_mul hb 2,pd_const_mul hyj c])

/-- The derivative of the continuity equation gives the weighted divergence of the current coefficient. -/
theorem mixed_coefficient {c : ℝ} {v : P → ℂ} {y : P → ℝ³} {θ : P → ℝ} {p : P}
    (hv : ContDiff ℝ ∞ v) (hy : ContDiff ℝ ∞ y) (hθ : ContDiff ℝ ∞ θ) (hn : v p ≠ 0) :
    (∑ i, (sp i (rateF c v y θ i) p + 2 * A v i p * rateF c v y θ i p)) =
      c * mat y (k v y) p - 2 * mat y (ri c v) p + (∑ i, D c v y i p * sp i (k v y) p) +
        2 * ∑ i, (sp i (sp i (q v y θ)) p + 2 * A v i p * sp i (q v y θ) p) := by
  let s (p : P) := 2 * ri c v p - c * k v y p
  have hs : s =ᶠ[𝓝 p] fun p ↦ (∑ i, sp i (D c v y i) p) + 2 * ∑ i, A v i p * D c v y i p := by
    filter_upwards [hv.continuous.continuousAt.eventually_ne hn] with x hx
    simp only [s,ri,k,ell_expand,divY,sp_D hv.contDiffAt hy.contDiffAt hx,Fin.sum_univ_three]
    ring
  have hdS (i : Fin 3) := (pd_smooth (hD (c := c) hv.contDiffAt hy.contDiffAt hn i) (e i,0)).differentiableAt
    (by simp)
  have hAD (i : Fin 3) : DifferentiableAt ℝ (fun p ↦ A v i p * D c v y i p) p :=
    ((hA hv.contDiffAt hn i).mul (hD hv.contDiffAt hy.contDiffAt hn i)).differentiableAt (by simp)
  have hd₁ : DifferentiableAt ℝ (fun p ↦ ∑ i, sp i (D c v y i) p) p :=
    DifferentiableAt.fun_sum fun i _ ↦ hdS i
  have hd₂ : DifferentiableAt ℝ (fun p ↦ ∑ i, A v i p * D c v y i p) p :=
    DifferentiableAt.fun_sum fun i _ ↦ hAD i
  have hr := (hri (c := c) hv.contDiffAt hn).differentiableAt (by simp)
  have hd := (hk hv.contDiffAt hy.contDiffAt hn).differentiableAt (by simp)
  have hleft : mat y s p = 2 * mat y (ri c v) p - c * mat y (k v y) p := by
    change pd (y p,1) (fun p ↦ 2 * ri c v p - c * k v y p) p = _
    erw [pd_sub ((differentiableAt_const (2 : ℝ)).mul hr) ((differentiableAt_const c).mul hd),
      pd_const_mul hr 2,pd_const_mul hd c]
  have hright := congrArg (fun A : P →L[ℝ] ℝ ↦ A (y p,1)) hs.fderiv_eq
  change mat y s p = pd (y p,1) (fun p ↦ (∑ i, sp i (D c v y i) p) + 2 * ∑ i, A v i p * D c v y i p) p
    at hright
  erw [hleft,pd_add hd₁ ((differentiableAt_const (2 : ℝ)).mul hd₂),pd_const_mul hd₂ 2,
    pd_sum Finset.univ (fun i _ ↦ hAD i)] at hright
  have hmd := mat_div_D (c := c) hv hy hθ hn
  change pd (y p,1) _ p = _ at hmd
  rw [hmd] at hright
  have hprod (i : Fin 3) := pd_mul (v := (y p,1)) ((hA hv.contDiffAt hn i).differentiableAt (by simp))
    ((hD (c := c) hv.contDiffAt hy.contDiffAt hn i).differentiableAt (by simp))
  have hmatD (i : Fin 3) : mat y (D c v y i) p = 2 * sp i (q v y θ) p - rateF c v y θ i p +
      ∑ j, strain y j i p * D c v y j p := by
    have h := (shift_fluxD_eq (c := c) hv hy hθ hn).self_of_nhds i
    linarith
  have hdk (i : Fin 3) : sp i (k v y) p = 2 * sp i (ell v y) p + sp i (divY y) p := by
    have hℓ := (hEll hv.contDiffAt hy.contDiffAt hn).differentiableAt (by simp)
    change pd (e i,0) (fun p ↦ 2 * ell v y p + divY y p) p = _
    erw [pd_add ((differentiableAt_const (2 : ℝ)).mul hℓ) ((hdiv hy.contDiffAt).differentiableAt (by simp)),
      pd_const_mul hℓ 2]
  simp only [hprod,hmatD,mat_A hv.contDiffAt hy.contDiffAt hn,Fin.sum_univ_three] at hright
  simp only [hdk,Fin.sum_univ_three]
  linear_combination hright

/-- The real residual identity gives the potential coefficient after differentiating the modulus flux. -/
theorem potential_coefficient {c : ℝ} {v : P → ℂ} {y : P → ℝ³} {θ : P → ℝ} {p : P}
    (hv : ContDiff ℝ ∞ v) (hy : ContDiff ℝ ∞ y) (hθ : ContDiff ℝ ∞ θ) (hn : v p ≠ 0) :
    -mat y (rr c v) p - c * mat y (q v y θ) p - (∑ i, D c v y i p * sp i (q v y θ) p) =
      c * tm θ p + 2 * wgt v p * ell v y p +
        (∑ i, ((2 * sp i θ p - c * tm (yc y i) p) * B v i p - sp i (divY y) p * A v i p)) -
        2 * (∑ i, ∑ j, strain y i j p * (A v i p * A v j p + B v i p * B v j p)) -
        (∑ i, (sp i (fluxC v y i) p + 2 * A v i p * fluxC v y i p)) := by
  let s (p : P) := -rr c v p - c * q v y θ p
  let g (i : Fin 3) (p : P) := B v i p * B v i p - c * yc y i p * B v i p - A v i p * A v i p
  have hs : s =ᶠ[𝓝 p] fun p ↦ c * θ p + wgt v p - 1 - (∑ i, sp i (A v i) p) + ∑ i, g i p := by
    filter_upwards [hv.continuous.continuousAt.eventually_ne hn] with x hx
    simp only [s,g,q_expand,rr,Fin.sum_univ_three]
    ring
  have hc := (hθ.contDiffAt (x := p)).differentiableAt (by simp)
  have hW := (hwgt (hv.contDiffAt (x := p))).differentiableAt (by simp)
  have hA₁ (i : Fin 3) := (hA hv.contDiffAt hn i).differentiableAt (by simp)
  have hB₁ (i : Fin 3) := (hB hv.contDiffAt hn i).differentiableAt (by simp)
  have hY₁ (i : Fin 3) := (yc_smooth (hy.contDiffAt (x := p)) i).differentiableAt (by simp)
  have hG (i : Fin 3) : DifferentiableAt ℝ (g i) p :=
    (((hB₁ i).mul (hB₁ i)).sub (((differentiableAt_const c).mul (hY₁ i)).mul (hB₁ i))).sub
      ((hA₁ i).mul (hA₁ i))
  have hdivA : DifferentiableAt ℝ (fun p ↦ ∑ i, sp i (A v i) p) p :=
    DifferentiableAt.fun_sum fun i _ ↦ (pd_smooth (hA hv.contDiffAt hn i) _).differentiableAt (by simp)
  have hsumG : DifferentiableAt ℝ (fun p ↦ ∑ i, g i p) p :=
    DifferentiableAt.fun_sum fun i _ ↦ hG i
  have hd₁ : DifferentiableAt ℝ (fun p ↦ c * θ p + wgt v p - 1) p :=
    (((differentiableAt_const c).mul hc).add hW).sub (differentiableAt_const 1)
  have hr := (hrr (c := c) hv.contDiffAt hn).differentiableAt (by simp)
  have hq₁ := (hq hv.contDiffAt hy.contDiffAt hθ.contDiffAt hn).differentiableAt (by simp)
  have hleft : mat y s p = -mat y (rr c v) p - c * mat y (q v y θ) p := by
    change pd (y p,1) (fun p ↦ -rr c v p - c * q v y θ p) p = _
    erw [pd_sub hr.neg ((differentiableAt_const c).mul hq₁),pd_const_mul hq₁ c]
    simp [pd]
  have hright := congrArg (fun A : P →L[ℝ] ℝ ↦ A (y p,1)) hs.fderiv_eq
  change mat y s p = pd (y p,1)
    (fun p ↦ c * θ p + wgt v p - 1 - (∑ i, sp i (A v i) p) + ∑ i, g i p) p at hright
  erw [hleft,pd_add (hd₁.sub hdivA) hsumG,pd_sub hd₁ hdivA,
    pd_sub (((differentiableAt_const c).mul hc).add hW) (differentiableAt_const (1 : ℝ)),
    pd_add ((differentiableAt_const c).mul hc) hW,pd_const_mul hc c,
    pd_sum Finset.univ (fun i _ ↦ hG i)] at hright
  have hmw : pd (y p,1) (wgt v) p = 2 * wgt v p * ell v y p := mat_wgt hv.contDiffAt hn
  have hma₀ := mat_div_A hv hy hn
  change pd (y p,1) _ p = _ at hma₀
  rw [hmw,hma₀] at hright
  have hg (i : Fin 3) : mat y (g i) p = D c v y i p * mat y (B v i) p -
      c * mat y (yc y i) p * B v i p - 2 * A v i p * mat y (A v i) p := by
    change pd (y p,1) (fun p ↦ B v i p * B v i p - c * yc y i p * B v i p - A v i p * A v i p) p = _
    erw [pd_sub (((hB₁ i).mul (hB₁ i)).sub (((differentiableAt_const c).mul (hY₁ i)).mul (hB₁ i)))
      ((hA₁ i).mul (hA₁ i)),
      pd_sub ((hB₁ i).mul (hB₁ i)) (((differentiableAt_const c).mul (hY₁ i)).mul (hB₁ i)),
      pd_mul (hB₁ i) (hB₁ i),pd_mul ((differentiableAt_const c).mul (hY₁ i)) (hB₁ i),
      pd_mul (hA₁ i) (hA₁ i),pd_const_mul (hY₁ i) c]
    simp only [Pi.mul_apply]
    ring
  have hma (i : Fin 3) : mat y (A v i) p = fluxC v y i p + ∑ j, strain y j i p * A v j p := by
    have h := (fluxC_eq hv hy hn).self_of_nhds i
    linarith
  have hg' (i : Fin 3) : pd (y p,1) (g i) p = _ := hg i
  have hy' (i : Fin 3) := mat_expand y (yc y i) p
  have ht' : pd (y p,1) θ p = tm θ p + ∑ i, y p i • sp i θ p := mat_expand y θ p
  simp only [hg',hma,mat_B hv.contDiffAt hy.contDiffAt hθ.contDiffAt hn,hy',ht',
    Fin.sum_univ_three,smul_eq_mul] at hright
  have h0 : pd (y p,1) (fun _ ↦ (1 : ℝ)) p = 0 := by simp [pd]
  rw [h0,sub_zero] at hright
  simp only [Fin.sum_univ_three]
  linear_combination hright

end GPFilament.PhaseForm
