/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocal

/-! # The Fourier multiplier of the local binormal term -/

@[expose] public noncomputable section

open Function
open scoped ContDiff

namespace GPFilament.NormalKernel

open KernelFourier

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

variable {L : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
theorem covariantDeriv_smooth_periodic {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (a : ℝ) :
    IsSmoothPeriodic L (covariantDeriv a y) := by
  refine ⟨covariantDeriv_smooth a hy.smooth,fun x ↦ ?_⟩
  unfold covariantDeriv
  rw [hy.deriv.periodic x,hy.periodic x]

omit [Fact (0 < L)] in
private theorem covDeriv_smooth_periodic_local {z : ℝ → ℂ} (hz : IsSmoothPeriodic L z) (a : ℝ) :
    IsSmoothPeriodic L (covDeriv a z) := by
  refine ⟨?_,fun x ↦ ?_⟩
  · exact hz.deriv.smooth.add (contDiff_const.mul hz.smooth)
  · unfold covDeriv
    rw [hz.deriv.periodic x,hz.periodic x]

private theorem localBinormal_circular_fourier (a : ℝ) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y)
    {lam : ℝ} (hlam : 0 < lam) (c ε : ℝ) (hε : ε ^ 2 = 1) (n : ℤ) :
    circularC ε (AddCircle.fourierCoeff (toCircle L fun s ↦
      (c / lam^2 : ℝ) • rotC (complexComponents (covariantDeriv a (covariantDeriv a y) s))) n) =
      ((ε : ℂ) * Complex.I * ((-(c * ((2 * Real.pi * n + L * (ε * a)) / (L * lam)) ^ 2) : ℝ) : ℂ)) *
        circularC ε (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n) := by
  let w := covariantDeriv a (covariantDeriv a y)
  let z := circularComponent ε ∘ y
  let ξ := 2 * Real.pi * n / L + ε * a
  have hz : IsSmoothPeriodic L z := ⟨(circularComponent ε).contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hy' : IsSmoothPeriodic L (complexComponents ∘ y) :=
    ⟨complexComponents.contDiff.comp hy.smooth,hy.periodic.comp _⟩
  have hw := covariantDeriv_smooth_periodic (covariantDeriv_smooth_periodic hy a) a
  have hε' : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hD (s : ℝ) : circularComponent ε (covariantDeriv a y s) = covDeriv (ε * a) z s :=
    circularComponent_covariantDeriv ε hε a (hy.smooth.differentiable (by simp)) s
  have hDD (s : ℝ) : circularComponent ε (w s) = covDeriv (ε * a) (covDeriv (ε * a) z) s := by
    dsimp only [w]
    rw [circularComponent_covariantDeriv ε hε a ((covariantDeriv_smooth a hy.smooth).differentiable (by simp)),
      funext hD]
  have hleft (s : ℝ) : circularC ε ((c / lam^2 : ℝ) • rotC (complexComponents (w s))) =
      ((c / lam^2 : ℝ) : ℂ) * ((ε : ℂ) * Complex.I * covDeriv (ε * a) (covDeriv (ε * a) z) s) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),map_smul,smul_eq_mul,circularC_rotC ε hε',
      circularC_complexComponents,hDD]
    rfl
  have hf : Continuous (fun s ↦ (c / lam^2 : ℝ) • rotC (complexComponents (w s))) :=
    (rotC.continuous.comp (complexComponents.continuous.comp hw.smooth.continuous)).const_smul (c / lam^2)
  have hp : Periodic (fun s ↦ (c / lam^2 : ℝ) • rotC (complexComponents (w s))) L := by
    intro s
    change (c / lam^2 : ℝ) • rotC (complexComponents (w (s+L))) =
      (c / lam^2 : ℝ) • rotC (complexComponents (w s))
    rw [show w (s+L) = w s from hw.periodic s]
  rw [circularC_fourierCoeff ε hf hp,circularC_fourierCoeff ε hy'.smooth.continuous hy'.periodic]
  simp_rw [hleft,show (fun t ↦ circularC ε ((complexComponents ∘ y) t)) = z from
    funext fun s ↦ circularC_complexComponents ε (y s)]
  have hcv := covDeriv_smooth_periodic_local hz (ε * a)
  have hcc := covDeriv_smooth_periodic_local hcv (ε * a)
  have hmul : toCircle L (fun s ↦ ((c / lam^2 : ℝ) : ℂ) *
      ((ε : ℂ) * Complex.I * covDeriv (ε * a) (covDeriv (ε * a) z) s)) =
      (((c / lam^2 : ℝ) : ℂ) * ((ε : ℂ) * Complex.I)) • toCircle L (covDeriv (ε * a) (covDeriv (ε * a) z)) := by
    apply toCircle_of_pointwise
    intro s
    rw [smul_apply,toCircle_apply hcc.smooth.continuous hcc.periodic,smul_eq_mul,mul_assoc]
  rw [hmul,← coefficient_apply,map_smul,covDeriv_fourierCoeff (ε*a) hcv,covDeriv_fourierCoeff (ε*a) hz]
  have hL : 0 < L := Fact.out
  have hfreq : (2 * Real.pi * n + L * (ε * a)) / (L * lam) = ξ / lam := by
    dsimp [ξ]
    field_simp [hL.ne',hlam.ne']
  rw [hfreq,← coefficient_apply]
  simp only [smul_eq_mul,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  change (((c : ℂ) / (lam : ℂ)^2) * ((ε : ℂ) * Complex.I)) *
      ((Complex.I * (ξ : ℂ)) * ((Complex.I * (ξ : ℂ)) * _)) =
    ((ε : ℂ) * Complex.I * -((c : ℂ) * ((ξ : ℂ) / lam)^2)) * _
  linear_combination ((c : ℂ) / (lam : ℂ)^2 * (ε : ℂ) * Complex.I * (ξ : ℂ)^2 *
    coefficient n (toCircle L z)) * Complex.I_sq

/-- The local second derivative has the two Fourier shifts of the constant-connection frame. -/
theorem localBinormal_fourier (a : ℝ) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y)
    {lam : ℝ} (hlam : 0 < lam) (c : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s ↦
      (c / lam^2 : ℝ) • rotC (complexComponents (covariantDeriv a (covariantDeriv a y) s))) n =
      rotSymbol (-(c * ((2 * Real.pi * n + L * a) / (L * lam))^2))
        (-(c * ((2 * Real.pi * n - L * a) / (L * lam))^2))
        (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n) := by
  refine circularC_ext ?_ ?_
  · have h := localBinormal_circular_fourier a hy hlam c 1 (by norm_num) n
    have hp := (rotSymbol_circularComponents (-(c * ((2 * Real.pi * n + L * a) / (L * lam))^2))
      (-(c * ((2 * Real.pi * n - L * a) / (L * lam))^2))
      (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n)).1
    simp only [Complex.ofReal_one,one_mul,circularC_apply] at h ⊢
    exact h.trans hp.symm
  · have h := localBinormal_circular_fourier a hy hlam c (-1) (by norm_num) n
    have hm := (rotSymbol_circularComponents (-(c * ((2 * Real.pi * n + L * a) / (L * lam))^2))
      (-(c * ((2 * Real.pi * n - L * a) / (L * lam))^2))
      (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n)).2
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, mul_neg,
      circularC_apply, ← sub_eq_add_neg] at h ⊢
    exact h.trans (by simpa only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using hm.symm)

end GPFilament.NormalKernel
