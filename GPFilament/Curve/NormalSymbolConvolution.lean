/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalDecomposition

/-! # The unbounded transport and logarithmic terms on Fourier coefficients -/

@[expose] public section

open Set Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

local instance : CompleteSpace EndC := FiniteDimensional.completeSpace ℂ EndC

variable {L : ℝ} [Fact (0 < L)]
variable {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

open KernelFamily

theorem tangentialField_continuous_periodic (T : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) :
    Continuous (tangentialField L lam Γ) ∧ Periodic (tangentialField L lam Γ) L := by
  let p := tangentPart.val (toCircle L (symbolJet a Γ e₁))
  have he (s : ℝ) : tangentialField L lam Γ s = (p ((s : AddCircle L),offsetZero)).1 :=
    (tangentPart_actual T hne s offsetZero).symm
  rw [funext he]
  exact ⟨(p.continuous.comp ((AddCircle.continuous_mk' L).prodMk continuous_const)).fst,
    fun s => by
      change (p (((s + L : ℝ) : AddCircle L), offsetZero)).1 = _
      rw [AddCircle.coe_add_period]⟩

private theorem summable_logCorrection {w : ℤ → ℂ²} (hw : Summable fun n => ‖w n‖) (θ : ℝ) :
    Summable fun n => ‖(logCorrection θ).apply w n‖ := by
  obtain ⟨m, _, hm⟩ := cosIntegral_log_smooth
  let C := ‖m θ‖ * ‖circularProj 1‖ + ‖m (-θ)‖ * ‖circularProj (-1)‖
  refine (hw.mul_left C).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [logCorrection_apply]
  have he : cosIntegral (|2 * Real.pi * n - θ| / 2) - Real.log (freqWeight n) = m (-θ) n :=
    (hm (-θ) n).symm
  rw [← hm θ n, he]
  have hb (t : ℝ) (P : EndC) : ‖(m t n : ℂ) • P (w n)‖ ≤ (‖m t‖ * ‖P‖) * ‖w n‖ := by
    rw [norm_smul, Complex.norm_real, mul_assoc]
    exact mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero (m t) n) (P.le_opNorm _) (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hb θ _) (hb (-θ) _))

theorem logHalf_fourier_summable {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) :
    Summable fun n => ‖AddCircle.fourierCoeff (toCircle L fun s =>
      (1/2 : ℂ) • complexComponents (logNormalOperator L a y s)) n‖ := by
  let w := complexComponents ∘ y
  have hw : IsSmoothPeriodic L w := ⟨complexComponents.contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have h₀ := KernelFourier.summable_smooth_coeff (hw.smooth.of_le (by simp)) hw.periodic
  exact ((summable_log_smul_fourierCoeff hw).add (summable_logCorrection h₀ (L*a))).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => by rw [logHalf_fourier (a := a) hy]; exact norm_add_le _ _

theorem logTerm_fourier (T : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y)
    (n : ℤ) :
    let u := toCircle L (symbolJet a Γ e₁)
    let w := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y))
    AddCircle.fourierCoeff (toCircle L fun s =>
      curvatureLog (normalCurvature lam Γ e₁ e₂ s) ((1/2 : ℂ) • complexComponents (logNormalOperator L a y s))) n =
      (∑' k : ℤ, (Real.log (freqWeight k) : ℂ) •
        AddCircle.fourierCoeff (toCircle L fun s => curvatureLog (normalCurvature lam Γ e₁ e₂ s)) (n-k) (w k)) +
      (matrixProduct (logMatrix.localMatrix offsetZero u) (logCorrection (L * symbolConnection u))).apply w n := by
  dsimp only
  let u := toCircle L (symbolJet a Γ e₁)
  let w := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y))
  let z (s : ℝ) := (1/2 : ℂ) • complexComponents (logNormalOperator L a y s)
  let M := logMatrix.localMatrix offsetZero u
  let c (s : ℝ) := curvatureLog (normalCurvature lam Γ e₁ e₂ s)
  let d (n : ℤ) := (Real.log (freqWeight n) : ℂ) • w n
  let v := (logCorrection (L*a)).apply w
  have hw : IsSmoothPeriodic L (complexComponents ∘ y) :=
    ⟨complexComponents.contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hZ := logNormal_complex_continuous_periodic a hy
  have hz : Continuous z := hZ.1.const_smul (1/2 : ℂ)
  have hp : Periodic z L := hZ.2.comp (fun z : ℂ² => (1/2 : ℂ) • z)
  have he (s : ℝ) : c s (z s) = logMatrix.value u ((s : AddCircle L),offsetZero) (z s) := by
    rw [logMatrix_actual T hne]
  change AddCircle.fourierCoeff (toCircle L fun s => c s (z s)) n = _
  simp_rw [he]
  rw [localMatrix_fourier T hne logMatrix offsetZero hz hp (logHalf_fourier_summable (a := a) hy)]
  have hfv : AddCircle.fourierCoeff (toCircle L z) = fun k => d k + v k :=
    funext fun k => logHalf_fourier (a := a) hy k
  rw [hfv]
  have hd := summable_log_smul_fourierCoeff hw
  have hd' (k : ℤ) : ‖d k‖ ≤ ∑' j, ‖d j‖ := by
    simpa only [Finset.sum_singleton] using hd.sum_le_tsum ({k} : Finset ℤ) (fun _ _ => norm_nonneg _)
  have hv (k : ℤ) : ‖v k‖ ≤ ‖logCorrection (L*a)‖ * ‖toCircle L (complexComponents ∘ y)‖ :=
    OpMatrix.norm_apply_of_bound _ (KernelFourier.norm_coefficient_le · _) k
  rw [OpMatrix.apply_add_seq M hd' hv, symbolConnection_jet T, matrixProduct_apply _ _ (fourierCoeff_rapid hw)]
  congr 1
  have hc : (fun s : ℝ => logMatrix.value u ((s : AddCircle L),offsetZero)) = c :=
    funext fun s => logMatrix_actual T hne s offsetZero
  let g (j : ℤ) := (Real.log (freqWeight j) : ℂ) • AddCircle.fourierCoeff (toCircle L c) (n-j) (w j)
  calc
    M.apply d n = ∑' j, g (n-j) := by
      unfold OpMatrix.apply
      apply tsum_congr
      intro j
      change (logMatrix.localMatrix offsetZero u) j (n-j) (d (n-j)) = g (n-j)
      rw [localMatrix_entry T hne, hc]
      simp only [d, g, sub_sub_cancel, map_smul]
    _ = ∑' j, g j := (Equiv.subLeft n).tsum_eq g

theorem transportTerm_fourier (T : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y)
    (n : ℤ) :
    let b (s : ℝ) := ((-(tangentialField L lam Γ s / (L * lam)) : ℝ) : ℂ)
    let w := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y))
    AddCircle.fourierCoeff (toCircle L fun s =>
      (-(tangentialField L lam Γ s / lam) : ℝ) • complexComponents (deriv y s)) n =
      ∑' k : ℤ, AddCircle.fourierCoeff (toCircle L b) (n-k) •
        (2 * Real.pi * Complex.I * k : ℂ) • w k := by
  dsimp only
  let b (s : ℝ) := ((-(tangentialField L lam Γ s / (L * lam)) : ℝ) : ℂ)
  let w := complexComponents ∘ y
  let v (s : ℝ) := (L : ℂ) • deriv w s
  have hp := tangentialField_continuous_periodic T hne
  have hb : Continuous b := Complex.ofRealCLM.continuous.comp (hp.1.div_const _).neg
  have hbp : Periodic b L := hp.2.comp (fun r : ℝ => ((-(r / (L*lam)) : ℝ) : ℂ))
  have hw : IsSmoothPeriodic L w := ⟨complexComponents.contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hv : IsSmoothPeriodic L v := ⟨hw.deriv.smooth.const_smul _, hw.deriv.periodic.comp _⟩
  let A : ℂ →L[ℂ] EndC := (ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ ℂ²)
  let c₀ := ContinuousLinearMap.compLeftContinuous ℂ _ A (toCircle L b)
  let v₀ := toCircle L v
  let J : C(AddCircle L, ℂ²) := ⟨fun x => c₀ x (v₀ x), c₀.continuous.clm_apply v₀.continuous⟩
  have hL : 0 < L := Fact.out
  have he (s : ℝ) : J (s : AddCircle L) = (-(tangentialField L lam Γ s / lam) : ℝ) • complexComponents (deriv y s) := by
    change (A (toCircle L b (s : AddCircle L))) (v₀ (s : AddCircle L)) = _
    rw [toCircle_apply hb hbp, toCircle_apply hv.smooth.continuous hv.periodic]
    have hd := (complexComponents.hasFDerivAt.comp_hasDerivAt s ((hy.smooth.differentiable (by simp)) s).hasDerivAt).deriv
    change b s • ((L : ℂ) • deriv w s) = _
    rw [hd, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1
    dsimp [b]
    push_cast
    field_simp [T.framed.pos.ne', hL.ne']
  rw [toCircle_of_pointwise J he]
  change AddCircle.fourierCoeff (fun x => c₀ x (v₀ x)) n = _
  rw [fourierCoeff_pointwise c₀ v₀ (KernelFourier.summable_smooth_coeff (hv.smooth.of_le (by simp)) hv.periodic)]
  have hv₀ : v₀ = (L : ℂ) • toCircle L (deriv w) :=
    toCircle_of_pointwise _ fun s => by rw [smul_apply, toCircle_apply hw.deriv.smooth.continuous hw.deriv.periodic]
  have hc (j : ℤ) : AddCircle.fourierCoeff c₀ j = AddCircle.fourierCoeff (toCircle L b) j •
      ContinuousLinearMap.id ℂ ℂ² := KernelFourier.coefficient_map A (toCircle L b) j
  have hvC (j : ℤ) : AddCircle.fourierCoeff v₀ j = (L : ℂ) • AddCircle.fourierCoeff (toCircle L (deriv w)) j := by
    rw [hv₀, ← KernelFourier.coefficient_apply, map_smul, KernelFourier.coefficient_apply]
  apply tsum_congr
  intro j
  rw [hc, hvC, fourierCoeff_derivative hw, smul_apply, ContinuousLinearMap.id_apply]
  simp only [smul_smul]
  congr 1
  field_simp [show (L : ℂ) ≠ 0 by exact_mod_cast hL.ne']
  exact mul_comm _ _

end GPFilament.NormalKernel
