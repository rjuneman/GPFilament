/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.RemainderAssembly
public import GPFilament.Curve.NormalConvolution
public import GPFilament.Curve.NormalKernelAction
public import GPFilament.Curve.LiftFourier

/-! # Fourier evaluation of the assembled terms of the normal-field matrix -/

@[expose] public section

open Set MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

variable {L : ℝ} [Fact (0 < L)]
variable {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (T : IsFramedLoop L lam a Γ e₁ e₂)
variable (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0)
local notation "u" => toCircle L (symbolJet a Γ e₁)

namespace KernelFamily

include T hne

theorem localMatrix_entry (P : KernelFamily L EndC) (h : Field.HalfPeriod L) (j k : ℤ) :
    P.localMatrix h u j k =
      AddCircle.fourierCoeff (toCircle L fun s => P.value u ((s : AddCircle L),h)) j :=
  ((Classical.choose_spec (exists_spatialPairMultiplication (L := L))).2 _ (P.actual T hne) h).1 j k

theorem localMatrix_fourier (P : KernelFamily L EndC) (h : Field.HalfPeriod L) {w : ℝ → ℂ²}
    (hw : Continuous w) (hp : Periodic w L) (hs : Summable fun k => ‖AddCircle.fourierCoeff (toCircle L w) k‖)
    (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s => P.value u ((s : AddCircle L),h) (w s)) n =
      (P.localMatrix h u).apply (AddCircle.fourierCoeff (toCircle L w)) n := by
  let c (s : ℝ) := P.value u ((s : AddCircle L),h)
  let w₀ := toCircle L w
  let c₀ := toCircle L c
  let z : C(AddCircle L, ℂ²) := ⟨fun x => c₀ x (w₀ x), c₀.continuous.clm_apply w₀.continuous⟩
  have hc := spatialPair_contDiff_periodic (P.actual T hne) h
  have hz : toCircle L (fun s => c s (w s)) = z :=
    toCircle_of_pointwise z fun s => by
      change c₀ (s : AddCircle L) (w₀ (s : AddCircle L)) = _
      rw [toCircle_apply (f := c) hc.1.continuous hc.2, toCircle_apply (f := w) hw hp]
  change AddCircle.fourierCoeff (toCircle L (fun s => c s (w s))) n = _
  rw [hz]
  change AddCircle.fourierCoeff (fun x => c₀ x (w₀ x)) n = _
  rw [fourierCoeff_pointwise c₀ w₀ hs, OpMatrix.apply]
  simp_rw [localMatrix_entry T hne]
  simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
    ((Equiv.subLeft n).tsum_eq (fun k => AddCircle.fourierCoeff c₀ (n-k) (AddCircle.fourierCoeff w₀ k))).symm

theorem localMatrix_fourier_smooth (P : KernelFamily L EndC) (h : Field.HalfPeriod L) {w : ℝ → ℂ²}
    (hw : IsSmoothPeriodic L w) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s => P.value u ((s : AddCircle L),h) (w s)) n =
      (P.localMatrix h u).apply (AddCircle.fourierCoeff (toCircle L w)) n :=
  P.localMatrix_fourier T hne h hw.smooth.continuous hw.periodic
    (KernelFourier.summable_smooth_coeff (hw.smooth.of_le (by simp)) hw.periodic) n

theorem signedMatrix_represents (P : KernelFamily L EndC) :
    ∃ B : C(AddCircle L, ℂ²) → C(AddCircle L, ℂ²), OpMatrix.Represents (P.signedMatrix u) B ∧
      ∀ w (s : ℝ),
        B w (s : AddCircle L) = ∫ h in -(L/2)..L/2, h.sign •
          P.value u ((s : AddCircle L),halfProject L h) (w ((s+h : ℝ) : AddCircle L)) :=
  (Classical.choose_spec (exists_spatialPairIntegral (sign_intervalIntegrable
    (by linarith [Fact.out (p := 0 < L)] : 0 ≤ L/2)))).2 _ (P.actual T hne)

theorem signedMatrix_fourier (P : KernelFamily L EndC) {w : ℝ → ℂ²} (hw : IsSmoothPeriodic L w) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s => ∫ h in -(L/2)..L/2, h.sign •
      P.value u ((s : AddCircle L),halfProject L h) (w (s+h))) n =
      (P.signedMatrix u).apply (AddCircle.fourierCoeff (toCircle L w)) n := by
  obtain ⟨B,hB,h⟩ := P.signedMatrix_represents T hne
  have hz : toCircle L (fun s => ∫ h in -(L/2)..L/2, h.sign • P.value u ((s : AddCircle L),halfProject L h) (w (s+h))) =
      B (toCircle L w) := by
    apply toCircle_of_pointwise
    intro s
    rw [h]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [toCircle_apply hw.smooth.continuous hw.periodic]
  rw [hz]
  exact hB hw.smooth hw.periodic n

end KernelFamily

theorem shiftMatrix_fourier {w : ℝ → ℂ²} (hw : IsSmoothPeriodic L w) (b : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s => w (s+b)) n =
      (shiftMatrix L b).apply (AddCircle.fourierCoeff (toCircle L w)) n := by
  have he : toCircle L (fun s => w (s+b)) = translateCircle b (toCircle L w) :=
    toCircle_of_pointwise _ fun s => by
      rw [translateCircle_apply, ← AddCircle.coe_add, toCircle_apply hw.smooth.continuous hw.periodic]
  rw [he, shiftMatrix_apply, ← KernelFourier.coefficient_apply, KernelFourier.coefficient_translate,
    KernelFourier.coefficient_apply]

def liftWave (L lam : ℝ) (Γ : ℝ → ℝ³) (Y : ℝ → ℝ³) (s : ℝ) : ℂ² :=
  !₂[(liftComponent L lam Γ Y s : ℂ), (circleMean L (fun t => ⟪deriv (deriv Γ) t, Y t⟫_ℝ / lam) : ℂ)]

include T in
theorem liftWave_smooth_periodic {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) :
    IsSmoothPeriodic L (liftWave L lam Γ (frameField e₁ e₂ y)) := by
  have hg := liftComponent_smooth_periodic T hy
  refine ⟨?_, fun s => ?_⟩
  · apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact Complex.ofRealCLM.contDiff.comp hg.smooth
    · exact contDiff_const
  · unfold liftWave
    rw [hg.periodic s]

include T hne in
theorem liftWave_fourier {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y)
    (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L (liftWave L lam Γ (frameField e₁ e₂ y))) n =
      (liftDiagonal L).apply
        ((KernelFamily.liftSource.localMatrix KernelFamily.offsetZero u).apply
        (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)))) n := by
  let g (s : ℝ) := ⟪deriv (deriv Γ) s, frameField e₁ e₂ y s⟫_ℝ / lam
  have hg : IsSmoothPeriodic L g := liftSource_smooth_periodic T hy
  have hcy : IsSmoothPeriodic L (complexComponents ∘ y) :=
    ⟨complexComponents.contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hv (s : ℝ) : KernelFamily.liftSource.value u ((s : AddCircle L),KernelFamily.offsetZero)
      ((complexComponents ∘ y) s) = !₂[(g s : ℂ),0] := by
    rw [Function.comp_apply, KernelFamily.liftSource_actual T hne, ← liftSource_eq_curvature T.framed]
  have hd (j : ℤ) :
      ((KernelFamily.liftSource.localMatrix KernelFamily.offsetZero u).apply
        (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y))) j) 0 =
          AddCircle.fourierCoeff (toCircle L (fun s => (g s : ℂ))) j := by
    rw [← KernelFamily.localMatrix_fourier_smooth T hne _ _ hcy]
    simp_rw [hv]
    let c (s : ℝ) : ℂ² := !₂[(g s : ℂ),0]
    let A : ℂ² →L[ℂ] ℂ := EuclideanSpace.proj 0
    have hc : Continuous c := by
      apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => ℂ)).symm.continuous.comp
      apply continuous_pi
      intro k
      fin_cases k
      · exact Complex.ofRealCLM.continuous.comp hg.smooth.continuous
      · exact continuous_const
    have hp : Periodic c L := by intro s; unfold c; rw [hg.periodic s]
    have he : toCircle L (fun s => (g s : ℂ)) = ContinuousLinearMap.compLeftContinuous ℂ _ A (toCircle L c) :=
      toCircle_of_pointwise _ fun s => by
        change toCircle L c (s : AddCircle L) 0 = _
        rw [toCircle_apply hc hp]
        rfl
    rw [he]
    exact (KernelFourier.coefficient_map A (toCircle L c) j).symm
  rw [liftDiagonal_apply, hd 0, hd n]
  exact fourierCoeff_liftPair hg n

theorem logHalf_fourier {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (n : ℤ) :
    let w := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y))
    AddCircle.fourierCoeff (toCircle L fun s => (1 / 2 : ℂ) • complexComponents (logNormalOperator L a y s)) n =
      (Real.log (freqWeight n) : ℂ) • w n + (logCorrection (L*a)).apply w n := by
  dsimp only
  let z := complexComponents ∘ logNormalOperator L a y
  have hz := logNormal_complex_continuous_periodic a hy
  have he : toCircle L (fun s => (1/2 : ℂ) • z s) = (1/2 : ℂ) • toCircle L z := by
    apply toCircle_of_pointwise
    intro s
    rw [smul_apply, toCircle_apply (f := z) hz.1 hz.2]
  change AddCircle.fourierCoeff (toCircle L (fun s => (1/2 : ℂ) • z s)) n = _
  rw [he, ← KernelFourier.coefficient_apply, map_smul, KernelFourier.coefficient_apply,
    logNormal_fourier a hy, logCorrection_apply]
  let w := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n
  have hs : w = circularProj 1 w + circularProj (-1) w := by
    rw [← add_apply, circularProj_sum, ContinuousLinearMap.id_apply]
  have hl : (Real.log (freqWeight n) : ℂ) • w =
      (Real.log (freqWeight n) : ℂ) • circularProj 1 w + (Real.log (freqWeight n) : ℂ) • circularProj (-1) w := by
    rw [← smul_add, ← hs]
  rw [show (AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) n) = w from rfl, hl]
  simp only [← sub_eq_add_neg, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_add, smul_smul]
  module

end GPFilament.NormalKernel
