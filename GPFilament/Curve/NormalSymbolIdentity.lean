/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalSymbolConvolution

/-! # The complete symbol identity on smooth normal fields -/

@[expose] public section

open Function MeasureTheory
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

variable {L : ℝ} [Fact (0 < L)]
variable {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}

open KernelFamily

private def ContinuousPeriodic (L : ℝ) (f : ℝ → ℂ²) : Prop := Continuous f ∧ Periodic f L

omit [Fact (0 < L)] in
private theorem continuousPeriodic_of_eval (v : C(AddCircle L, ℂ²)) {w : ℝ → ℂ²}
    (h : ∀ s : ℝ, w s = v (s : AddCircle L)) : ContinuousPeriodic L w := by
  have he : w = fun s : ℝ => v (s : AddCircle L) := funext h
  rw [he]
  exact ⟨ChartPrimitive.coe_continuous v, ChartPrimitive.coe_periodic v⟩

omit [Fact (0 < L)] in
private theorem ContinuousPeriodic.add {v w : ℝ → ℂ²} (hv : ContinuousPeriodic L v) (hw : ContinuousPeriodic L w) :
    ContinuousPeriodic L (fun x => v x + w x) := ⟨hv.1.add hw.1, hv.2.add hw.2⟩

private theorem fourier_add {v w : ℝ → ℂ²} (hv : ContinuousPeriodic L v) (hw : ContinuousPeriodic L w) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s => v s + w s) n =
      AddCircle.fourierCoeff (toCircle L v) n + AddCircle.fourierCoeff (toCircle L w) n := by
  have h : toCircle L (fun s => v s + w s) = toCircle L v + toCircle L w :=
    toCircle_of_pointwise _ fun s => by rw [add_apply, toCircle_apply hv.1 hv.2, toCircle_apply hw.1 hw.2]
  rw [h, ← KernelFourier.coefficient_apply, map_add, KernelFourier.coefficient_apply, KernelFourier.coefficient_apply]

private theorem localAction_continuous_periodic (P : KernelFamily L EndC) (h : Field.HalfPeriod L)
    (T : IsFramedLoop L lam a Γ e₁ e₂) (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0)
    {w : ℝ → ℂ²} (hw : ContinuousPeriodic L w) :
    ContinuousPeriodic L (localAction P h (toCircle L (symbolJet a Γ e₁)) w) := by
  have hP := spatialPair_contDiff_periodic (P.actual T hne) h
  exact ⟨hP.1.continuous.clm_apply hw.1, fun s => by unfold localAction value; rw [hw.2 s, AddCircle.coe_add_period]⟩

private theorem signedAction_continuous_periodic (P : KernelFamily L EndC)
    (T : IsFramedLoop L lam a Γ e₁ e₂) (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0)
    {w : ℝ → ℂ²} (hw : ContinuousPeriodic L w) :
    ContinuousPeriodic L (signedAction P (toCircle L (symbolJet a Γ e₁)) w) := by
  obtain ⟨B,_,hB⟩ := P.signedMatrix_represents T hne
  apply continuousPeriodic_of_eval (B (toCircle L w))
  intro s
  rw [hB]
  unfold signedAction
  simp_rw [toCircle_apply hw.1 hw.2]

private theorem normalBounded_fourier (T : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (n : ℤ) :
    let u := toCircle L (symbolJet a Γ e₁)
    let w := complexComponents ∘ y
    let φ := liftWave L lam Γ (frameField e₁ e₂ y)
    let wz := AddCircle.fourierCoeff (toCircle L w)
    let Rlog := matrixProduct (logMatrix.localMatrix offsetZero u) (logCorrection (L * symbolConnection u))
    AddCircle.fourierCoeff (toCircle L fun s =>
      signedAction shiftedNormal u w s + localAction localNormal offsetZero u w s +
      localAction endpoint.complexEndFamily offsetPos u (fun t => w (t + L/2)) s +
      localAction endpoint.complexEndFamily offsetNeg u (fun t => w (t + -(L/2))) s +
      signedAction shiftedLift u φ s + localAction localLift offsetZero u φ s) n + Rlog.apply wz n =
      (normalRemainder u).apply wz n := by
  dsimp only
  let u := toCircle L (symbolJet a Γ e₁)
  let w := complexComponents ∘ y
  let φ := liftWave L lam Γ (frameField e₁ e₂ y)
  let wh := AddCircle.fourierCoeff (toCircle L w)
  let vh := AddCircle.fourierCoeff (toCircle L φ)
  have hw : IsSmoothPeriodic L w := ⟨complexComponents.contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hv : IsSmoothPeriodic L φ := liftWave_smooth_periodic T hy
  have hwb (k : ℤ) : ‖wh k‖ ≤ ‖toCircle L w‖ := KernelFourier.norm_coefficient_le k _
  have hvb (k : ℤ) : ‖vh k‖ ≤ ‖toCircle L φ‖ := KernelFourier.norm_coefficient_le k _
  have hwr : IsRapid wh := fourierCoeff_rapid hw
  have hplus (r : ℝ) : IsSmoothPeriodic L (fun t => w (t+r)) :=
    ⟨hw.smooth.comp (contDiff_id.add contDiff_const), fun t => by rw [add_right_comm, hw.periodic (t+r)]⟩
  have hwc : ContinuousPeriodic L w := ⟨hw.smooth.continuous, hw.periodic⟩
  have hvc : ContinuousPeriodic L φ := ⟨hv.smooth.continuous, hv.periodic⟩
  have c₁ := signedAction_continuous_periodic shiftedNormal T hne hwc
  have c₂ := localAction_continuous_periodic localNormal offsetZero T hne hwc
  have c₃ := localAction_continuous_periodic endpoint.complexEndFamily offsetPos T hne
    (⟨(hplus (L/2)).smooth.continuous, (hplus (L/2)).periodic⟩ : ContinuousPeriodic L fun t => w (t+L/2))
  have c₄ := localAction_continuous_periodic endpoint.complexEndFamily offsetNeg T hne
    (⟨(hplus (-(L/2))).smooth.continuous, (hplus (-(L/2))).periodic⟩ : ContinuousPeriodic L fun t => w (t+ -(L/2)))
  have c₅ := signedAction_continuous_periodic shiftedLift T hne hvc
  have c₆ := localAction_continuous_periodic localLift offsetZero T hne hvc
  change AddCircle.fourierCoeff (toCircle L fun s => _) n + _ =
    (normalRemainder u).apply wh n
  rw [fourier_add ((((c₁.add c₂).add c₃).add c₄).add c₅) c₆,
    fourier_add (((c₁.add c₂).add c₃).add c₄) c₅, fourier_add ((c₁.add c₂).add c₃) c₄,
    fourier_add (c₁.add c₂) c₃, fourier_add c₁ c₂]
  unfold signedAction localAction
  rw [signedMatrix_fourier T hne shiftedNormal hw, localMatrix_fourier_smooth T hne localNormal offsetZero hw,
    localMatrix_fourier_smooth T hne endpoint.complexEndFamily offsetPos (hplus (L/2)),
    localMatrix_fourier_smooth T hne endpoint.complexEndFamily offsetNeg (hplus (-(L/2))),
    signedMatrix_fourier T hne shiftedLift hv, localMatrix_fourier_smooth T hne localLift offsetZero hv]
  unfold normalRemainder
  simp_rw [OpMatrix.apply_add_matrix _ _ hwb]
  rw [matrixProduct_apply (endpoint.complexEndFamily.localMatrix offsetPos u) (shiftMatrix L (L/2)) hwr,
    matrixProduct_apply (endpoint.complexEndFamily.localMatrix offsetNeg u) (shiftMatrix L (-(L/2))) hwr,
    matrixProduct_apply (shiftedLift.signedMatrix u + localLift.localMatrix offsetZero u)
      (matrixProduct (liftDiagonal L) (liftSource.localMatrix offsetZero u)) hwr,
    matrixProduct_apply (liftDiagonal L) (liftSource.localMatrix offsetZero u) hwr]
  have hφ : (liftDiagonal L).apply ((liftSource.localMatrix offsetZero u).apply wh) = vh :=
    funext fun j => (liftWave_fourier T hne hy j).symm
  rw [hφ, OpMatrix.apply_add_matrix _ _ hvb]
  have hShift (r : ℝ) : (shiftMatrix L r).apply wh =
      AddCircle.fourierCoeff (toCircle L fun s => w (s+r)) :=
    funext fun n => (shiftMatrix_fourier hw r n).symm
  rw [hShift (L/2), hShift (-(L/2))]
  abel

private theorem transportSummable (b : C(AddCircle L, ℂ)) {w : ℝ → ℂ²}
    (hw : IsSmoothPeriodic L w) (n : ℤ) :
    Summable fun k : ℤ => AddCircle.fourierCoeff b (n-k) •
      (2 * Real.pi * Complex.I * k : ℂ) • AddCircle.fourierCoeff (toCircle L w) k := by
  have hs := fourierCoeff_rapid hw 1
  simp only [Real.rpow_one] at hs
  apply Summable.of_norm
  refine (hs.mul_left ‖b‖).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  rw [norm_smul, norm_smul]
  refine mul_le_mul (KernelFourier.norm_coefficient_le (n-k) b) ?_
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have he : ‖(2 * Real.pi * Complex.I * k : ℂ)‖ = |2 * Real.pi * (k : ℝ)| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_intCast,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos]
  rw [he]
  have hsq := freqWeight_sq k
  have hk : |2 * Real.pi * (k : ℝ)| ^ 2 = (2 * Real.pi * (k : ℝ)) ^ 2 := sq_abs _
  exact le_of_sq_le_sq (by linarith) (freqWeight_pos k).le

set_option maxHeartbeats 900000 in
theorem normalField_fourier_identity (T : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (n : ℤ) :
    let u := toCircle L (symbolJet a Γ e₁)
    let Y := frameField e₁ e₂ y
    let w := AddCircle.fourierCoeff (toCircle L (frameComponents e₁ e₂ Y))
    AddCircle.fourierCoeff (toCircle L (frameComponents e₁ e₂
      (normalFieldVariation L lam Γ (constantSpeedLift L lam Γ Y)))) n =
      rotSymbol (flatSymbol (L*lam) (L*a) n) (flatSymbol (L*lam) (-(L*a)) n) (w n) +
      (∑' k : ℤ, (AddCircle.fourierCoeff (toCircle L fun s => ((-(tangentialField L lam Γ s / (L*lam)) : ℝ) : ℂ))
          (n-k) • (2 * Real.pi * Complex.I * k) • w k + (Real.log (freqWeight k) : ℂ) •
            AddCircle.fourierCoeff (toCircle L fun s => curvatureLog (normalCurvature lam Γ e₁ e₂ s)) (n-k) (w k))) +
      (normalRemainder u).apply w n := by
  dsimp only
  rw [frameComponents_frameField T.framed]
  let u := toCircle L (symbolJet a Γ e₁)
  let w := complexComponents ∘ y
  let φ := liftWave L lam Γ (frameField e₁ e₂ y)
  let wh := AddCircle.fourierCoeff (toCircle L w)
  let h₀ (s : ℝ) := (lam⁻¹^2 : ℝ) • rotC (complexComponents (flatNormalOperator L a y s))
  let h₁ (s : ℝ) := curvatureLog (normalCurvature lam Γ e₁ e₂ s)
    ((1/2 : ℂ) • complexComponents (logNormalOperator L a y s))
  let h₂ (s : ℝ) := (-(tangentialField L lam Γ s / lam) : ℝ) • complexComponents (deriv y s)
  let h₃ (s : ℝ) := signedAction shiftedNormal u w s + localAction localNormal offsetZero u w s +
    localAction endpoint.complexEndFamily offsetPos u (fun t => w (t + L/2)) s +
    localAction endpoint.complexEndFamily offsetNeg u (fun t => w (t + -(L/2))) s +
    signedAction shiftedLift u φ s + localAction localLift offsetZero u φ s
  have hw : IsSmoothPeriodic L w := ⟨complexComponents.contDiff.comp hy.smooth, hy.periodic.comp _⟩
  have hv : IsSmoothPeriodic L φ := liftWave_smooth_periodic T hy
  have hwc : ContinuousPeriodic L w := ⟨hw.smooth.continuous, hw.periodic⟩
  have hvc : ContinuousPeriodic L φ := ⟨hv.smooth.continuous, hv.periodic⟩
  have hwp (r : ℝ) : ContinuousPeriodic L (fun t => w (t+r)) :=
    ⟨hwc.1.comp (continuous_id.add continuous_const), fun s => by
      change w (s+L+r) = w (s+r)
      rw [add_right_comm, hwc.2 (s+r)]⟩
  have hc₀' := flatNormal_complex_continuous_periodic a hy
  have hc₀ : ContinuousPeriodic L h₀ :=
    ⟨(rotC.continuous.comp hc₀'.1).const_smul (lam⁻¹^2 : ℝ),
      hc₀'.2.comp (fun z : ℂ² => (lam⁻¹^2 : ℝ) • rotC z)⟩
  let z (s : ℝ) := (1/2 : ℂ) • complexComponents (logNormalOperator L a y s)
  have hz₀ := logNormal_complex_continuous_periodic a hy
  have hz : ContinuousPeriodic L z :=
    ⟨hz₀.1.const_smul (1/2 : ℂ), hz₀.2.comp (fun z : ℂ² => (1/2 : ℂ) • z)⟩
  have he₁ : h₁ = localAction logMatrix offsetZero u z := funext fun s => by
    change (curvatureLog (normalCurvature lam Γ e₁ e₂ s)) (z s) = _
    rw [localAction, logMatrix_actual T hne]
  have hc₁ : ContinuousPeriodic L h₁ := he₁.symm ▸ localAction_continuous_periodic logMatrix offsetZero T hne hz
  have hn := tangentialField_continuous_periodic T hne
  have hc₂ : ContinuousPeriodic L h₂ := ⟨(hn.1.div_const _).neg.smul
    (complexComponents.continuous.comp hy.deriv.smooth.continuous),
    fun s => by unfold h₂; rw [hn.2 s, hy.deriv.periodic s]⟩
  have hc₃ : ContinuousPeriodic L h₃ :=
    (((((signedAction_continuous_periodic shiftedNormal T hne hwc).add
      (localAction_continuous_periodic localNormal offsetZero T hne hwc)).add
      (localAction_continuous_periodic endpoint.complexEndFamily offsetPos T hne (hwp (L/2)))).add
      (localAction_continuous_periodic endpoint.complexEndFamily offsetNeg T hne (hwp (-(L/2))))).add
      (signedAction_continuous_periodic shiftedLift T hne hvc)).add
      (localAction_continuous_periodic localLift offsetZero T hne hvc)
  have hd := funext (normalField_decomposition T hne hy)
  rw [hd]
  have hsum : (fun s => h₀ s + h₁ s + h₂ s +
      signedAction shiftedNormal u w s + localAction localNormal offsetZero u w s +
      localAction endpoint.complexEndFamily offsetPos u (fun t => w (t+L/2)) s +
      localAction endpoint.complexEndFamily offsetNeg u (fun t => w (t+ -(L/2))) s +
      signedAction shiftedLift u φ s + localAction localLift offsetZero u φ s) =
      fun s => (h₀ s + h₁ s + h₂ s) + h₃ s := by funext s; dsimp only [h₃]; abel
  rw [hsum, fourier_add ((hc₀.add hc₁).add hc₂) hc₃, fourier_add (hc₀.add hc₁) hc₂, fourier_add hc₀ hc₁]
  simp only [h₀, h₁, h₂]
  rw [flatNormal_fourier a hy T.framed.pos, logTerm_fourier T hne hy, transportTerm_fourier T hne hy]
  let b₀ := toCircle L (fun s => ((-(tangentialField L lam Γ s / (L*lam)) : ℝ) : ℂ))
  let c₀ := toCircle L (fun s => curvatureLog (normalCurvature lam Γ e₁ e₂ s))
  let q (j : ℤ) := AddCircle.fourierCoeff b₀ (n-j) • (2 * Real.pi * Complex.I * j) • wh j
  let r (j : ℤ) := (Real.log (freqWeight j) : ℂ) • AddCircle.fourierCoeff c₀ (n-j) (wh j)
  have hq : Summable q := transportSummable b₀ hw n
  have hr : Summable r := by
    simp only [r, ← map_smul]
    exact fourierCoeff_pointwise_summable c₀ (summable_log_smul_fourierCoeff hw) n
  change _ = _ + (∑' j, (q j + r j)) + _
  rw [hq.tsum_add hr]
  have hb := normalBounded_fourier T hne hy n
  change AddCircle.fourierCoeff (toCircle L h₃) n +
    (matrixProduct (logMatrix.localMatrix offsetZero u) (logCorrection (L * symbolConnection u))).apply wh n = _ at hb
  rw [← hb]
  abel

end GPFilament.NormalKernel
