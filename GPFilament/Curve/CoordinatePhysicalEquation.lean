/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocalBlocks
public import GPFilament.Curve.CoordinateDefectAction
public import GPFilament.Curve.CoordinateDriftAction
public import GPFilament.Curve.CoordinateRateMean

/-! # The transformed spatial operator on the actual curve -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace ENNReal

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps OpMatrix NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L R r σ K : ℝ} [Fact (0 < L)]
variable (S : Solver L r σ (R+1) K)

theorem linearDelta_actual {a δ 𝔠 β : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : IsSmoothPeriodic L f) {u : Path L LinearJet}
    (hu : stateBackground L u = input L b f β δ 𝔠) :
    linearDelta u = δ := by
  change ChartPrimitive.mean (graphDelta (stateBackground L u)) = δ
  rw [hu,ChartPrimitive.mean_apply]
  have h (s : ℝ) : graphDelta (input L b f β δ 𝔠) (s : AddCircle L) = δ := by
    change (input L b f β δ 𝔠 (s : AddCircle L)).2.2.1 = δ
    rw [input_apply L hb hf.smooth hf.periodic]
    rfl
  rw [funext h,ChartPrimitive.mean_const]

theorem fieldRemainderBlock_actual {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : IsSmoothPeriodic L f) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {u : Path L LinearJet} (hu : stateBackground L u = input L b f β δ 𝔠)
    {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (βw : ℝ) (n : ℤ) :
    let Γ := b.graph f g
    let e := b.loopFrame L lam f g
    let a := frameConnection e.1 e.2 0
    let v := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ w))
    (fieldRemainderBlock S NormalKernel.normalRemainder u).apply (directionCoeff L w βw) n =
      δ • normalIncl ((NormalKernel.normalRemainder (toCircle L (symbolJet a Γ e.1))).apply v n) := by
  intro Γ e a' v
  let W := directionCoeff L w βw
  have hS : Summable (fun k ↦ ‖W k‖) := by simpa using directionCoeff_rapid hw βw 0
  have hW (k : ℤ) : ‖W k‖ ≤ ∑' j, ‖W j‖ := hS.le_tsum k (fun _ _ ↦ norm_nonneg _)
  let A := embedNormalMatrix (NormalKernel.normalRemainder (graphSymbolInput S (stateBackground L u)))
  have hsmul : (linearDelta u • A).apply W n = linearDelta u • A.apply W n := by
    change (∑' j, (linearDelta u • A j (n-j)) (W (n-j))) = _
    simp only [smul_apply]
    exact (summable_action A hW n).of_norm.tsum_const_smul _
  change (linearDelta u • A).apply W n = _
  rw [hsmul,linearDelta_actual hb hf hu]
  unfold A
  rw [embedNormalMatrix_action _ hW,hu,graphSymbolInput_eval S hb hf h]
  exact congrArg (fun z ↦ δ • normalIncl ((NormalKernel.normalRemainder (toCircle L (symbolJet a' Γ e.1))).apply z n))
    (funext (normalProj_directionCoeff hw βw))

set_option maxHeartbeats 1300000 in
/-- The spatial linearization and the varying coordinates sum to the curve system on the physical coefficients. -/
theorem physical_equation {δ 𝔠 t : ℝ} {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {g : ℝ → ℝ → ℝ}
    {lam : ℝ → ℝ} {β a : ℝ} (hR : 0 < R) (hb : (b t).IsSmooth L a)
    (hf : IsSmoothPeriodic L (f · t)) (hg : IsSmoothPeriodic L (g · t))
    (h : RecoveredGraph S (b t) (f · t) (g · t) β (lam t) δ 𝔠)
    {u : ℝ → Path L LinearJet} (hu : stateBackground L (u t) = input L (b t) (f · t) β δ 𝔠)
    (hU : u t ∈ linearRemainderDomain S)
    {y : ℝ → ℝ²} {η : ℝ → ℝ} {βy μ : ℝ} (hy : IsSmoothPeriodic L y)
    (hη : (b t).IsChartVariation L (f · t) (g · t) y βy η)
    {Y : ℝ → ℝ³}
    (hY : let Γ := (b t).graph (f · t) (g · t)
      let e := (b t).loopFrame L (lam t) (f · t) (g · t)
      AmbientLinearization L δ 𝔠 (lam t) Γ e.1 e.2 ((b t).variation y η) Y μ)
    {ηY : ℝ → ℝ} (hηY : (b t).IsChartVariation L (f · t) (g · t) (variationNormal (b t).e₁ (b t).e₂ Y)
      (circleMean L fun s ↦ ⟪Y s,deriv (b t).c s⟫_ℝ) ηY) (n : ℤ) :
    let p := coordinatePathInput (u t)
    let W := (toLoop S p).apply (directionCoeff L y βy)
    let D := backgroundProject (b t) (toCircle L Y - toCircle L (driftVariation (b t) y η))
    let Q τ := linearRemainder S NormalKernel.normalRemainder (u τ)
    (toLoop S p).apply (directionFourier D) n + (timeCoordinateTerm S p (coordinatePathRate (u t))).apply W n =
      (chartSystem L δ 𝔠 b f g lam Q).apply δ⁻¹ t W n := by
  intro p W D Q
  let q := input L (b t) (f · t) β δ 𝔠
  let v := remainderInput q
  let Γ := (b t).graph (f · t) (g · t)
  let e := (b t).loopFrame L (lam t) (f · t) (g · t)
  let X := (b t).variation y η
  let ξ (s : ℝ) := ηY s - ⟪Y s,deriv (b t).c s⟫_ℝ
  let Z (s : ℝ) := ξ s • deriv (b t).c s
  let A := toLoop S p
  let P := equationRemainderBlocks S NormalKernel.normalRemainder (u t)
  let K := timeCoordinateTerm S p (coordinatePathRate (u t))
  let w := variationNormal e.1 e.2 X
  let βw := circleMean L fun s ↦ ⟪X s,framedTangent (lam t) Γ s⟫_ℝ
  have hp : p = coordinateInput q := congrArg coordinateInput hu
  have hpD : p ∈ coordinateDomain S := hU.1.1.2.1
  have hv : v.1 ∈ tangentForcingDerivativeDomain S := by
    change (remainderInput (input L (b t) (f · t) β δ 𝔠)).1 ∈ tangentForcingDerivativeDomain S
    rw [← hu]
    exact hU.1.2
  have hpDen : (coordinateInput q).1 ∈ tangentDensityDomain S := hp ▸ hU.1.1.2.2
  have hpSmall : ‖tangentConstraintCorrection S (coordinateInput q)‖ < 1 := hp ▸ hU.2.2
  have hX : IsSmoothPeriodic L X := (b t).variation_smooth_periodic hb hy hη.1
  have hw : IsSmoothPeriodic L w := variationNormal_smooth_periodic
    ⟨h.framed.framed.smooth_fst,h.framed.periodic_fst⟩ ⟨h.framed.framed.smooth_snd,h.framed.periodic_snd⟩ hX
  have hW : W = directionCoeff L w βw := by
    change (toLoop S p).apply _ = _
    rw [hp,← toLoop_chartVariation S hb hf hy h hη (hp ▸ hpD),loopCoeff_eq_directionCoeff hb hy hη.1 h.framed]
  have hRapid : IsRapid W := by rw [hW]; exact directionCoeff_rapid hw βw
  have hMean : HasMeanMode W := by rw [hW]; exact directionCoeff_meanMode w βw
  have hS : Summable (fun j ↦ ‖W j‖) := by simpa using hRapid 0
  have hB (j : ℤ) : ‖W j‖ ≤ ∑' k, ‖W k‖ := hS.le_tsum j (fun _ _ ↦ norm_nonneg _)
  have hne (s j : ℝ) (hj : j ∈ Field.HalfPeriod L) : dividedDiff Γ s j ≠ 0 :=
    norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (h.chord_lower s j hj))
  have hs := hY.speed
  obtain ⟨c,hc⟩ := hY.tangentConstraint
  obtain ⟨hξ,hξ₀,_,c',hc'⟩ := chartVariation_tangentCorrection hb hY.smooth hηY hc
  change IsSmoothPeriodic L ξ at hξ
  have hb' : IsSmoothPeriodic L (b t).c := ⟨hb.loop.framed.smooth,hb.loop.periodic⟩
  have hZ : IsSmoothPeriodic L Z := ⟨hξ.smooth.smul hb'.deriv.smooth,fun x ↦ by
    change ξ (x+L) • deriv (b t).c (x+L) = _
    rw [hξ.periodic x,hb'.deriv.periodic x]⟩
  have hY₀ : A.apply (directionFourier (backgroundProject (b t) (toCircle L Y))) =
      ambientLoopFourier (L := L) (lam t) Γ e.1 e.2 Y +
        ambientLoopFourier (L := L) (lam t) Γ e.1 e.2 Z := by
    unfold A
    rw [hp]
    exact toLoop_backgroundProject S hb hf h (hp ▸ hpD) hY.smooth hηY
  have hD₀ : A.apply (directionFourier D) n =
      ambientLoopFourier (L := L) (lam t) Γ e.1 e.2 Y n +
        ambientLoopFourier (L := L) (lam t) Γ e.1 e.2 Z n -
          A.apply (directionFourier (backgroundProject (b t) (toCircle L (driftVariation (b t) y η)))) n := by
    unfold D
    rw [map_sub,map_sub]
    change evaluateAction n A (_ - _) = _
    rw [map_sub]
    change A.apply (directionFourier (backgroundProject (b t) (toCircle L Y))) n - _ = _
    rw [congrFun hY₀ n]
    rfl
  have hLift :
      (loopLiftMatrix L P.liftRow).apply W = AddCircle.fourierCoeff
        (toCircle L (fullLoopComponents (lam t) Γ e.1 e.2 X)) := by
    change (loopLiftMatrix L (multiplierMatrix (coefficientValue S 2) p)).apply W = _
    rw [hp,hW]
    exact loopLift_physical S hb hf h hX hs
  have hLoc := localBlocks_action S hR hb hf hg h hX hs
  have hRem := fieldRemainderBlock_actual S hb hf h hu hw βw n
  have hOut : tangentMean.apply (P.tangentOutput.apply ((loopLiftMatrix L P.liftRow).apply W)) =
      tangentCoeff L (fun _ ↦ circleMean L fun s ↦
        ⟪(lam t)⁻¹ • deriv (constantSpeedLift L (lam t) Γ (loopVelocity L δ 𝔠 (lam t) Γ)) s,X s⟫_ℝ) := by
    rw [hLift]
    have hV : IsSmoothPeriodic L (constantSpeedLift L (lam t) Γ (loopVelocity L δ 𝔠 (lam t) Γ)) :=
      ambientLift_smooth_periodic h.framed hne
    have H := tangentOutput_action S hR hb hf hg h hX
    change tangentMean.apply ((multiplierMatrix (tangentOutputCoefficient S) (remainderInput (stateBackground L (u t)))).apply
      (AddCircle.fourierCoeff (toCircle L (fullLoopComponents (lam t) Γ e.1 e.2 X)))) = _
    rw [hu,remainderInput,H]
    have hV' := hV.deriv.const_smul (lam t)⁻¹
    exact tangentMean_action_coeff ⟨hV'.smooth.inner ℝ hX.smooth,fun x ↦ by
      change ⟪((lam t)⁻¹ • deriv (constantSpeedLift L (lam t) Γ (loopVelocity L δ 𝔠 (lam t) Γ))) (x+L),
        X (x+L)⟫_ℝ = _
      rw [hV'.periodic x,hX.periodic x]
      rfl⟩
  have hCons : P.constraintCorrection.apply W =
      AddCircle.fourierCoeff (toCircle L (fullLoopComponents (lam t) Γ e.1 e.2 Z)) := by
    change (constraintRemainder S (remainderInput (stateBackground L (u t))) p
      (loopLiftMatrix L (multiplierMatrix (coefficientValue S 2) p))).apply W = _
    rw [hu,hp,hW]
    exact constraintRemainder_action S hR hb hf hg h hX hs hξ hξ₀ hpDen hv hpSmall hc'
  have hDrift :
      meanProjection.apply (P.drift.apply ((loopLiftMatrix L P.liftRow).apply W)) =
        directionFourier (backgroundProject (b t) (toCircle L (driftVariation (b t) y η))) := by
    rw [hLift]
    change meanProjection.apply ((multiplierMatrix (driftCoefficient S)
      (remainderInput (stateBackground L (u t)))).apply
        (AddCircle.fourierCoeff (toCircle L (fullLoopComponents (lam t) Γ e.1 e.2 X)))) = _
    rw [hu]
    exact drift_action S hb hf h hy hη.1
  have hRate : meanProjection.apply (K.apply W) = K.apply W :=
    (hasMeanMode_iff _).1 (timeCoordinateTerm_meanMode S hpD (coordinatePathRate (u t)) hB hMean)
  have hDriftBound : ∀ j, ‖directionFourier (backgroundProject (b t)
      (toCircle L (driftVariation (b t) y η))) j‖ ≤ ‖directionFourier (backgroundProject (b t)
      (toCircle L (driftVariation (b t) y η)))‖ :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero _
  have hDriftMean : HasMeanMode (A.apply (directionFourier (backgroundProject (b t)
      (toCircle L (driftVariation (b t) y η))))) := by
    apply hasMeanMode_of_commutes (toLoop_commutes S hpD) _ hDriftBound
    rw [backgroundProject_fourier hb (driftVariation_smooth_periodic hb hy hη.1)]
    exact directionCoeff_meanMode _ _
  have hConsMean := fullLoopCoefficients_mean h.framed hZ
  have hFieldMean : HasMeanMode (P.fieldRemainder.apply W) := by
    intro j hj
    change (fieldRemainderBlock S NormalKernel.normalRemainder (u t)).apply W j 2 = 0
    rw [hW,fieldRemainderBlock_actual S hb hf h hu hw βw j]
    simp
  let c₀ := binormalFactorAt (L := L) (δ,lam t,𝔠)
  let a₀ := frameConnection e.1 e.2 0
  let k := normalCurvature (lam t) Γ e.1 e.2
  let aZ := liftComponent L (lam t) Γ (loopVelocity L δ 𝔠 (lam t) Γ)
  let φ := liftComponent L (lam t) Γ (frameField e.1 e.2 w)
  let V := constantSpeedLift L (lam t) Γ (loopVelocity L δ 𝔠 (lam t) Γ)
  let r (s : ℝ) := c₀ • (⟪k s,w s⟫_ℝ • rotR (k s)) + (aZ s*a₀/lam t) • rotR (w s) +
    φ s • ((c₀/lam t) • rotR (covariantDeriv a₀ k s) + aZ s • k s) +
    (βw/lam t) • readComponents (e.1 s) (e.2 s) (deriv V s) + (δ*μ/lam t) • rotR (k s)
  let J := P.localNormal.apply W +
    P.localPrimitive.apply ((tangentialPrimitive L).apply (P.liftRow.apply W)) +
    P.meanTangentNormal.apply (tangentMean.apply W) -
    P.speedNormal.apply (tangentMean.apply (P.liftRow.apply W))
  have hLocalEq : J = AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (r s) 0) := by
    simp only [J,P,equationRemainderBlocks,coordinatePathInput,hu,hW]
    exact hLoc
  have hLocalMean : HasMeanMode J := by
    rw [hLocalEq]
    exact complexTriple_normal_mean r
  have hTMean : meanProjection.apply (tangentMean.apply (P.tangentOutput.apply ((loopLiftMatrix L P.liftRow).apply W))) =
      tangentMean.apply (P.tangentOutput.apply ((loopLiftMatrix L P.liftRow).apply W)) := by
    apply (hasMeanMode_iff _).1
    intro j hj
    simp [tangentMean_apply,hj]
  have hQ : (Q t).apply W = J +
      P.fieldRemainder.apply W + tangentMean.apply (P.tangentOutput.apply ((loopLiftMatrix L P.liftRow).apply W)) +
      ambientLoopFourier (L := L) (lam t) Γ e.1 e.2 Z -
        A.apply (directionFourier (backgroundProject (b t) (toCircle L (driftVariation (b t) y η)))) + K.apply W := by
    change (assembleRemainder L P).apply W = _
    rw [assembleRemainder_action P hB hMean]
    change meanProjection.apply (J + _ + _ + _ - _ + _) = _
    rw [meanProjection_add_apply,meanProjection_sub,meanProjection_add_apply,meanProjection_add_apply,
      meanProjection_add_apply,(hasMeanMode_iff _).1 hLocalMean,(hasMeanMode_iff _).1 hFieldMean,
      hTMean,hCons,hConsMean,hDrift,show P.coordinateRate = K from rfl,
      show P.loopCoordinates = A from rfl,hRate,(hasMeanMode_iff _).1 hDriftMean]
  have hAmbient := hY.fourier_split h.framed hX hne n
  have hSystem := chartSystem_apply_direction (δ := δ) (𝔠 := 𝔠) (t := t) b f g lam Q hw βw n
  dsimp only at hSystem hAmbient
  rw [← hW] at hSystem hRem
  have hQn := congrFun hQ n
  simp only [Pi.add_apply,Pi.sub_apply] at hQn
  rw [hD₀,hSystem,hQn,congrFun hLocalEq n,congrFun hOut n,hAmbient,
    show P.fieldRemainder = fieldRemainderBlock S NormalKernel.normalRemainder (u t) from rfl,hRem]
  simp only [r,c₀,binormalFactorAt,aZ,k,a₀,φ,βw,w,e,Γ,V,X]
  abel

end GPFilament.Coordinate
