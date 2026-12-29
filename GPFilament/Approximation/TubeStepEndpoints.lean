/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeStepPhase
public import GPFilament.Approximation.TubeStepResidual
public import GPFilament.Approximation.TubeStepSize
public import GPFilament.Approximation.InnerFieldMatching

/-! # Identifying the endpoint profiles of the moving tube with stage data -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TubeStep

open SymbolCalculus PhaseKernel ProfileUpdate TubeComparison WaveResidual InnerField

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × (ℝ × Unit)

def endTime (σ : ℝ) : ℝ →ᴬ[ℝ] CurveStep.Parameter :=
  (endpointParam (P := Unit) σ).comp addUnit.toContinuousAffineMap

theorem endTime_apply (σ t : ℝ) : endTime σ t = (t,(),σ) := rfl
theorem endTime_norm (σ : ℝ) : ‖(endTime σ).contLinear‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun t ↦ ?_
  change ‖(t,(),(0:ℝ))‖ ≤ 1*‖t‖
  simp [Prod.norm_def]

theorem endTime_maps {T A σ : ℝ} (hσ : σ ∈ Icc 0 A) :
    MapsTo (endTime σ) (Icc 0 T) (CurveStep.params T A) :=
  fun _ ht ↦ ⟨ht,mem_univ _,hσ⟩

theorem endpoint_exponent {w : ℝ → ℝ} {S : StageSetting} {L σ : ℝ} {b : ℝ → Background} {X : StageData}
    {γ e₁ e₂ : ℝ → CurveStep.Parameter → ℝ³}
    {Φ : ℝ → CurveStep.Parameter → ℝ² → ℝ} {β : ℝ → CurveStep.Parameter → ℝ}
    (hGeom : ∀ t ∈ Icc 0 S.T, ∀ s,
      (γ s (endTime σ t), e₁ s (endTime σ t), e₂ s (endTime σ t)) = stageGeometry L b S X s t) :
    ∀ v ∈ uSet (Icc 0 S.T), ∀ y,
      stageExponent w L b S X (fun s t ↦ Φ s (endTime σ t)) (fun s t ↦ β s (endTime σ t)) v y =
        innerExponent w S.ε S.R Φ β (TubeComparison.endpoint σ (enter v)) y +
          WaveResidual.pulled S.ε γ e₁ e₂
            (fun x p ↦ Complex.I*X.α x p.1-X.β x p.1) (TubeComparison.endpoint σ (enter v)) y := by
  intro v hv y
  have hγ : (γ · (endTime σ v.2)) = fun s ↦ (stageGeometry L b S X s v.2).1 :=
    funext fun s ↦ congrArg Prod.fst (hGeom v.2 hv.2 s)
  have he₁ : (e₁ · (endTime σ v.2)) = fun s ↦ (stageGeometry L b S X s v.2).2.1 :=
    funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.1) (hGeom v.2 hv.2 s)
  have he₂ : (e₂ · (endTime σ v.2)) = fun s ↦ (stageGeometry L b S X s v.2).2.2 :=
    funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.2) (hGeom v.2 hv.2 s)
  unfold stageExponent stagePoint WaveResidual.pulled
  rw [enter_apply,TubeComparison.endpoint_apply]
  change _ = _ + (Complex.I * X.α (tubePoint (γ · (endTime σ v.2)) (e₁ · (endTime σ v.2))
    (e₂ · (endTime σ v.2)) v.1 (S.ε • y)) v.2 - X.β (tubePoint (γ · (endTime σ v.2))
    (e₁ · (endTime σ v.2)) (e₂ · (endTime σ v.2)) v.1 (S.ε • y)) v.2)
  rw [hγ,he₁,he₂]
  rfl

theorem endpoint_correction {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : StageSetting} {L σ : ℝ}
    {b : ℝ → Background} {X : StageData} {lam : CurveStep.Parameter → ℝ}
    {γ e₁ e₂ : ℝ → CurveStep.Parameter → ℝ³}
    (hGeom : ∀ t ∈ Icc 0 S.T, lam (endTime σ t) = X.lam t ∧ ∀ s,
      (γ s (endTime σ t), e₁ s (endTime σ t), e₂ s (endTime σ t)) = stageGeometry L b S X s t) :
    ∀ v ∈ uSet (Icc 0 S.T), ∀ y,
      stageCorrection hw L b S X v y =
        cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) lam γ e₁ e₂)
          (TubeComparison.endpoint σ (enter v)) y + X.Θ v y := by
  intro v hv y
  have hγ : (γ · (endTime σ v.2)) = fun s ↦ (stageGeometry L b S X s v.2).1 :=
    funext fun s ↦ congrArg Prod.fst ((hGeom v.2 hv.2).2 s)
  have he₁ : (e₁ · (endTime σ v.2)) = fun s ↦ (stageGeometry L b S X s v.2).2.1 :=
    funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.1) ((hGeom v.2 hv.2).2 s)
  have he₂ : (e₂ · (endTime σ v.2)) = fun s ↦ (stageGeometry L b S X s v.2).2.2 :=
    funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.2) ((hGeom v.2 hv.2).2 s)
  unfold stageCorrection cutProfile innerCorrection frameDrift frameCurvature
  rw [enter_apply,TubeComparison.endpoint_apply]
  simp only [← endTime_apply σ v.2,hγ,he₁,he₂,(hGeom v.2 hv.2).1]

theorem exp_inner_congr {w : ℝ → ℝ} {ε R ρ : ℝ} {P : Type} {Φ Φ' : ℝ → P → ℝ² → ℝ}
    {β β' : ℝ → P → ℝ} {v : ℝ × P} {y : ℝ²} {j : ℤ}
    (hε : 0 < ε) (hy : ε*‖y‖ < ρ)
    (hβ : β' v.1 v.2 = β v.1 v.2+2*Real.pi*j)
    (hΦ : ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ → Φ' v.1 v.2 z = Φ v.1 v.2 z+2*Real.pi*j) :
    innerExponent w ε R Φ' β' v y = innerExponent w ε R Φ β v y + 2*Real.pi*Complex.I*j := by
  unfold innerExponent
  rw [hβ]
  by_cases h : y = 0
  · subst y
    have hzero : phaseCutoff (0 : ℝ²) = 0 := by
      unfold phaseCutoff
      apply Real.smoothTransition.zero_of_nonpos
      norm_num
    simp only [hzero,zero_mul,add_zero]
    push_cast
    ring
  · have H : 0 < ‖ε • y‖ := by rw [norm_smul,Real.norm_of_nonneg hε.le]; positivity [norm_pos_iff.mpr h]
    rw [hΦ _ H (by simpa [norm_smul,Real.norm_of_nonneg hε.le] using hy)]
    push_cast
    ring

theorem endpoint_point {S : StageSetting} {L σ : ℝ} {b : ℝ → Background} {X : StageData}
    {γ e₁ e₂ : ℝ → CurveStep.Parameter → ℝ³}
    (hGeom : ∀ t ∈ Icc 0 S.T, ∀ s,
      (γ s (endTime σ t), e₁ s (endTime σ t), e₂ s (endTime σ t)) = stageGeometry L b S X s t)
    {v : Q} (hv : v ∈ uSet (tubeTimes S.T)) (y : ℝ²) :
    WaveResidual.pulled S.ε (fun s t ↦ γ s (endpointParam σ t))
      (fun s t ↦ e₁ s (endpointParam σ t)) (fun s t ↦ e₂ s (endpointParam σ t))
      (fun x _ ↦ x) v y = stagePoint L b S X (leave v) y := by
  rcases v with ⟨s,t,u⟩
  cases u
  unfold WaveResidual.pulled stagePoint
  simp only [leave_apply]
  have H := hGeom t hv.2.1
  exact congrArg (fun z : ℝ → ℝ³ × ℝ³ × ℝ³ ↦
    tubePoint (fun u ↦ (z u).1) (fun u ↦ (z u).2.1) (fun u ↦ (z u).2.2) s (S.ε • y))
      (funext H)

set_option maxHeartbeats 1500000 in
theorem old_phase_shift {L m ρ A : ℝ} {M C₀ : ℕ → ℝ} {S : StageSetting}
    {b : ℝ → Background} {X : StageData} {lam : CurveStep.Parameter → ℝ}
    {γ e₁ e₂ : ℝ → CurveStep.Parameter → ℝ³}
    {Φ : ℝ → CurveStep.Parameter → ℝ² → ℝ} {β : ℝ → CurveStep.Parameter → ℝ}
    {Φold : ℝ → ℝ → ℝ² → ℝ} {βold : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hm : 0 < m) (hρ : 0 < ρ) (hT : 0 < S.T) (hA : 0 < A)
    (hTube : IsTubeFamily L 7 M m (CurveStep.params S.T A) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ (CurveStep.params S.T A) γ e₁ e₂ Φ β)
    (hΦB : IsPhaseBounded L ρ 0 (C₀ 0) (CurveStep.params S.T A) lam γ e₁ e₂ Φ β)
    (hPhaseOld : IsStagePhase L ρ b C₀ S 0 X Φold βold)
    (hGeom : ∀ t ∈ Icc 0 S.T, lam (endTime 0 t) = X.lam t ∧ ∀ s,
      (γ s (endTime 0 t), e₁ s (endTime 0 t), e₂ s (endTime 0 t)) = stageGeometry L b S X s t) :
    ∃ j : ℤ, ∀ s, ∀ v ∈ tubeTimes S.T,
      β s (endpointParam 0 v) = βold s v.1+2*Real.pi*j ∧
        ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ →
          Φ s (endpointParam 0 v) z = Φold s v.1 z+2*Real.pi*j := by
  let T := S.T
  have hσ₀ : (0:ℝ) ∈ Icc 0 A := ⟨le_rfl,hA.le⟩
  let lamE := lam ∘ endpointParam (P := Unit) 0
  let γE (s : ℝ) (v : ℝ × Unit) := γ s (endpointParam 0 v)
  let eE₁ (s : ℝ) (v : ℝ × Unit) := e₁ s (endpointParam 0 v)
  let eE₂ (s : ℝ) (v : ℝ × Unit) := e₂ s (endpointParam 0 v)
  have hOld := phase_affine ((ContinuousLinearMap.fst ℝ ℝ Unit).toContinuousAffineMap)
    (show ‖(ContinuousLinearMap.fst ℝ ℝ Unit).toContinuousAffineMap.contLinear‖ ≤ 1 from norm_fst_le _ _ _)
    (fun p (hp : p ∈ tubeTimes T) ↦ hp.1) (uniqueDiffOn_Icc hT) (time_unique hT)
    hPhaseOld.1 (hPhaseOld.2 0 (Nat.zero_le _))
  have hGeomEq : ∀ v ∈ tubeTimes T,
      lamE v = X.lam v.1 ∧ (γE · v) = (fun s ↦ (stageGeometry L b S X s v.1).1) ∧
      (eE₁ · v) = (fun s ↦ (stageGeometry L b S X s v.1).2.1) ∧
      (eE₂ · v) = (fun s ↦ (stageGeometry L b S X s v.1).2.2) := by
    rintro ⟨t,u⟩ ht
    cases u
    have H := hGeom t ht.1
    exact ⟨H.1,funext fun s ↦ congrArg Prod.fst (H.2 s),
      funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.1) (H.2 s),
      funext fun s ↦ congrArg (fun q : ℝ³ × ℝ³ × ℝ³ ↦ q.2.2) (H.2 s)⟩
  have hOld' := phase_congr hGeomEq hOld.1 hOld.2
  have hNew := phase_affine (endpointParam (P := Unit) 0) (endpointParam_norm 0)
    (fun v (hv : v ∈ tubeTimes T) ↦ show endpointParam 0 v ∈ CurveStep.params T A from ⟨hv.1,hv.2,hσ₀⟩)
    (CurveStep.params_unique hT hA) (time_unique hT) hΦ hΦB
  have hUniq := relative_phase_unique (P := ℝ × Unit) (n := 0) (n' := 0)
    (M := C₀ 0) (C := C₀ 0)
    (Φ := fun s v y ↦ Φold s v.1 y) (β := fun s v ↦ βold s v.1)
    (Φ' := fun s v y ↦ Φ s (endpointParam 0 v) y) (β' := fun s v ↦ β s (endpointParam 0 v))
    hL hm hρ
    ((convex_Icc 0 T).prod convex_univ) (show (tubeTimes T).Nonempty from ⟨(0,()),⟨le_rfl,hT.le⟩,mem_univ _⟩)
    (time_unique hT) (tube_endpoint hT hA hσ₀ hTube)
  exact (hUniq (by simpa [turnFrame] using hOld'.1) (by simpa [turnFrame] using hNew.1)
    (by simpa [turnFrame] using hOld'.2) (by simpa [turnFrame] using hNew.2)).2

set_option maxHeartbeats 1500000 in
theorem old_profile {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : StageSetting} {L ρ : ℝ}
    {b : ℝ → Background} {X : StageData} {lam : CurveStep.Parameter → ℝ}
    {γ e₁ e₂ : ℝ → CurveStep.Parameter → ℝ³}
    {Φ : ℝ → CurveStep.Parameter → ℝ² → ℝ} {β : ℝ → CurveStep.Parameter → ℝ}
    {Φold : ℝ → ℝ → ℝ² → ℝ} {βold : ℝ → ℝ → ℝ}
    (hε : 0 < S.ε) (hR : S.ε*S.R ≤ ρ)
    (hFieldOld : IsStageField hw L b S X Φold βold X.U)
    (hGeom : ∀ t ∈ Icc 0 S.T, lam (endTime 0 t) = X.lam t ∧ ∀ s,
      (γ s (endTime 0 t),e₁ s (endTime 0 t),e₂ s (endTime 0 t)) = stageGeometry L b S X s t)
    {j : ℤ} (hj : ∀ s, ∀ v ∈ tubeTimes S.T,
      β s (endpointParam 0 v) = βold s v.1+2*Real.pi*j ∧
        ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ →
          Φ s (endpointParam 0 v) z = Φold s v.1 z+2*Real.pi*j) :
    let κold (v : Q) (y : ℝ²) := innerExponent w S.ε S.R Φ β (endpoint 0 v) y +
      WaveResidual.pulled S.ε γ e₁ e₂ (fun x p ↦ Complex.I*X.α x p.1-X.β x p.1) (endpoint 0 v) y
    let Ξold (v : Q) (y : ℝ²) := cutProfile S.R (innerCorrection hw L S.ε (S.δ/S.ε) lam γ e₁ e₂)
      (endpoint 0 v) y + X.Θ (leave v) y
    (∀ v ∈ uSet (tubeTimes S.T), ∀ y ∈ ball 0 S.R,
      Complex.exp (κold v y + logPart w (Ξold v) y) =
        Complex.exp (stageExponent w L b S X Φold βold (leave v) y +
          logPart w (stageCorrection hw L b S X (leave v)) y)) ∧
    (∀ v ∈ uSet (tubeTimes S.T), ∀ y ∈ ball 0 S.R,
      X.U (stagePoint L b S X (leave v) y) (S.c*v.2.1) = Complex.exp (κold v y)*innerFactor w (Ξold v) y) := by
  intro κold Ξold
  have hPoint {v : Q} (hv : v ∈ uSet (tubeTimes S.T)) (y : ℝ²) :=
    endpoint_point (σ := 0) (fun t ht ↦ (hGeom t ht).2) hv y
  have hκ (v : Q) (hv : v ∈ uSet (tubeTimes S.T)) (y : ℝ²) (hy : y ∈ ball 0 S.R) :
      κold v y =
        stageExponent w L b S X Φold βold (leave v) y + 2*Real.pi*Complex.I*j := by
    have hεy : S.ε*‖y‖ < ρ :=
      (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hε).trans_le hR
    have H := exp_inner_congr (w := w) (R := S.R)
      (v := v) (Φ := fun s p z ↦ Φold s p.1 z) (Φ' := fun s p z ↦ Φ s (endpointParam 0 p) z)
      (β := fun s p ↦ βold s p.1) (β' := fun s p ↦ β s (endpointParam 0 p))
      hε hεy (hj v.1 v.2 hv.2).1 (hj v.1 v.2 hv.2).2
    change innerExponent w S.ε S.R Φ β (endpoint 0 v) y = _ at H
    change innerExponent w S.ε S.R Φ β (endpoint 0 v) y +
      (Complex.I*X.α _ v.2.1-X.β _ v.2.1) = _
    rw [H]
    have hPoint' := hPoint hv y
    change tubePoint (γ · (endpoint 0 v).2) (e₁ · (endpoint 0 v).2) (e₂ · (endpoint 0 v).2)
      (endpoint 0 v).1 (S.ε • y) = stagePoint L b S X (leave v) y at hPoint'
    rw [hPoint']
    have HInt : innerExponent w S.ε S.R (fun s p z ↦ Φold s p.1 z) (fun s p ↦ βold s p.1) v y =
        innerExponent w S.ε S.R Φold βold (leave v) y := rfl
    rw [HInt]
    unfold stageExponent
    rw [show (leave v).2 = v.2.1 from rfl]
    ring
  have hΞ (v : Q) (hv : v ∈ uSet (tubeTimes S.T)) :
      Ξold v = stageCorrection hw L b S X (leave v) := by
    rcases v with ⟨s,t,u⟩
    cases u
    exact funext fun y ↦ (endpoint_correction hw (L := L) (σ := 0) hGeom (v := (s,t))
      ⟨mem_univ _,hv.2.1⟩ y).symm
  have hjexp : Complex.exp (2*Real.pi*Complex.I*j) = 1 := by
    rw [show (2:ℂ)*Real.pi*Complex.I*j = j*(2*Real.pi*Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I j
  refine ⟨fun v hv y hy ↦ ?_,fun v hv y hy ↦ ?_⟩
  · rw [hκ v hv y hy,hΞ v hv,add_right_comm,Complex.exp_add,hjexp,mul_one]
  · rw [hκ v hv y hy,Complex.exp_add,hjexp,mul_one,hΞ v hv]
    exact hFieldOld (leave v) (leave_maps S.T hv) y hy

set_option maxHeartbeats 1200000 in
theorem endpoint_periodic {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L m ρ T A σ ε c R R₁ : ℝ} {n : ℕ} {M : ℕ → ℝ}
    {lam : CurveStep.Parameter → ℝ} {γ e₁ e₂ : ℝ → CurveStep.Parameter → ℝ³}
    {Φ : ℝ → CurveStep.Parameter → ℝ² → ℝ} {β : ℝ → CurveStep.Parameter → ℝ}
    {F : ℝ³ → CurveStep.Parameter → ℂ} {Θ : Family (ℝ × Unit)}
    (hε : 0 < ε) (hR : ε*R ≤ ρ) (hσ : σ ∈ Icc 0 A)
    (hTube : IsTubeFamily L n M m (CurveStep.params T A) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ (CurveStep.params T A) γ e₁ e₂ Φ β)
    (hΘ : ∀ s t y, Θ (s+L,t) y = Θ (s,t) y) :
    let E := endpointParam (P := Unit) σ
    let op := TubeOperator.coefficients ε c (TubeOperator.sample c (tubeTimes T)
      (fun s v ↦ γ s (E v)) (fun s v ↦ e₁ s (E v)) (fun s v ↦ e₂ s (E v)))
    IsStagePeriodic op (tubeTimes T) R L
      (fun v y ↦ innerExponent w ε R Φ β (endpoint σ v) y +
        WaveResidual.pulled ε γ e₁ e₂ F (endpoint σ v) y)
      (fun v y ↦ cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (endpoint σ v) y + Θ v y) := by
  intro E op s q hq y hy
  have hv : E q ∈ CurveStep.params T A := ⟨hq.1,hq.2,hσ⟩
  have hOpP : IsStagePeriodic op (tubeTimes T) R L 0 0 :=
    TubeOperator.coefficients_periodic (fun (v : ℝ × Unit) (hv : v ∈ tubeTimes T) ↦
      hTube.periodic (E v) ⟨hv.1,hv.2,hσ⟩)
  have hO := hOpP s q hq y hy
  obtain ⟨hk,hX⟩ := profiles_periodic (R₁ := R₁) hw hTube hΦ hε hR s hv hy
  obtain ⟨hγ,h₁,h₂⟩ := hTube.periodic _ hv
  have hTpt : tubePoint (γ · (E q)) (e₁ · (E q)) (e₂ · (E q)) (s+L) (ε • y) =
      tubePoint (γ · (E q)) (e₁ · (E q)) (e₂ · (E q)) s (ε • y) := by
    simp only [tubePoint,hγ s,h₁ s,h₂ s]
  refine ⟨hO.1,hO.2.1,hO.2.2.1,hO.2.2.2.1,⟨0,?_⟩,?_⟩
  · change innerExponent w ε R Φ β (s+L,E q) y +
      F (tubePoint (γ · (E q)) (e₁ · (E q)) (e₂ · (E q)) (s+L) (ε • y)) (E q) =
      innerExponent w ε R Φ β (s,E q) y +
      F (tubePoint (γ · (E q)) (e₁ · (E q)) (e₂ · (E q)) s (ε • y)) (E q) + 2*Real.pi*(0:ℤ)*Complex.I
    rw [hk,hTpt]
    simp
  · change cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s+L,E q) y + Θ (s+L,q) y =
      cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,E q) y + Θ (s,q) y
    rw [hX,hΘ]

end GPFilament.TubeStep
