/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveBatch
public import GPFilament.Approximation.SeedCurveCancel
public import GPFilament.Approximation.TubeStepCoordinates
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Approximation.TubeStepResidual
import GPFilament.Approximation.InnerField

/-! # The slow seed residual for any matching ambient field -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open InnerField PhaseKernel ProfileUpdate TubeComparison TubeStep WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem physical_exponent_eq {w : ℝ → ℝ} {ε R : ℝ}
    (Φ : ℝ → ℝ × Unit → ℝ² → ℝ) (β : ℝ → ℝ × Unit → ℝ) :
    (fun v y ↦ innerExponent w ε R Φ β (enter v) y) =
      innerExponent w ε R (fun s t y ↦ Φ s (t,()) y) (fun s t ↦ β s (t,())) := rfl

theorem physical_exponent_apply {w : ℝ → ℝ} {ε R : ℝ}
    (Φ : ℝ → ℝ × Unit → ℝ² → ℝ) (β : ℝ → ℝ × Unit → ℝ) (v : ℝ × ℝ) (y : ℝ²) :
    innerExponent w ε R Φ β (enter v) y =
      innerExponent w ε R (fun s t z ↦ Φ s (t,()) z) (fun s t ↦ β s (t,())) v y := rfl

theorem physical_correction_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {ε R R₁ L : ℝ}
    (lam : ℝ × Unit → ℝ) (γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³) :
    (fun v y ↦ cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (enter v) y) =
      cutProfile R (innerCorrection hw L ε R₁ (fun t ↦ lam (t,()))
        (fun s t ↦ γ s (t,())) (fun s t ↦ e₁ s (t,())) (fun s t ↦ e₂ s (t,()))) := rfl

theorem physical_source {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T ε R G B : ℝ}
    (hT : 0 < T) {m : ℕ} (hs : IsStageScale G ε R (tubeTimes T))
    {F₀ : Family (ℝ × Unit)} (hP : EllipticBatch.PeriodicOn (tubeTimes T) (ball 0 R) L F₀)
    (hE : IsFieldSymbol w m B (-2) 0 (uSet (tubeTimes T)) R F₀) :
    let E (v : ℝ × ℝ) (y : ℝ²) := F₀ (enter v) y
    IsFieldSymbol w m B (-2) 0 (uSet (Icc 0 T)) R E ∧
      Smooth (Icc 0 T) (ball 0 R) E ∧ EllipticBatch.PeriodicOn (Icc 0 T) (ball 0 R) L E := by
  intro E
  let d : ProfileUpdate.Input := ⟨ℝ,Icc 0 T,G,ε,R,1,⟨0,0,0,0,0,0,0⟩,0,0,0,
    ⟨convex_Icc _ _,uniqueDiffOn_Icc hT,hs.scales⟩,zero_le_one⟩
  have H := enter_field hT hE
  exact ⟨H,EllipticBatch.smooth_full (d := d) (f := E) hw H,
    fun x hx ↦ hP (x := (enter x.1,x.2)) ⟨enter_maps T hx.1,hx.2⟩⟩

theorem physical_drift_periodic {w : ℝ → ℝ} {ε R T L : ℝ} (hR : 0 < R)
    {E : Family ℝ} (hPer : EllipticBatch.PeriodicOn (Icc 0 T) (ball 0 R) L E) :
    ∀ t ∈ Icc 0 T, Periodic (fun s ↦ cancelDrift w ε R (E (s,t))) L := by
  intro t ht s
  have H (i : Fin 2) : cutoffMoment w R (E (s+L,t)) i = cutoffMoment w R (E (s,t)) i :=
    cutoffMoment_congr hR (fun y hy ↦ hPer (x := ((s,t),y)) ⟨⟨mem_univ _,ht⟩,hy⟩) i
  change cancelDrift w ε R (E (s+L,t)) = cancelDrift w ε R (E (s,t))
  simp only [cancelDrift,H]

theorem physical_batch {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T ε R m₀ G : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hm₀ : 0 < m₀) {m J : ℕ} {M : ℕ → ℝ}
    {lam : ℝ × Unit → ℝ} {γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³}
    (hTube : IsTubeFamily L (m+3) M m₀ (tubeTimes T) lam γ e₁ e₂)
    (hR : ε * R ≤ m₀^2/(4*(m₀^2+|M 2|))) (hR₀ : 5 ≤ R)
    {op : TubeCoefficients (ℝ × Unit)} (hOp : IsCurveOperator ε 1 R T univ γ e₁ e₂ op)
    {κ Ξ : Family (ℝ × Unit)} (hBg : IsSmallBackground w m G ε (tubeTimes T) R κ Ξ)
    (hErr : IsFieldSymbol w m (G*ε^(J+1)) (J-3) (J-1) (uSet (tubeTimes T)) R
      (stageResidual w op (tubeTimes T) κ Ξ)) :
    let Γ (s t : ℝ) := γ s (t,())
    let E₁ (s t : ℝ) := e₁ s (t,())
    let E₂ (s t : ℝ) := e₂ s (t,())
    let Y (v : ℝ × ℝ) (y : ℝ²) := tubePoint (Γ · v.2) (E₁ · v.2) (E₂ · v.2) v.1 (ε • y)
    let κ' (v : ℝ × ℝ) (y : ℝ²) := κ (enter v) y
    let Ξ' (v : ℝ × ℝ) (y : ℝ²) := Ξ (enter v) y
    IsSmallBackground w m G ε (Icc 0 T) R κ' Ξ' ∧
      ∀ V : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T) →
        (∀ v ∈ uSet (Icc 0 T), ∀ y ∈ ball 0 R,
          V (Y v y) v.2 = Complex.exp (κ' v y)*innerFactor w (Ξ' v) y) →
        IsFieldSymbol w m (G*ε^(J+1)) (J-3) (J-1) (uSet (Icc 0 T)) R
          (fun v y ↦ gpResidual ε T V (Y v y) v.2 / Complex.exp (κ' v y + logPart w (Ξ' v) y)) := by
  intro Γ E₁ E₂ Y κ' Ξ'
  have hA : MapsTo addUnit (Icc 0 T) (tubeTimes T) := fun _ h ↦ ⟨h,mem_univ _⟩
  have hn : ‖addUnit‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖((x,()) : ℝ × Unit)‖ ≤ 1*‖x‖
    simp [Prod.norm_def]
  have hBg' := background_affine addUnit.toContinuousAffineMap hn hA (time_unique hT)
    (uniqueDiffOn_Icc hT) hBg
  refine ⟨hBg',?_⟩
  intro V hV he
  have hV' : ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 (1*T)) := by simpa only [one_mul] using hV
  have H := enter_field hT hErr
  refine field_congr H hR₀ (fun v hv y hy ↦ ?_)
  have hv' := enter_maps T hv
  have hAll (x : ℝ × (ℝ × Unit)) (hx : x ∈ uSet (tubeTimes T)) (z : ℝ²) (hz : z ∈ ball 0 R) :
      V (pulled ε γ e₁ e₂ (fun x _ ↦ x) x z) (1*x.2.1) =
        Complex.exp (κ x z)*innerFactor w (Ξ x) z := by
    have H := he (leave x) (leave_maps T hx) z hz
    obtain ⟨s,t,⟨⟩⟩ := x
    simpa only [leave_apply,enter_apply,one_mul,pulled,Y,Γ,E₁,E₂,κ',Ξ'] using H
  have hPhys := normalized_residual hw hL hm₀ (c := 1) zero_lt_one hT hε hTube hR
    hV' hBg.smooth (background_smooth hw hBg) hOp hAll hv' hy
  exact (by simpa only [one_mul,enter_apply,pulled,Y,Γ,E₁,E₂,κ',Ξ'] using hPhys.symm)

set_option maxHeartbeats 1500000 in
theorem finish_seed_tube {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T ε R m₀ G H D : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hm₀ : 0 < m₀) {m J p : ℕ} {M : ℕ → ℝ}
    {lam : ℝ × Unit → ℝ} {γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³}
    (hTube : IsTubeFamily L (m+3) M m₀ (tubeTimes T) lam γ e₁ e₂)
    (hR : ε * R ≤ m₀^2/(4*(m₀^2+|M 2|))) (hR₀ : 20 ≤ R)
    {op : TubeCoefficients (ℝ × Unit)} (hOp : IsCurveOperator ε 1 R T univ γ e₁ e₂ op)
    {κ Ξ : Family (ℝ × Unit)} (hH : IsStageScale H ε R (tubeTimes T))
    (hG : D*H^p ≤ G)
    (hBatch :
      IsStageScale H ε R (tubeTimes T) →
      ∃ Θ : Family (ℝ × Unit), (∀ v, Θ v 0 = 0) ∧ (∀ s t y, Θ (s+L,t) y = Θ (s,t) y) ∧
        (∀ v y, 15/32*R ≤ ‖y‖ → Θ v y = 0) ∧
        IsFieldSymbol w m (ε^2*(D*H^p)) 0 0 (uSet (tubeTimes T)) R Θ ∧
        IsSmallBackground w m (D*H^p) ε (tubeTimes T) R κ (Ξ+Θ) ∧
        IsFieldSymbol w m ((D*H^p)*ε^(J+1)) (J-3) (J-1) (uSet (tubeTimes T)) R
          (stageResidual w op (tubeTimes T) κ (Ξ+Θ))) :
    let Γ (s t : ℝ) := γ s (t,())
    let E₁ (s t : ℝ) := e₁ s (t,())
    let E₂ (s t : ℝ) := e₂ s (t,())
    let Y (v : ℝ × ℝ) (y : ℝ²) := tubePoint (Γ · v.2) (E₁ · v.2) (E₂ · v.2) v.1 (ε • y)
    let κ' (v : ℝ × ℝ) (y : ℝ²) := κ (enter v) y
    let Ξ' (v : ℝ × ℝ) (y : ℝ²) := Ξ (enter v) y
    ∃ Θ : Family ℝ,
      (∀ v, Θ v 0 = 0) ∧ (∀ s t y, Θ (s+L,t) y = Θ (s,t) y) ∧
      (∀ v y, 15/32*R ≤ ‖y‖ → Θ v y = 0) ∧
      IsFieldSymbol w m (ε^2*G) 0 0 (uSet (Icc 0 T)) R Θ ∧
      IsSmallBackground w m G ε (Icc 0 T) R κ' (Ξ'+Θ) ∧
      ∀ V : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T) →
        (∀ v ∈ uSet (Icc 0 T), ∀ y ∈ ball 0 R,
          V (Y v y) v.2 = Complex.exp (κ' v y)*innerFactor w ((Ξ'+Θ) v) y) →
        IsFieldSymbol w m (G*ε^(J+1)) (J-3) (J-1) (uSet (Icc 0 T)) R
          (fun v y ↦ gpResidual ε T V (Y v y) v.2 / Complex.exp (κ' v y + logPart w ((Ξ'+Θ) v) y)) := by
  intro Γ E₁ E₂ Y κ' Ξ'
  obtain ⟨Θ,hΘ₀,hΘP,hΘS,hΘB,hBg,hErr⟩ := hBatch hH
  let Θ' (v : ℝ × ℝ) (y : ℝ²) := Θ (enter v) y
  have hε := hH.scales.2.1
  have hΘB' := enter_field hT (field_mono hΘB le_rfl (mul_le_mul_of_nonneg_left hG (sq_nonneg _)))
  have hb := small_background_mono le_rfl hG hε.le hBg
  have hr := field_mono hErr le_rfl
    (mul_le_mul_of_nonneg_right hG (pow_nonneg hε.le (J+1)))
  refine ⟨Θ',fun v ↦ hΘ₀ _,fun s t y ↦ hΘP s (t,()) y,fun v y hy ↦ hΘS _ y hy,hΘB',?_⟩
  exact physical_batch hw hL hT hε hm₀ hTube hR (by linarith) hOp hb hr


end GPFilament.SeedCurve
