/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurvePhysical

public import GPFilament.Approximation.SeedCurveBatch
public import GPFilament.Approximation.SeedCurveCancel
public import GPFilament.Approximation.TubeStepCoordinates
import GPFilament.Approximation.TubeStepPhase
import GPFilament.Approximation.TubeStepResidual
import GPFilament.Approximation.InnerField

/-! # The normalized residual of the glued carrier -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open SeedCurve InnerField PhaseKernel ProfileUpdate TubeComparison TubeStep WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem normalized_carrier {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T ε R m₀ G B a b : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hm₀ : 0 < m₀) {m : ℕ} {M : ℕ → ℝ}
    {lam : ℝ × Unit → ℝ} {γ e₁ e₂ : ℝ → ℝ × Unit → ℝ³}
    (hTube : IsTubeFamily L (m+3) M m₀ (tubeTimes T) lam γ e₁ e₂)
    (hR : ε * R ≤ m₀^2/(4*(m₀^2+|M 2|))) (hR₀ : 5 ≤ R)
    {op : TubeCoefficients (ℝ × Unit)} (hOp : IsCurveOperator ε 1 R T univ γ e₁ e₂ op)
    {κ Ξ : Family (ℝ × Unit)} (hBg : IsSmallBackground w m G ε (tubeTimes T) R κ Ξ)
    (hErr : IsFieldSymbol w m B a b (uSet (tubeTimes T)) R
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
        IsFieldSymbol w m B a b (uSet (Icc 0 T)) R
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

end GPFilament.FirstApproximation
