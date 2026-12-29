/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveCancel
public import GPFilament.Approximation.SeedCurveDefect
import GPFilament.Approximation.ChartVelocityNormal

/-! # The prescribed normal velocity of the first corrected curve -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.SeedCurve

open CurveStep ModulationTime MotionTaylor PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

theorem unforced_defect_zero {L T ε R₁ : ℝ} [Fact (0 < L)]
    {w : ℝ → ℝ} {b : ℝ → Background} {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    {θ : ℝ → ℝ → ℝ}
    (hθ : ∀ t ∈ Icc 0 T, (b t).IsChartVariation L (fun s ↦ (u s t).1) (g · t) (fun _ ↦ 0) 0 (θ · t) ∧
      ∀ n s, let Γ := turnedGeometry L n b u g lam
        physicalDefect w L ε R₁ T n b u g lam (s,t) = -|Real.log ε| •
          normalComponents (fun x ↦ (Γ x t).2.1) (fun x ↦ (Γ x t).2.2) s
            ((b t).variation (fun _ ↦ 0) (θ · t) s))
    (huniq : ∀ θ' : ℝ → ℝ → ℝ,
      (∀ t ∈ Icc 0 T, (b t).IsChartVariation L (fun s ↦ (u s t).1) (g · t) (fun _ ↦ 0) 0 (θ' · t)) →
      ∀ t ∈ Icc 0 T, (θ · t) = (θ' · t)) :
    ∀ n, EqOn (physicalDefect w L ε R₁ T n b u g lam) 0 (Slab T) := by
  have zeroVar (t s : ℝ) : (b t).variation (fun _ ↦ 0) (fun _ ↦ 0) s = 0 := by
    simp [Background.variation]
  have hθ₀ (t : ℝ) (_ : t ∈ Icc 0 T) :
      (b t).IsChartVariation L (fun s ↦ (u s t).1) (g · t) (fun _ ↦ 0) 0 (fun _ ↦ 0) := by
    refine ⟨⟨contDiff_const,fun _ ↦ rfl⟩,by simp [circleMean],⟨0,fun s ↦ ?_⟩⟩
    rw [show (b t).variation (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 from funext (zeroVar t),
      deriv_const,inner_zero_right]
  intro n v hv
  have H := (hθ v.2 hv.2).2 n v.1
  rw [huniq 0 hθ₀ v.2 hv.2] at H
  simp only [Pi.zero_apply,zeroVar] at H
  exact H.trans (by ext j; fin_cases j <;> simp [normalComponents])

theorem first_normal_forcing {L T R 𝔞 δ c ε : ℝ} [Fact (0 < L)]
    {b : ℝ → Background} (hb : IsBackgroundPath L T R 𝔞 δ c b)
    {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    {n : ℤ} {k : ℕ} {M : ℕ → ℝ} {m₀ B : ℝ} {f : ℝ × ℝ → ℝ²}
    (hFrame : let Γ := turnedGeometry L n b u g lam
      IsTubeFamily L k M m₀ (Icc 0 T) lam (fun s t ↦ (Γ s t).1)
        (fun s t ↦ (Γ s t).2.1) (fun s t ↦ (Γ s t).2.2))
    (hY : let Γ := turnedGeometry L n b u g lam
      JetBound k (Slab T) (fun v ↦ (-|Real.log ε|⁻¹) •
        frameField (fun s ↦ (Γ s v.2).2.1) (fun s ↦ (Γ s v.2).2.2) (fun s ↦ f (s,v.2)) v.1) B) :
    let Γ := turnedGeometry L n b u g lam
    let γ (s t : ℝ) := (Γ s t).1
    let e₁ (s t : ℝ) := (Γ s t).2.1
    let e₂ (s t : ℝ) := (Γ s t).2.2
    let Y (s t : ℝ) := (-|Real.log ε|⁻¹) • frameField (e₁ · t) (e₂ · t) (fun s ↦ f (s,t)) s
    let F (s t : ℝ) := chartForcing L (lam t) (b t) (γ · t) (Y · t) s
    PeriodicFamily L (Icc 0 T) (uncurry Y) →
    (∀ t ∈ Icc 0 T, ∀ s, ⟪deriv (γ · t) s,Y s t⟫_ℝ = 0 ∧
      normalComponents (e₁ · t) (e₂ · t) s (Y s t) = -|Real.log ε|⁻¹ • f (s,t)) →
    PeriodicState L T F ∧
      (∀ t ∈ Icc 0 T, ∀ s, 0 < |Real.log ε| →
        -|Real.log ε| • normalComponents (e₁ · t) (e₂ · t) s
          (constantSpeedLift L (lam t) (γ · t) (Y · t) s) = f (s,t)) ∧
      ∃ θ : ℝ → ℝ → ℝ, ∀ t ∈ Icc 0 T, (b t).IsChartVariation L (fun s ↦ (u s t).1)
        (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) ∧
        ∀ s, (b t).variation (fun s ↦ (F s t).1) (θ · t) s = constantSpeedLift L (lam t) (γ · t) (Y · t) s := by
  intro Γ γ e₁ e₂ Y F hYp hN
  have hY₀ (t : ℝ) (ht : t ∈ Icc 0 T) : IsSmoothPeriodic L (Y · t) :=
    ⟨slice_smooth hY.smooth ht,hYp t ht⟩
  have hLift (t : ℝ) (ht : t ∈ Icc 0 T) :=
    chart_forcing_lift (hb.slice t ht).1 (hY₀ t ht) (hFrame.framed t ht)
      (hFrame.periodic t ht).1 (fun s ↦ (hN t ht s).1)
  refine ⟨fun t ht ↦ ⟨(hLift t ht).1.periodic,(hLift t ht).2.1⟩,?_ ,?_⟩
  · intro t ht s hlog
    rw [constantSpeedLift,normalComponents_add,ChartVelocityData.normal_tangent (hFrame.framed t ht),
      add_zero,(hN t ht s).2,smul_smul,neg_mul_neg,mul_inv_cancel₀ hlog.ne',one_smul]
  · exact ⟨fun s t ↦ ⟪constantSpeedLift L (lam t) (γ · t) (Y · t) s,deriv (b t).c s⟫_ℝ,
      fun t ht ↦ ⟨(hLift t ht).2.2.1,fun s ↦ congrFun (hLift t ht).2.2.2 s⟩⟩

end GPFilament.SeedCurve
