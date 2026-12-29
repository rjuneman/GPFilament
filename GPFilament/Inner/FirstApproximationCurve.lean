/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveFirst
public import GPFilament.Approximation.SeedCurveDefect
import GPFilament.Approximation.ChartVelocity
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.CurveStepRotation
import GPFilament.Approximation.ChartVelocityNormal
public import GPFilament.Curve.Area
import GPFilament.Curve.CurveExistenceVelocity

/-! # The unforced chart curve and conservation of its vector area -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.FirstApproximation

open SeedCurve MotionTaylor PhaseKernel ChartVelocityData ModulationTime ChartForcing CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

theorem unforced_curve {L R ρ ρ₁ : ℝ} [Fact (0 < L)] (hR : 0 < R)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, ∀ {w : ℝ → ℝ} {T 𝔞 ε R₁ : ℝ} {b : ℝ → Background}
        {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < ε → ε < 1 →
      IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (coreConstant w R₁) b →
      ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T) →
      IsGraphFamily L r (Icc 0 T) u → IsChartFamily L ρ₁ (Icc 0 T) b u g lam →
      (∀ s, ∀ t ∈ Icc 0 T, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w R₁) T 𝔾 b u g lam 0 s t = 0) →
      IsConstantSpeedFamily L T (fun s t ↦ (chartGeometry L b u g lam s t).1) ∧
        ∀ n, EqOn (physicalDefect w L ε R₁ T n b u g lam) 0 (univ ×ˢ Icc 0 T) := by
  obtain ⟨rV,hrV,_,hVelocity⟩ := chart_velocity h𝔾
  obtain ⟨rU,hrU,_,hUnique⟩ := slow_variation_unique h𝔾 hR
  refine ⟨min rV rU,lt_min hrV hrU,?_⟩
  intro w T 𝔞 ε R₁ b u g lam hT hε hε₁ hb hu hG hC hDef
  obtain ⟨hSpeed,_,_,θ,hθ⟩ := hVelocity (w := w) (R₁ := R₁) (T' := T) (α := 0)
    hT hε hε₁ zero_lt_one (one_mul T) hb hu (graph_small_mono hG (min_le_left _ _))
    (by simpa only [one_mul] using hC) contDiffOn_const
  have hb' : (fun t : ℝ ↦ b (1*t)) = b := by simp
  rw [hb'] at hSpeed hθ
  refine ⟨hSpeed,unforced_defect_zero (θ := θ) (fun t ht ↦ ?_) (fun θ' hθ' ↦ ?_)⟩
  · obtain ⟨hθ',hEq⟩ := hθ t ht
    simp only [one_mul,hDef _ t ht,Prod.fst_zero,Prod.snd_zero] at hθ'
    refine ⟨hθ',fun n s ↦ ?_⟩
    let G := chartGeometry L b u g lam
    let γ := fun s ↦ (G s t).1
    let e₁ := fun s ↦ (G s t).2.1.1
    let e₂ := fun s ↦ (G s t).2.1.2
    have hz : normalComponents e₁ e₂ s 0 = 0 := by
      ext i
      fin_cases i <;> simp [normalComponents]
    have he := hEq s
    simp only [one_mul,hDef _ t ht,Pi.zero_apply,Prod.fst_zero,inv_one,one_smul] at he
    change curveDefect w L (lam t) ε R₁ γ e₁ e₂
        (fun s ↦ derivWithin (fun t ↦ (G s t).1) (Icc 0 T) t) s =
      -(2 : ℝ) • normalComponents e₁ e₂ s (gradient (fun _ : ℝ³ ↦ 0) (γ s)) -
        |Real.log ε| • normalComponents e₁ e₂ s ((b t).variation (fun _ ↦ 0) (θ · t) s) at he
    rw [show gradient (fun _ : ℝ³ ↦ (0 : ℝ)) (γ s) = 0 from gradient_const _ _,
      hz,smul_zero,zero_sub] at he
    change curveDefect w L (lam t) ε R₁ γ (turnFrame L n e₁ e₂).1 (turnFrame L n e₁ e₂).2
      (fun s ↦ derivWithin (fun t ↦ (G s t).1) (Icc 0 T) t) s = _
    simp only [curveDefect_turn,he,neg_smul,map_neg,map_smul]
    rw [show (fun x ↦ (turnedGeometry L n b u g lam x t).2.1) = (turnFrame L n e₁ e₂).1 from rfl,
      show (fun x ↦ (turnedGeometry L n b u g lam x t).2.2) = (turnFrame L n e₁ e₂).2 from rfl,
      normalComponents_turn]
  · have hθ₀ (t : ℝ) (ht : t ∈ Icc 0 T) :
        (b t).IsChartVariation L (fun s ↦ (u s t).1) (g · t) (fun _ ↦ 0) 0 (θ · t) := by
      simpa only [one_mul,hDef _ t ht,Prod.fst_zero,Prod.snd_zero] using (hθ t ht).1
    exact hUnique (F := 0) hb.slice (graph_small_mono hG (min_le_right _ _)) hu hC
      contDiffOn_const hθ₀ hθ'

theorem area_of_zero_defect {L T δ ε : ℝ} [Fact (0 < L)] (hT : 0 < T)
    (hε : 0 < ε) (hε₁ : ε < 1) {w : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    (hγ : IsConstantSpeedFamily L T γ)
    (hf : ∀ t ∈ Icc 0 T, IsFramedCurve (speed γ t) (γ · t) (e₁ · t) (e₂ · t))
    (hDef : ∀ t ∈ Icc 0 T, ∀ s,
      curveDefect w L (speed γ t) ε (δ / ε) (γ · t) (e₁ · t) (e₂ · t)
        (fun q ↦ derivWithin (γ q) (Icc 0 T) t) s = 0) :
    ∀ t ∈ Icc 0 T, vectorArea L (γ · t) = vectorArea L (γ · 0) := by
  have hL : 0 < L := Fact.out
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun t ↦ vectorArea L (γ · t)) 0 (Icc 0 T) t := by
    have H := hasDerivWithinAt_vectorArea hT hγ.embedded.smooth hγ.embedded.periodic ht
    convert H using 1
    symm
    calc
      _ = ∫ s in (0:ℝ)..L, Field.cross (correctedVelocity L δ ε w γ s t) (deriv (γ · t) s) := by
        apply intervalIntegral.integral_congr
        intro s _
        let X := fun q ↦ derivWithin (γ q) (Icc 0 T) t
        let W := fun q ↦ correctedVelocity L δ ε w γ q t
        let V := X s - constantSpeedLift L (speed γ t) (γ · t) W s
        have hVel : (fun q ↦ loopVelocity L |Real.log ε|⁻¹ (coreConstant w (δ / ε))
            (speed γ t) (γ · t) q +
              normalGradient (speed γ t) (γ · t) (fun x ↦ 2*|Real.log ε|⁻¹*(0 : ℝ³ → ℝ) x) q) = W := by
          funext q
          rw [show (fun x ↦ 2*|Real.log ε|⁻¹*(0 : ℝ³ → ℝ) x) = (fun _ ↦ 0) by ext; simp]
          simp [normalGradient,W,CurveExistence.corrected_eq_loopVelocity hγ ht q]
        have he := defect_of_motion hL hε hε₁ (hf t ht) (R₁ := δ / ε) w 0
          contDiff_const s X V (by rw [hVel]; exact (add_sub_cancel _ _).symm)
        have hzero : normalComponents (e₁ · t) (e₂ · t) s 0 = 0 := by
          ext i
          fin_cases i <;> simp [normalComponents]
        rw [hDef t ht s,show gradient (0 : ℝ³ → ℝ) (γ s t) = 0 from gradient_const _ _,
          hzero,smul_zero,zero_sub] at he
        have hn : normalComponents (e₁ · t) (e₂ · t) s V = 0 :=
          (smul_eq_zero.mp (neg_eq_zero.mp he.symm)).resolve_left
            (abs_ne_zero.mpr (Real.log_neg hε hε₁).ne)
        have hn₁ := congrArg (fun z : ℝ² ↦ z 0) hn
        have hn₂ := congrArg (fun z : ℝ² ↦ z 1) hn
        change ⟪V,e₁ s t⟫_ℝ = 0 at hn₁
        change ⟪V,e₂ s t⟫_ℝ = 0 at hn₂
        have hV : V = ⟪V,framedTangent (speed γ t) (γ · t) s⟫_ℝ •
            framedTangent (speed γ t) (γ · t) s := by
          simpa only [hn₁,hn₂,zero_smul,add_zero] using ((hf t ht).expand s V).symm
        have hX : X s = constantSpeedLift L (speed γ t) (γ · t) W s + V :=
          (add_sub_cancel _ _).symm
        change Field.cross (X s) (deriv (γ · t) s) = Field.cross (W s) (deriv (γ · t) s)
        rw [hX,hV,constantSpeedLift,framedTangent,smul_smul]
        simp only [map_add,add_apply,map_smul,smul_apply,Field.cross_self,smul_zero,add_zero]
      _ = 0 := integral_correctedVelocity_cross hL δ ε w hγ ht
  apply eq_of_derivWithin_eq (fun t ht ↦ (hd t ht).differentiableWithinAt) (differentiableOn_const _)
  · intro t ht
    rw [(hd t (Ico_subset_Icc_self ht)).derivWithin (uniqueDiffOn_Icc hT _ (Ico_subset_Icc_self ht)),
      derivWithin_fun_const]
  · rfl

end GPFilament.FirstApproximation
