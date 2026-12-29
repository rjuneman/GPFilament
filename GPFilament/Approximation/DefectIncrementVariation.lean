/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionData
import GPFilament.Approximation.MotionTaylorState
import GPFilament.Curve.CoordinateFamilyVariation
import GPFilament.Curve.ChartPrimitive

/-! # Chart variations of the old defect and its increment -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.DefectIncrement

open Coordinate FieldRecovery FieldChart MotionTaylor

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem variation_sub (b : Background) (y₁ y₀ : ℝ → ℝ²) (θ₁ θ₀ : ℝ → ℝ) :
    b.variation (y₁-y₀) (θ₁-θ₀) = b.variation y₁ θ₁-b.variation y₀ θ₀ := by
  funext s
  simp only [Background.variation,Pi.sub_apply,PiLp.sub_apply,sub_smul]
  abel

theorem chart_variation_sub {L 𝔞 β₁ β₀ : ℝ} [Fact (0 < L)] {b : Background}
    (hb : b.IsSmooth L 𝔞) {f y₁ y₀ : ℝ → ℝ²} {g θ₁ θ₀ : ℝ → ℝ}
    (hy₁ : ContDiff ℝ ∞ y₁) (hy₀ : ContDiff ℝ ∞ y₀)
    (h₁ : b.IsChartVariation L f g y₁ β₁ θ₁) (h₀ : b.IsChartVariation L f g y₀ β₀ θ₀) :
    b.IsChartVariation L f g (y₁-y₀) (β₁-β₀) (θ₁-θ₀) := by
  obtain ⟨hs₁,hm₁,m₁,he₁⟩ := h₁
  obtain ⟨hs₀,hm₀,m₀,he₀⟩ := h₀
  have smooth_var {y : ℝ → ℝ²} {θ : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hθ : ContDiff ℝ ∞ θ) :
      ContDiff ℝ ∞ (b.variation y θ) := by
    have hc := hb.loop.framed.smooth.deriv' (n := ∞)
    have hProj (i : Fin 2) : ContDiff ℝ ∞ (fun s ↦ y s i) :=
      (EuclideanSpace.proj i (𝕜 := ℝ)).contDiff.comp hy
    exact ((hθ.smul hc).add ((hProj 0).smul hb.loop.framed.smooth_fst)).add
      ((hProj 1).smul hb.loop.framed.smooth_snd)
  refine ⟨⟨hs₁.smooth.sub hs₀.smooth,hs₁.periodic.sub hs₀.periodic⟩,?_,m₁-m₀,fun s ↦ ?_⟩
  · exact (ChartPrimitive.mean_sub hs₁.smooth.continuous hs₀.smooth.continuous).trans
      (congrArg₂ (· - ·) hm₁ hm₀)
  · rw [variation_sub,deriv_sub ((smooth_var hy₁ hs₁.smooth).differentiable (by simp) s)
      ((smooth_var hy₀ hs₀.smooth).differentiable (by simp) s),inner_sub_right,he₁,he₀]

theorem exists_chart_variations {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set (Path L InputJet)}
    {𝔾 : Path L InputJet → Path L (ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾)
    (hR : 0 < R) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {K : Set ℝ} {a δ 𝔠 : ℝ} {b : ℝ → Background}
      {z F : ℝ → ℝ → ℝ² × ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ},
      (∀ t ∈ K, (b t).IsSmooth L a ∧ (b t).IsBounded L R δ 𝔠) → IsGraphFamily L r K z →
      ContDiffOn ℝ ∞ (uncurry z) (univ ×ˢ K) → IsChartFamily L ρ₁ K b z g lam →
      ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ K) → (∀ t ∈ K, Periodic (F · t) L) →
      ∃ θ : ℝ → ℝ → ℝ, ∀ t ∈ K,
        (b t).IsChartVariation L (fun s ↦ (z s t).1) (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) := by
  obtain ⟨r₀,_,σ,hσ,K₀,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨r,hr,hrρ,_,hrec⟩ := Coordinate.exists_recoveredGraph S h𝔾 hR hσ
  refine ⟨r,hr,hrρ,?_⟩
  intro K a δ 𝔠 b z F g lam hb hGraph hz hc hF hPer
  refine ⟨fun s t ↦ affineTangentVariation S
    (input L (b t) (fun s ↦ (z s t).1) (z 0 t).2 δ 𝔠)
    (fun s ↦ (F s t).1) (F 0 t).2 s,fun t ht ↦ ?_⟩
  have hsmall := state_small hz (fun t ht ↦ (hGraph t ht).2.2) 1 (by norm_num) ht
  have hsmall₁ (s : ℝ) (i : ℕ) (hi : i ≤ 3) : ‖iteratedDeriv i (fun s ↦ (z s t).1) s‖ < r := by
    simpa only [one_smul] using hsmall.1 s i hi
  have hsmall₂ : |(z 0 t).2| < r := by simpa only [one_mul] using hsmall.2
  have hFsp : IsSmoothPeriodic L (fun s ↦ (F s t).1) :=
    ⟨contDiff_fst.comp (slice_smooth hF ht),fun s ↦ congrArg Prod.fst (hPer t ht s)⟩
  have hzsp : IsSmoothPeriodic L (fun s ↦ (z s t).1) := ⟨(hc t ht).graph_smooth.1,(hc t ht).graph_smooth.2⟩
  have hbg := hb t ht
  have hrbase := hrec hbg.1 hbg.2 (hc t ht) hsmall₁ hsmall₂
  obtain ⟨d,hd,hpath⟩ := exists_affineChart (βy := (F 0 t).2) S h𝔾 hrρ hrec
    hbg.1 hbg.2 hzsp hFsp hsmall₁ hsmall₂
  exact affineChartVariation S hd hbg.1 hzsp hFsp hrbase
    (fun τ hτ ↦ ⟨(hpath τ hτ).2.2.1,(hpath τ hτ).2.2.2.2.2⟩)

end GPFilament.DefectIncrement
