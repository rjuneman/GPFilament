/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTube
public import GPFilament.Linear.TerminalOuter
public import GPFilament.Linear.GaugeField
public import GPFilament.Linear.LiftBackground
public import GPFilament.Linear.TerminalBackgroundRegular
import GPFilament.Linear.TerminalBackgroundMonotone
import GPFilament.Linear.TerminalBackgroundResidual
import GPFilament.Approximation.StageResidual
import GPFilament.Approximation.TubeStepStage
import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.TubeComparison

/-! # The lift background of the terminal approximation stage -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open TerminalBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
set_option maxSynthPendingDepth 12 in
/-- L6: the field of the last stage has the properties that §8 uses. The constants `𝒦`, `P` and the radius `d₁` are fixed before the number `K` of steps and all orders. -/
theorem terminal_background {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∀ C₀ : ℕ → ℝ, ∃ d₀ > 0, ∀ δ ∈ Ioc 0 d₀, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ (𝒦 : ℝ) (P : ℕ), ∃ d₁ > 0, ∃ K₀ : ℕ, ∀ d ∈ Ioc 0 d₁, ∀ K ≥ K₀, ∃ m : ℕ, ∀ (p : ℕ) (C : ℝ), ∃ ε₀ > 0,
      ∀ {S : StageSetting} {X : ℕ → StageData} {Θ₀ : ℝ × ℝ → ℝ² → ℂ},
        let G : ℝ := C * |Real.log S.ε| ^ p
        let A : ℕ → ℝ := fun k ↦ S.ε ^ ((k + 5) / 4 : ℝ)
        S.ε < ε₀ → S.ϱ = ϱ → S.δ = δ → IsStageSetting L T₀ r₀ ρ₁ N b m G S → (∀ k ≤ K, IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) → (X 0).α = 0 → (X 0).β = 0 →
        (∀ k < K, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b ∧
          IsSplitSymbol w m (G * S.ε * A k) S.ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ (X (k + 1)).Θ v y - (X k).Θ v y)) →
        (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ y, (X 0).Θ (s, τ) y = Θ₀ (s, S.c * τ) y) → IsFieldSymbol w m (S.ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ₀ →
        IsSlabBounded T₀ (X K).U → IsOuterRegular S.T (X K).α →
          ∃ (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), B.L = L ∧ B.T = T₀ ∧ B.ε = S.ε ∧ B.d = d ∧ (∀ x t, B.V x t = (X K).U (S.ε • x) t) ∧
            (∀ s t, (B.γ s t, B.e₁ s t, B.e₂ s t) = stageGeometry L b S (X K) s (t / S.c)) ∧ ∀ t ∈ Icc 0 T₀, IsLiftBackground w 𝒦 P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ 𝒦 := by
  obtain ⟨rT,hrT,hTube⟩ := terminal_tube hw hT₀ h𝔾 hb hc₀
  obtain ⟨rO,hrO,hOuter⟩ := terminal_outer hw hT₀ h𝔾 hb hc₀
  obtain ⟨rR,hrR,hResidual⟩ := stage_residual hw hT₀ h𝔾 hb hc₀
  obtain ⟨rS,hrS,hRegular⟩ := stage_regular hw hT₀ h𝔾 hb hc₀
  let r₁ := min (min rT rO) (min rR rS)
  refine ⟨r₁,lt_min (lt_min hrT hrO) (lt_min hrR hrS),?_⟩
  intro r₀ hr₀ N
  have hr₀T : r₀ ∈ Ioc 0 rT := ⟨hr₀.1,hr₀.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hr₀O : r₀ ∈ Ioc 0 rO := ⟨hr₀.1,hr₀.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hr₀R : r₀ ∈ Ioc 0 rR := ⟨hr₀.1,hr₀.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hr₀S : r₀ ∈ Ioc 0 rS := ⟨hr₀.1,hr₀.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨ρT,hρT,hTube⟩ := hTube r₀ hr₀T N
  obtain ⟨ρO,hρO,hOuter⟩ := hOuter r₀ hr₀O N
  refine ⟨min ρT ρO,lt_min hρT hρO,?_⟩
  intro ρ₀ hρ₀ C₀
  obtain ⟨dT,hdT,hTube⟩ := hTube ρ₀ ⟨hρ₀.1,hρ₀.2.trans (min_le_left _ _)⟩ C₀
  obtain ⟨dO,hdO,hOuter⟩ := hOuter ρ₀ ⟨hρ₀.1,hρ₀.2.trans (min_le_right _ _)⟩ C₀
  obtain ⟨dR,hdR,hResidual⟩ := hResidual r₀ hr₀R N ρ₀ hρ₀.1 C₀
  obtain ⟨dS,hdS,mS,hRegular⟩ := hRegular r₀ hr₀S N ρ₀ C₀
  let d₀ := min (min dT dO) (min dR dS)
  refine ⟨d₀,lt_min (lt_min hdT hdO) (lt_min hdR hdS),?_⟩
  intro δ hδ ϱ hϱ
  have hδT : δ ≤ dT := hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδO : δ ≤ dO := hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδR : δ ≤ dR := hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδSd : δ ≤ dS := hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱδ : ϱ ≤ δ := hϱ.2.trans (by linarith only [hδ.1])
  obtain ⟨KT,P,hTube⟩ := hTube δ ⟨hδ.1,hδT⟩ ϱ hϱ
  obtain ⟨KO,hOuter⟩ := hOuter δ ⟨hδ.1,hδO⟩ ϱ hϱ
  obtain ⟨mR,q,J,hResidual⟩ := hResidual ϱ ⟨hϱ.1,hϱδ.trans hδR⟩ 5
  let d₁ := ϱ/8
  have hd₁ : 0 < d₁ := div_pos hϱ.1 (by norm_num)
  let KTO := max 1 (max KT KO)
  have hKT : KT ≤ KTO := (le_max_left _ _).trans (le_max_right _ _)
  have hKO : KO ≤ KTO := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨KG,ηG,hηG,hGauge⟩ := gauge_field w hw KTO P hd₁
  let KTOG := max KTO KG
  have hKTO : KTO ≤ KTOG := le_max_left _ _
  have hKG : KG ≤ KTOG := le_max_right _ _
  obtain ⟨𝒦,hLift⟩ := lift_background w hw KTOG P hd₁
  refine ⟨𝒦,P,d₁,hd₁,87,?_⟩
  intro d hd K hK
  obtain ⟨ηL,hηL,hLift⟩ := hLift d hd
  obtain ⟨mT,hTube⟩ := hTube K
  obtain ⟨mO,hOuter⟩ := hOuter K
  let m := max (max mT mO) (max mR mS)
  have hmT : mT ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hmO : mO ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have hmR : mR ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmS : mS ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨m,?_⟩
  intro p C
  obtain ⟨ηT,hηT,hTube⟩ := hTube p C
  obtain ⟨ηO,hηO,hOuter⟩ := hOuter p C
  obtain ⟨ηR,hηR,hResGate⟩ := terminal_residual_gate hK J q C p
  let ε₀ := min (min ηT ηO) (min (min ηG ηL) ηR)
  refine ⟨ε₀,lt_min (lt_min hηT hηO) (lt_min (lt_min hηG hηL) hηR),?_⟩
  intro S X Θ₀ G A hε hϱS hδS hS hX hα₀ hβ₀ hStep hSeed hΘ₀ hU _hα
  have he := hS.scale.1
  have he₁ : S.ε ≤ 1 := hS.scale.2.1.trans (by norm_num)
  have hT := hS.scale.2.2.1
  have hεT := hε.trans_le ((min_le_left _ _).trans (min_le_left ηT ηO))
  have hεO := hε.trans_le ((min_le_left _ _).trans (min_le_right ηT ηO))
  have hεG := hε.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left ηG ηL)))
  have hεL := hε.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right ηG ηL)))
  have hεR := hε.trans_le ((min_le_right _ _).trans (min_le_right (min ηG ηL) ηR))
  have hA (k : ℕ) : 0 < A k := Real.rpow_pos_of_pos he _
  have hAmax : A K ≤ S.ε^(5/4:ℝ) := by
    have H : (5/4:ℝ) ≤ (K+5)/4 := by linarith [Nat.cast_nonneg (α := ℝ) K]
    exact Real.rpow_le_rpow_of_exponent_ge he he₁ H
  have hStep' (k : ℕ) (hk : k < K) :
      (X (k+1)).α = (X k).α + (X k).a ∧ (X (k+1)).β = (X k).β + (X k).b :=
    ⟨(hStep k hk).1,(hStep k hk).2.1⟩
  have hStage (n : ℕ) (hn : n ≤ m) (k : ℕ) (hk : k ≤ K) :=
    TubeStep.stage_mono (hX k hk) hn
  obtain ⟨Θ,v,μ,hTube⟩ := hTube hεT hϱS hδS (CurveStep.setting_mono hS hmT)
    (hStage mT hmT) hα₀ hβ₀
    (fun k hk ↦ ⟨(hStep' k hk).1,(hStep' k hk).2,split_order (hStep k hk).2.2 hmT⟩)
    hSeed (TubeComparison.field_mono hΘ₀ hmT le_rfl)
  have hOuter := hOuter hεO hϱS hδS (CurveStep.setting_mono hS hmO)
    (hStage mO hmO) hα₀ hβ₀ hStep' Θ v
  obtain ⟨hGate,hRes⟩ := hResGate he hεR he₁ hS.logs.1
  have hRS : IsSlabSobolev T₀ (gpResidual S.ε T₀ (X K).U) :=
    terminal_residual_sobolev hT hA (hStage mS hmS) hα₀ hβ₀ hStep'
      (fun hA hX ↦ hRegular (hϱS.symm ▸ hϱδ.trans hδSd) (hδS.symm ▸ hδSd) hA
        (CurveStep.setting_mono hS hmS) hX)
  have hSizes := hResidual hϱS (hδS.symm ▸ hδR) (hA K) hAmax
    (CurveStep.setting_mono hS hmR) hGate (hStage mR hmR K le_rfl)
  have hR := hRes hT₀ hU hRS (fun t ht ↦ (hSizes t ht).1)
  let γ (s t : ℝ) := (stageGeometry L b S (X K) s (t/S.c)).1
  let e₁ (s t : ℝ) := (stageGeometry L b S (X K) s (t/S.c)).2.1
  let e₂ (s t : ℝ) := (stageGeometry L b S (X K) s (t/S.c)).2.2
  let V (x : ℝ³) (t : ℝ) := (X K).U (S.ε • x) t
  let B₀ : FilamentData := ⟨L,T₀,S.ε,d₁,4,γ,e₁,e₂,Θ,v,V,0,0⟩
  have hV : IsSlabBounded T₀ V := (slab_scale he hT₀).2 hU
  obtain ⟨Y,θ,hG⟩ := hGauge (B := B₀) (μ := μ) rfl hεG hV (fun t ht ↦
    ⟨tube_mono (hTube 0 0 t ht) hKT,outer_mono (hOuter 0 0 t ht) hKO he.le⟩)
  let B : FilamentData := {B₀ with Y := Y, θ := θ}
  have hB (t : ℝ) (ht : t ∈ Icc 0 T₀) : IsTubeBackground w KTOG P B μ t ∧
      IsOuterBackground KTOG B t ∧ IsGaugeBackground KTOG B t ∧
      (∀ n ≤ 3, ∀ x, ‖iteratedFDerivWithin ℝ n (uncurry (rescaledResidual B.c B.T B.V))
         (univ ×ˢ Icc 0 B.T) (x,t)‖ ≤ B.ε^10) :=
    ⟨tube_mono (hTube Y θ t ht) (hKT.trans hKTO),
      outer_mono (hOuter Y θ t ht) (hKO.trans hKTO) he.le,
      gauge_mono (hG t ht) hKG he.le,hR t ht⟩
  refine ⟨{B with d := d}, μ, rfl,rfl,rfl,rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl,?_⟩
  exact hLift (B := B) (μ := μ) rfl hεL hV hB

end GPFilament
