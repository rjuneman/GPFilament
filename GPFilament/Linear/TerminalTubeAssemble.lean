/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubePieces
public import GPFilament.Linear.TerminalTubeStageTangent
import GPFilament.Approximation.ModulationTime

/-! # Assembling the terminal tube and its jet estimates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The quantitative estimates of the terminal field, in its unscaled
longitudinal coordinate and scaled normal coordinates. -/
structure TerminalJetBounds (w : ℝ → ℝ) (K : ℝ) (P : ℕ) (T ε ϱ : ℝ)
    (Θ : ℝ → ℝ² → ℝ → ℝ) (v μ : ℝ → ℝ² → ℝ → ℂ) : Prop where
  coreValue : ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T →
    ∀ y : ℝ², ‖y‖ ≤ 8 → ‖tubeJet T (fun s y t ↦ v s y t - GLSolvability.vortex w y) i k q s y t‖ ≤
      if q ≤ 1 then K*ε*|Real.log ε| else ε^(1/8:ℝ)
  corePhase : ∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T →
    ∀ y : ℝ², ‖y‖ ≤ 8 → ‖tubeJet T Θ i k q s y t‖ ≤
      if q ≤ 1 then K*ε*|Real.log ε| else ε^(1/8:ℝ)
  phaseJets : ∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T →
    ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < ϱ/ε →
    ‖tubeJet T Θ i k q s y t‖ ≤ if q ≤ 1 then K*ε*
      (if i=1 then 1+|Real.log (ε*‖y‖)| else ‖y‖^(1-i:ℝ)) else ε^(1/8:ℝ)
  phaseRate : ∀ k q, k ≤ 3 → q ≤ 2 → 1 ≤ k+q → ∀ s t, t ∈ Icc 0 T →
    ∀ y ∈ ball (0 : ℝ²) (ϱ/ε), ‖tubeJet T Θ 0 k q s y t‖ ≤ if q ≤ 1 then K else ε^(-7/8:ℝ)
  modulusJets : ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ²,
    4 ≤ ‖y‖ → ‖y‖ < ϱ/ε → ‖tubeJet T μ i k q s y t‖ ≤
    K*ε*(1+Real.log ‖y‖)^P*‖y‖^(-1-i:ℝ) + ε^(15/8:ℝ)*‖y‖^(-(i:ℝ)) +
        if q=0 then 0 else ε^(17/8-q:ℝ)*(‖y‖^(-2-i:ℝ)+(if i=0 then 1 else ε*‖y‖^(1-i:ℝ)))

theorem assemble_tube {w : ℝ → ℝ} (hw : IsVortexProfile w) {K L T₀ ϱ ρ₀ m₀ : ℝ}
    {P j : ℕ} {S : StageSetting} {b : ℝ → Background} {X : StageData} {M : ℕ → ℝ}
    {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ}
    (hL : 0 < L) (hT₀ : 0 < T₀) (hε : 0 < S.ε) (hc : 0 < S.c) (hcT : S.c*S.T = T₀)
    (hϱ : 0 < ϱ) (hϱS : S.ϱ = ϱ) (hϱρ : ϱ ≤ ρ₀) (hRad : ϱ/S.ε ≤ S.R) (hK : max L 4 ≤ K)
    (hF : IsTubeFamily L j M m₀ (Icc 0 S.T) X.lam
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2))
    (hTube : ∀ τ ∈ Icc 0 S.T, X.lam τ ∈ Icc K⁻¹ K ∧
      IsControlledTube K L (ϱ / S.ε) (X.lam τ / S.ε)
        (fun s ↦ S.ε⁻¹ • (stageGeometry L b S X s τ).1)
        (fun s ↦ (stageGeometry L b S X s τ).2.1)
        (fun s ↦ (stageGeometry L b S X s τ).2.2))
    (hU : ContDiffOn ℝ ∞ (uncurry X.U) (univ ×ˢ Icc 0 (S.c*S.T)))
    (hField : IsStageField hw L b S X Φ βₐ X.U)
    (hSupp : ∀ v y, 15/32*S.R ≤ ‖y‖ → X.Θ v y = 0)
    (hPhase : IsRelativePhase L ρ₀ (Icc 0 S.T)
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2) Φ βₐ)
    (hExp : Smooth (Icc 0 S.T) (ball 0 S.R) (stageExponent w L b S X Φ βₐ))
    (hΞ : Smooth (Icc 0 S.T) (ball 0 S.R) (stageCorrection hw L b S X)) :
    let E := slowTube hw L T₀ ϱ b S X Φ βₐ 0 0
    let μ := slowLog hw L b S X Φ βₐ
    (∀ f ∈ ({E.γ,E.e₁,E.e₂} : Set (ℝ → ℝ → ℝ³)), ∀ k ≤ 4, ∀ q ≤ 2, ∀ s t,
      t ∈ Icc 0 T₀ → ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 T₀) t‖ ≤ K) →
    (∀ s t, t ∈ Icc 0 T₀ → |⟪derivWithin (E.γ s) (Icc 0 T₀) t, deriv (E.γ · t) s⟫_ℝ| ≤
      K*|Real.log S.ε|⁻¹) →
    TerminalJetBounds w K P T₀ S.ε ϱ E.Θ E.v μ →
    ∀ (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) t, t ∈ Icc 0 T₀ →
      IsTubeBackground w K P (slowTube hw L T₀ ϱ b S X Φ βₐ Y θ) μ t := by
  intro E μ hCurve hTangent hJ Y θ t ht
  let B := slowTube hw L T₀ ϱ b S X Φ βₐ Y θ
  change IsTubeBackground w K P B μ t
  obtain ⟨hMoving,hSpeed⟩ := movingTube_of_stage (Φ := Φ) (βₐ := βₐ) (Y := Y) (θ := θ)
    hw hL hT₀ hϱ hε hc hcT hU hF hTube
  have hR : 8*B.d/B.ε = ϱ/S.ε := by
    change 8*(ϱ/8)/S.ε = _
    ring
  have hP (τ : ℝ) (hτ : τ ∈ Icc 0 S.T) (s : ℝ) (y : ℝ²) :
      stagePoint L b S X (s+L,τ) y = stagePoint L b S X (s,τ) y := by
    obtain ⟨h, h₁, h₂⟩ := hF.periodic τ hτ
    have h₀ : (stageGeometry L b S X (s+L) τ).1 = (stageGeometry L b S X s τ).1 := h s
    have h₃ : (stageGeometry L b S X (s+L) τ).2.1 = (stageGeometry L b S X s τ).2.1 := h₁ s
    have h₄ : (stageGeometry L b S X (s+L) τ).2.2 = (stageGeometry L b S X s τ).2.2 := h₂ s
    simp only [stagePoint,tubePoint,h₀,h₃,h₄]
  obtain ⟨hΘ,hv,hμ⟩ := slow_smooth hw hc hcT (X := X) (Φ := Φ) (βₐ := βₐ) hRad hExp hΞ Y θ
  have hLogDomain : ((univ : Set ℝ) ×ˢ {y : ℝ² | B.r₁/2 < ‖y‖ ∧ ‖y‖ < 8*B.d/B.ε}) ×ˢ Icc 0 T₀ ⊆
      ((univ : Set ℝ) ×ˢ ball (0 : ℝ²) (8*B.d/B.ε)) ×ˢ Icc 0 T₀ :=
    fun p hp ↦ ⟨⟨hp.1.1,mem_ball_zero_iff.mpr hp.1.2.2⟩,hp.2⟩
  refine ⟨hMoving,⟨(le_max_left _ _).trans hK,by change (1:ℝ) ≤ 4; norm_num,(le_max_right _ _).trans hK,ht⟩,
    hSpeed t ht, ?_,fun s ↦ hTangent s t ht, ⟨hΘ,hv,hμ.mono hLogDomain⟩,
    tube_factorization hw hε hc hcT hϱS hϱ hField hSupp Y θ,
    slow_phase_periodic hw hε hc hcT hϱρ hPhase hP Y θ, ?_,?_,?_,?_⟩
  · intro f hf k hk q hq s
    exact hCurve f hf k hk q hq s t ht
  · intro i k q hik hq s y hy
    have hy' : ‖y‖ ≤ 8 := (mem_closedBall_zero_iff.mp hy).trans_eq (by change 2*(4:ℝ) = 8; norm_num)
    refine max_le (hJ.coreValue i k q hik hq s t ht y hy') ?_
    by_cases hi : i = 0
    · rw [ite_eq_left hi]
      by_cases hq₁ : q ≤ 1
      · rw [ite_eq_left hq₁]
        exact mul_nonneg (mul_nonneg (by linarith [(le_max_right L 4).trans hK]) hε.le) (abs_nonneg _)
      · rw [ite_eq_right hq₁]
        exact Real.rpow_nonneg hε.le _
    · rw [ite_eq_right hi]
      exact hJ.corePhase i k q (by omega) hik hq s t ht y hy'
  · intro i k q hi hik hq s y hy hr
    rw [hR] at hr
    exact hJ.phaseJets i k q hi hik hq s t ht y hy hr
  · intro k q hk hq hn s y hy
    rw [hR] at hy
    exact hJ.phaseRate k q hk hq hn s t ht y hy
  · intro i k q hik hq s y hy hr
    rw [hR] at hr
    exact hJ.modulusJets i k q hik hq s t ht y hy hr

end GPFilament.TerminalTube
