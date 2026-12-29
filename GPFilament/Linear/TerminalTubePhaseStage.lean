/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubePieces
public import GPFilament.Linear.TerminalTubePhaseBounds
public import GPFilament.Linear.TerminalTubeOuterJets
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.InnerFieldSmooth
import GPFilament.Phase.IntegratedRest

/-! # Phase estimates for the actual terminal-stage exponent -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1300000 in
set_option maxSynthPendingDepth 4 in
theorem slow_phase_stage_bounds {w : ℝ → ℝ} {L T₀ ϱ ρ₀ m₀ : ℝ} [Fact (0 < L)]
    {b : ℝ → Background} {S : StageSetting} {X : StageData}
    {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ} {M : ℕ → ℝ}
    (hm₀ : 0 < m₀) (hT₀ : 0 < T₀) (hT : 0 < S.T) (hc : 0 < S.c) (hcT : S.c*S.T = T₀)
    (hε : 0 < S.ε) (hε₁ : S.ε ≤ 1) (hϱ : 0 < ϱ) (hϱρ : ϱ ≤ ρ₀) (hρ₁ : ρ₀ ≤ 1)
    (hlog : 1 ≤ |Real.log S.ε|) (hRad : ϱ/S.ε ≤ S.R)
    (hF : IsTubeFamily L 5 M m₀ (Icc 0 S.T) X.lam
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2))
    (hPhase : IsRelativePhase L ρ₀ (Icc 0 S.T)
      (fun s t ↦ (stageGeometry L b S X s t).1)
      (fun s t ↦ (stageGeometry L b S X s t).2.1)
      (fun s t ↦ (stageGeometry L b S X s t).2.2) Φ βₐ)
    {m : ℕ} {C₀ : ℕ → ℝ} (hP : IsStagePhase L ρ₀ b C₀ S m X Φ βₐ)
    (hE : Smooth (Icc 0 S.T) (ball 0 S.R) (stageExponent w L b S X Φ βₐ))
    {B A : ℝ} (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hAxis : ∀ k q, k ≤ 3 → q ≤ 2 → 1 ≤ k+q → ∀ s t, t ∈ Icc 0 T₀ →
      |iteratedDerivWithin q (fun t ↦ iteratedDeriv k (fun s ↦ βₐ s (t/S.c)) s) (Icc 0 T₀) t| ≤ A)
    (hTail : ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T₀ → ∀ z : ℝ²,
      0 < ‖z‖ → ‖z‖ < ρ₀ →
      ‖tubeJet T₀ (fun s z t ↦ Φ s (t/S.c) z - βₐ s (t/S.c)) i k q s z t‖ ≤
        A*‖z‖^(1-i:ℝ)*(if i ≤ 1 then 1+|Real.log ‖z‖| else 1))
    (hCut : ∀ {T ρ ε M : ℝ} {f : (ℝ × ℝ) → ℝ² → ℝ}, 0 < T → 0 < ρ → ρ ≤ 1 →
      0 < ε → 1 ≤ |Real.log ε| → 0 ≤ M →
      ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}) →
      (∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ →
        ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s z t‖ ≤
          M*‖z‖^(1-i:ℝ)*(if i ≤ 1 then 1+|Real.log ‖z‖| else 1)) →
      let h (s : ℝ) (y : ℝ²) (t : ℝ) := phaseCutoff y * f (s,t) (ε • y)
      (∀ k q, k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², ε * ‖y‖ < ρ →
        ‖tubeJet T h 0 k q s y t‖ ≤ M) ∧
      (∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ²,
        ε * ‖y‖ < ρ → ‖y‖ ≤ 8 → ‖tubeJet T h i k q s y t‖ ≤ B*M*ε*|Real.log ε|) ∧
      ∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ²,
        ε * ‖y‖ < ρ → 4 ≤ ‖y‖ → ‖tubeJet T h i k q s y t‖ ≤ M*ε*
          (if i=1 then 1+|Real.log (ε*‖y‖)| else ‖y‖^(1-i:ℝ)))
    (hα : ContDiffOn ℝ ∞ (uncurry X.α) (univ ×ˢ Icc 0 S.T))
    (hOuter : ∀ i k q, i+k ≤ 3 → q ≤ 2 → 1 ≤ i+k+q → ∀ s t, t ∈ Icc 0 T₀ →
      ∀ y ∈ ball (0 : ℝ²) (ϱ/S.ε),
        ‖tubeJet T₀ (fun s y t ↦ X.α (stagePoint L b S X (s,t/S.c) y) (t/S.c)) i k q s y t‖ ≤
          S.ε^i * (if q ≤ 1 then 1 else S.ε^(-7/8:ℝ)/2))
    (hs : 2*B*A*S.ε*|Real.log S.ε| ≤ S.ε^(1/8:ℝ)/2) (hs' : 2*A ≤ S.ε^(-7/8:ℝ)/2) :
    let T := T₀
    let ε := S.ε
    let D := ball (0 : ℝ²) (ϱ/ε)
    let F (s : ℝ) (y : ℝ²) (t : ℝ) := (stageExponent w L b S X Φ βₐ (s,t/S.c) y).im
    (∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ D, ‖y‖ ≤ 8 →
      ‖tubeJet T F i k q s y t‖ ≤ if q ≤ 1 then (B*A+1)*ε*|Real.log ε| else ε^(1/8:ℝ)) ∧
    (∀ i k q, 1 ≤ i → i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ D, 4 ≤ ‖y‖ →
      ‖tubeJet T F i k q s y t‖ ≤ if q ≤ 1 then
        (A+1)*ε*(if i = 1 then 1+|Real.log (ε*‖y‖)| else ‖y‖^(1-i:ℝ)) else ε^(1/8:ℝ)) ∧
    ∀ k q, k ≤ 3 → q ≤ 2 → 1 ≤ k+q → ∀ s t, t ∈ Icc 0 T → ∀ y ∈ D,
      ‖tubeJet T F 0 k q s y t‖ ≤ if q ≤ 1 then 2*A+1 else ε^(-7/8:ℝ) := by
  intro T ε D F
  let v (p : ℝ × ℝ) (z : ℝ²) := Φ p.1 (p.2/S.c) z - βₐ p.1 (p.2/S.c)
  let a (s t : ℝ) := βₐ s (t/S.c)
  let f (p : ℝ × ℝ) (z : ℝ²) := phaseCutoff z * v p (ε • z)
  let g (p : ℝ × ℝ) (z : ℝ²) := X.α (stagePoint L b S X (p.1,p.2/S.c) z) (p.2/S.c)
  have hDρ (y : ℝ²) (hy : y ∈ D) : ε*‖y‖ < ρ₀ :=
    by simpa only [mul_comm] using ((lt_div_iff₀ hε).mp (mem_ball_zero_iff.mp hy)).trans_le hϱρ
  have hfR : D ⊆ ball 0 S.R := ball_subset_ball hRad
  have ha : ContDiffOn ℝ ∞ (uncurry a) (uSet (Icc 0 T)) :=
    ModulationTime.smooth_div hc hcT hPhase.smooth_axis
  have hΦ := InnerField.relative_phase_smooth (n := 0) hm₀ (convex_Icc 0 S.T)
    (uniqueDiffOn_Icc hT) (PhaseKernel.IsTubeFamily.of_le hF (by decide)) hPhase (hP.2 0 (Nat.zero_le _))
  let J (p : (ℝ × ℝ) × ℝ²) := ((p.1.1,p.1.2/S.c),p.2)
  have hJ : ContDiff ℝ ∞ J := by unfold J; fun_prop
  let V := uSet (Icc 0 T) ×ˢ {z : ℝ² | 0 < ‖z‖ ∧ ‖z‖ < ρ₀}
  have hv : ContDiffOn ℝ ∞ (uncurry v) V :=
    (hΦ.comp (s := V) hJ.contDiffOn
      (fun p hp ↦ ⟨⟨hp.1.1,ModulationTime.div_mem hc hcT hp.1.2⟩,hp.2⟩)).sub
        (ha.comp (s := V) contDiff_fst.contDiffOn (fun p hp ↦ hp.1))
  have hρ₀ := hϱ.trans_le hϱρ
  obtain ⟨h₀,h₁,h₂⟩ := hCut (f := v) hT₀ hρ₀ hρ₁ hε hlog hA hv hTail
  let U := uSet (Icc 0 T) ×ˢ D
  obtain ⟨_,_,hTube⟩ := tube_map_family (hϱρ.trans hρ₁) 5 M
  obtain ⟨hX,hm,_⟩ := hTube hT hF
  let J₁ (p : (ℝ × ℝ) × ℝ²) := ((p.1.1,p.1.2/S.c), ε • p.2)
  have hJ₁ : ContDiff ℝ ∞ J₁ := by unfold J₁; fun_prop
  have mapJ₁ : MapsTo J₁ U (uSet (Icc 0 S.T) ×ˢ ball (0 : ℝ²) ϱ) := by
    intro p hp
    refine ⟨⟨hp.1.1,ModulationTime.div_mem hc hcT hp.1.2⟩,mem_ball_zero_iff.mpr ?_⟩
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    simpa only [mul_comm] using (lt_div_iff₀ hε).mp (mem_ball_zero_iff.mp hp.2)
  have hg : ContDiffOn ℝ ∞ (uncurry g) U := by
    let γ (s t : ℝ) := (stageGeometry L b S X s t).1
    let e₁ (s t : ℝ) := (stageGeometry L b S X s t).2.1
    let e₂ (s t : ℝ) := (stageGeometry L b S X s t).2.2
    have H₀ : ContDiffOn ℝ ∞ (uncurry X.α ∘ spacetimeTube γ e₁ e₂)
        (uSet (Icc 0 S.T) ×ˢ ball (0 : ℝ²) ϱ) := hα.comp hX hm
    have H₁ := H₀.comp hJ₁.contDiffOn mapJ₁
    exact H₁.congr (fun _ _ ↦ rfl)
  have hSmooth : ContDiffOn ℝ ∞ (uncurry (fun p y ↦ F p.1 y p.2)) U :=
    (Complex.imCLM.contDiff.comp_contDiffOn hE).comp (s := U) hJ.contDiffOn
      (fun p hp ↦ ⟨⟨hp.1.1,ModulationTime.div_mem hc hcT hp.1.2⟩,hfR hp.2⟩)
  have ha' : ContDiffOn ℝ ∞ (uncurry (fun p (_ : ℝ²) ↦ a p.1 p.2)) U :=
    ha.comp (s := U) contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  have hf : ContDiffOn ℝ ∞ (uncurry f) U := by
    refine ((hSmooth.sub hg).sub ha').congr ?_
    intro z _
    change f z.1 z.2 = F z.1.1 z.2 z.1.2 - g z.1 z.2 - a z.1.1 z.1.2
    unfold F
    rw [stageExp_im]
    change f z.1 z.2 = (a z.1.1 z.1.2 + f z.1 z.2) + g z.1 z.2 - g z.1 z.2 - a z.1.1 z.1.2
    ring
  have H := phase_jet_bounds (D := D) (f := f) (g := g) hT₀ hρ₀ hρ₁ hε hε₁ hlog hA hB isOpen_ball hDρ ha hf hg
    hAxis (fun _ _ hk hq s t ht y hy ↦ h₀ _ _ hk hq s t ht y (hDρ y hy))
    (fun _ _ _ hi hik hq s t ht y hy ↦ h₁ _ _ _ hi hik hq s t ht y (hDρ y hy))
    (fun _ _ _ hi hik hq s t ht y hy ↦ h₂ _ _ _ hi hik hq s t ht y (hDρ y hy)) hOuter hs hs'
  have he : F = fun s y t ↦ (a s t+f (s,t) y)+g (s,t) y :=
    funext (fun s ↦ funext (fun y ↦ funext (fun t ↦ stageExp_im s (t/S.c) y)))
  rw [he]
  exact H

end GPFilament.TerminalTube
