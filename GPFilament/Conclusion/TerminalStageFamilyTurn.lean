/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.TerminalStageFamilyChart
public import GPFilament.Approximation.StageResidualFamilyTurn
public import GPFilament.Approximation.StageResidualGeometry
public import GPFilament.Approximation.CurveStepFamilyRotation
import GPFilament.Approximation.CurveStepBase

/-! # Joint geometry of the turned stage chart -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalStageFamily

open PhaseKernel CurveStep RelativePhase
open StageResidualFamily (stage_turn_frequency_bound)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem stage_turned_chart_geometry {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∃ m₀ > 0, ∀ N : ℕ → ℝ, ∃ M : ℕ → ℝ, (∀ j, 0 ≤ M j) ∧
      ∀ {V : Set P} {S : SettingFamily P} {X : StageFamily P} {G A r₀ ρ₀ : ℝ}
      {C₀ : ℕ → ℝ} {m n : ℕ} {hw : IsVortexProfile w},
      IsOpen V → Convex ℝ V → V.Nonempty → r₀ ≤ r → 0 < ρ₀ → 7 ≤ n → n+10 ≤ m →
      IsSettingFamily V L T₀ r₀ ρ₁ N b m G S →
      IsStageFamily hw V L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
      let K := Icc 0 S.T ×ˢ V
      let F := familyGeometry L b S X
      let γ (s : ℝ) (q : ℝ × P) := (F s q).1
      let e₁ (s : ℝ) (q : ℝ × P) := (F s q).2.1
      let e₂ (s : ℝ) (q : ℝ × P) := (F s q).2.2
      IsTubeFamily L n M m₀ K X.lam γ e₁ e₂ := by
  obtain ⟨r,hr,m₀,hm₀,hChart⟩ := stage_chart_geometry (P := P) hT₀ h𝔾 hb hc₀
  obtain ⟨r',hr',m₀',hm₀',hGeo⟩ := StageResidual.geometry hT₀ h𝔾 hb hc₀
  refine ⟨min r r',lt_min hr hr',m₀,hm₀,?_⟩
  intro N
  obtain ⟨M,hM,H⟩ := hChart N
  obtain ⟨M',hM',H'⟩ := hGeo N
  let D := max 1 (M 1 + M' 1)
  let W := turnedBounds D M
  refine ⟨W,(fun j ↦ (hM j).trans (le_max_left _ _)),?_⟩
  intro V S X G A r₀ ρ₀ C₀ m n hw ho hv hne hr₀ hρ₀ hn hm hS hX K F γ e₁ e₂
  obtain ⟨p,hp⟩ := hne
  have hs := hS.member p hp
  have hT : 0 < S.T := hs.scale.2.2.1
  have hK : UniqueDiffOn ℝ K := (uniqueDiffOn_Icc hT).prod ho.uniqueDiffOn
  have hp₀ : (0,p) ∈ K := ⟨⟨le_rfl,hT.le⟩,hp⟩
  have hTube := H ho hv ⟨p,hp⟩ (hr₀.trans (min_le_left _ _)) hm hS hX.toIsFamilyBase
  have hXs := hX.member p hp
  obtain ⟨Φ,βₐ,hPhase,_⟩ := hXs.tube
  have hGeo := H' (C₀ := C₀) (n := n) (hr₀.trans (min_le_right _ _)) hρ₀ hn
    (setting_mono hs hm) (base_mono hXs.toIsStageBase hm)
    ⟨hPhase.1,fun j hj ↦ hPhase.2 j (hj.trans hm)⟩
  have hFreq := stage_turn_frequency_bound hp₀ (show (0:ℝ) ∈ Icc 0 S.T from hp₀.1)
    (uniqueDiffOn_Icc hT) hK (IsTubeFamily.of_le hTube (by omega : 1 ≤ n))
    (finite_family_mono hGeo.2.1.fst (by omega : 1 ≤ n) (fun _ _ ↦ le_rfl)) (by
      funext s
      rfl)
  have hD : 1 ≤ D := le_max_left _ _
  have hnD := hFreq.trans (le_max_right 1 _)
  exact turn_tube_family (Fact.out : 0 < L) hD hnD hK hTube

end GPFilament.TerminalStageFamily

end
