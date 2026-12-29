/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualLocal
public import GPFilament.Approximation.StageResidualBackground
public import GPFilament.Approximation.StageFamily
import GPFilament.Approximation.CurveStepBase
import GPFilament.Approximation.CycleWaveBounds

/-! # Uniform scalar stage consequences used by the family estimates -/

@[expose] public noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace GPFilament.StageResidualFamily

open PhaseKernel CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem scalar_stage_data {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ,
      ∃ d > 0, ∃ M ≥ 0, ∃ B ≥ 1, ∃ j : ℕ,
      ∀ {S : StageSetting} {X : StageData} {G A r₀ : ℝ} {m : ℕ},
      r₀ ≤ r → S.δ ≤ d → 17 ≤ m →
      IsStageSetting L T₀ r₀ ρ₁ N b m G S →
      IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
      IsStageScale G S.ε S.R (Icc 0 S.T) →
      M*(S.ε^(5/4:ℝ)*G) ≤ S.ϱ/32 → S.ε*(B*G^j) ≤ 1 →
      let Γ (s t : ℝ) := (chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
      let γ (s τ : ℝ) := (stageGeometry L b S X s τ).1
      (∀ s τ, τ ∈ Icc 0 S.T → ‖γ s τ-Γ s (S.c*τ)‖ ≤ S.ϱ/32) ∧
      (∀ s τ, τ ∈ Icc 0 S.T → ‖Γ s (S.c*τ)‖ ≤ M) ∧
      (∀ x t, t ∈ Icc 0 (S.c*S.T) →
        ‖X.U x t‖ ≤ 2*Real.exp 2 ∧
          (‖X.U x t‖^2 < (w 2*Real.exp (-2))^2 → X.χ x t = 1)) := by
  have hL : 0 < L := Fact.out
  obtain ⟨r,hr,m₀,hm₀,hGeom⟩ := StageResidual.geometry hT₀ h𝔾 hb hc₀
  refine ⟨r,hr,?_⟩
  intro N ρ₀ hρ C₀
  obtain ⟨M,hM,hG⟩ := hGeom N
  obtain ⟨r',hr',hRadius⟩ := TubeCutoff.uniform_radius (P := ℝ) hL hm₀ M
  obtain ⟨B,hB,j,hBg⟩ := StageResidual.stage_background (L := L) hw hm₀ M C₀ ρ₀ 0
  let d := min r' (min (1/2) ρ₀)
  refine ⟨d,lt_min hr' (lt_min (by norm_num) hρ),M 0,hM 0,B,hB,j,?_⟩
  intro S X G A r₀ m hr₀ hd hm hS hX hs hClose hGate Γ γ
  have hT := hS.scale.2.2.1
  have hcT := hS.scale.2.2.2.1
  have hϱ := hS.scale.2.2.2.2.1
  have hδ := hS.scale.2.2.2.2.2
  obtain ⟨hc,_,he,_,_,_,_,_,_,_⟩ := curve_scales hS
  have hdρ : S.δ ≤ min 1 ρ₀ := le_min (hd.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))))
    (hd.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Φ,βₐ,hPhase,hField,hχ,_⟩ := hX.tube
  have hPhase₁ : IsStagePhase L ρ₀ b C₀ S 17 X Φ βₐ :=
    ⟨hPhase.1,fun k hk ↦ hPhase.2 k (hk.trans hm)⟩
  obtain ⟨hΓ,hTube,_,hNear⟩ := hG (n := 7) hr₀ hρ le_rfl (setting_mono hS hm)
    (base_mono hX.toIsStageBase hm) hPhase₁
  obtain ⟨hOut,_,B₀,B₁,_,_,_,_,hB₁,_,hβ,_⟩ := hX.wave
  have hβs := CycleWave.slab_mono hβ (by omega : 2 ≤ m) hB₁
  have hBg' := hBg hT (hS.scale.2.1.trans (by norm_num)) hS.logs.2.1 hϱ hδ hdρ hs hGate
    (IsTubeFamily.of_le hTube (by omega : 0+5 ≤ 7))
    (show IsStagePhase L ρ₀ b C₀ S (0+5) X Φ βₐ from
      ⟨hPhase.1,fun k hk ↦ hPhase.2 k (by omega)⟩) hX.outer.1.1 hX.outer.1.2
    (fun k hk hk' ↦ hX.outer.2 k hk (by omega)) hβs
    (TubeComparison.field_mono hX.correction.2.2.2 (by omega) le_rfl)
  have heR : S.ε*S.R = 5*S.ϱ/4 := by unfold StageSetting.R; field_simp [he.ne']
  have hR : S.ε*S.R ∈ Ioc 0 r' := ⟨by rw [heR]; positivity,heR ▸ hδ.trans (hd.trans (min_le_left _ _))⟩
  have hNear' s τ hτ := (hNear s τ hτ).trans hClose
  have hB₁' : S.ε^2*G ≤ 1 := by
    calc
      _ = S.ε*(S.ε*G) := by ring
      _ ≤ S.ε*1 := mul_le_mul_of_nonneg_left hs.scales.2.2.1 he.le
      _ ≤ 1 := by linarith [hS.scale.2.1]
  refine ⟨hNear',?_,?_⟩
  · intro s τ hτ
    simpa only [norm_iteratedFDerivWithin_zero,uncurry] using
      hΓ.curve.bound 0 (Nat.zero_le _) (s,S.c*τ) ⟨mem_univ _,hcT ▸ FarResidual.mul_mem hc hτ⟩
  · have hBG : 0 ≤ S.ε*(B*G^j) := by positivity [zero_le_one.trans hB,zero_le_one.trans hS.logs.1]
    exact StageResidual.stage_values hw hL he hc hϱ hBG hGate hB₁'
      (CycleWave.slab_mono hβs (by omega : 0 ≤ 2) le_rfl)
      (IsTubeFamily.of_le hTube (by omega : 2 ≤ 7))
      (fun τ hτ ↦ hRadius (by omega) (uniqueDiffOn_Icc hT) hTube τ hτ _ hR)
      hNear' hOut hField hχ hBg'

end GPFilament.StageResidualFamily

end
