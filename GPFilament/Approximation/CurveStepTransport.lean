/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepFamily

/-! # The stage geometry and defect in the turned chart -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionTaylor PhaseKernel RelativePhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Geometry" => ℝ³ × (ℝ³ × ℝ³) × ℝ

def turnGeometry (L : ℝ) (n : ℤ) (Γ : ℝ → Parameter → Geometry) (s : ℝ) (v : Parameter) :
    ℝ³ × ℝ³ × ℝ³ :=
  let e := turnFrame L n (fun u ↦ (Γ u v).2.1.1) (fun u ↦ (Γ u v).2.1.2)
  ((Γ s v).1,e.1 s,e.2 s)

theorem turned_endpoint {L σ : ℝ} {b : ℝ → Background} {S : StageSetting} {X : StageData}
    {Γ : ℝ → Parameter → Geometry} (t : ℝ)
    (h : ∀ s, Γ s (endpoint σ t) = chartGeometry L (fun u ↦ b (S.c*u)) X.z X.g X.lam s t) :
    ∀ s, turnGeometry L S.n Γ s (endpoint σ t) = stageGeometry L b S X s t := by
  intro s
  unfold turnGeometry stageGeometry turnedGeometry
  simp only [h]

def jointDefect (w : ℝ → ℝ) (L A : ℝ) (S : StageSetting)
    (Γ : ℝ → Parameter → Geometry) (ls : Parameter → ℝ) (s : ℝ) (v : Parameter) : ℝ² :=
  let f := turnGeometry L S.n Γ
  curveDefect w L (ls v) S.ε (S.δ/S.ε) (fun u ↦ (f u v).1)
    (fun u ↦ (f u v).2.1) (fun u ↦ (f u v).2.2)
    (fun u ↦ timeRate S.T A S.c (fun u v ↦ (f u v).1) u v) s

theorem jointDefect_endpoint {w : ℝ → ℝ} {L A σ : ℝ} {b : ℝ → Background}
    {S : StageSetting} {X : StageData} {Γ : ℝ → Parameter → Geometry} {ls : Parameter → ℝ}
    (hT : 0 < S.T) (hA : 0 < A) (hσ : σ ∈ Icc 0 A)
    (hγ : ContDiffOn ℝ ∞ (uncurry fun s v ↦ (Γ s v).1) (Domain (params S.T A)))
    (h : ∀ t ∈ Icc 0 S.T, ls (endpoint σ t) = X.lam t ∧
      ∀ s, Γ s (endpoint σ t) = chartGeometry L (fun u ↦ b (S.c*u)) X.z X.g X.lam s t)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    jointDefect w L A S Γ ls s (endpoint σ t) =
      normalTurn (turnFrequency L S.n*s) (stageDefect w L b S X s t) := by
  let G := chartGeometry L (fun u ↦ b (S.c*u)) X.z X.g X.lam
  have hD (u : ℝ) : timeRate S.T A S.c (fun u v ↦ (Γ u v).1) u (endpoint σ t) =
      S.c⁻¹ • derivWithin (fun v ↦ (G u v).1) (Icc 0 S.T) t := by
    unfold timeRate
    rw [timeDirection_eq hT hA (smooth_param_slice hγ u) (endpoint_mem hσ ht)]
    congr 1
    exact derivWithin_congr (fun t ht ↦ congrArg Prod.fst ((h t ht).2 u))
      (congrArg Prod.fst ((h t ht).2 u))
  unfold jointDefect turnGeometry stageDefect
  simp only [(h t ht).1,hD,(h t ht).2,curveDefect_turn,G]

theorem turned_defect_change {w : ℝ → ℝ} {L A : ℝ} {b : ℝ → Background}
    {S : StageSetting} {X X' : StageData} {Γ : ℝ → Parameter → Geometry} {ls : Parameter → ℝ}
    (hT : 0 < S.T) (hA : 0 < A)
    (hγ : ContDiffOn ℝ ∞ (uncurry fun s v ↦ (Γ s v).1) (Domain (params S.T A)))
    (h₀ : ∀ t ∈ Icc 0 S.T, ls (endpoint 0 t) = X.lam t ∧
      ∀ s, Γ s (endpoint 0 t) = chartGeometry L (fun u ↦ b (S.c*u)) X.z X.g X.lam s t)
    (h₁ : ∀ t ∈ Icc 0 S.T, ls (endpoint A t) = X'.lam t ∧
      ∀ s, Γ s (endpoint A t) = chartGeometry L (fun u ↦ b (S.c*u)) X'.z X'.g X'.lam s t)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 S.T) :
    let F := turnGeometry L S.n Γ
    jointDefect w L A S Γ ls s (endpoint A t) - jointDefect w L A S Γ ls s (endpoint 0 t) +
      (2:ℝ) • normalComponents (fun u ↦ (F u (endpoint 0 t)).2.1)
        (fun u ↦ (F u (endpoint 0 t)).2.2) s (gradient (X.a · t) (F s (endpoint 0 t)).1) =
      normalTurn (turnFrequency L S.n*s) (defectChange w L b S X X' s t) := by
  intro F
  rw [jointDefect_endpoint hT hA ⟨hA.le,le_rfl⟩ hγ h₁ s ht,
    jointDefect_endpoint hT hA ⟨le_rfl,hA.le⟩ hγ h₀ s ht]
  simp only [F,turnGeometry,(h₀ t ht).2,normalComponents_turn,defectChange,map_add,map_sub,map_smul]

end GPFilament.CurveStep
