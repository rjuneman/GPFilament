/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageData
public import GPFilament.Conclusion.Construction

/-! # The terminal data of a stage in physical time -/

@[expose] public noncomputable section

namespace GPFilament

/-- The objects of section 9 for a stage, in the time `t`: the field, the curve with its turned frame, and the phase at the curve, which is the axis phase plus the outer phase. -/
def stageTerminal (L : ℝ) (b : ℝ → Background) (S : StageSetting) (X : StageData) (βₐ : ℝ → ℝ → ℝ) : TerminalStage where
  U := X.U
  Γ := fun s t ↦ (stageGeometry L b S X s (t / S.c)).1
  e₁ := fun s t ↦ (stageGeometry L b S X s (t / S.c)).2.1
  e₂ := fun s t ↦ (stageGeometry L b S X s (t / S.c)).2.2
  β := fun s t ↦ βₐ s (t / S.c) + X.α (stageGeometry L b S X s (t / S.c)).1 (t / S.c)

end GPFilament
