/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.ZeroMassive

/-! # Mode zero (M1) -/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology InnerProductSpace

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- M1. The zero-mode phase is a constant plus a part of order \(p\), and the
amplitude has the order of its own source. -/
theorem zero_green {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, IsModeSource p q A f → IsRegularMode w 0 1 f u u' →
      ∃ c : ℝ, ∀ r, 0 < r → |u r 0 - c| ≤ C * A * ((1 + r) ^ p * (1 + Real.log (1 + r)) ^ 2) ∧
        |u r 1| ≤ C * A * (1 + r) ^ q := by
  obtain ⟨B, _, hB⟩ := zero_phase_estimate (q := q) hw hp
  obtain ⟨D, _, hD⟩ := zero_massive_estimate hw q
  refine ⟨max B D, fun hf hu => ?_⟩
  obtain ⟨c, hc⟩ := hB hf hu
  have hA := hf.nonneg
  exact ⟨c, fun r hr => ⟨(hc r hr).trans (by gcongr; exact le_max_left _ _),
    (hD hf hu r hr).trans (by gcongr; exact le_max_right _ _)⟩⟩

end GPFilament
