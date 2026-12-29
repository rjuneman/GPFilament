/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Flow
import GPFilament.Geometry.FrameConstruction

/-!
# Periodic oriented normal frames (node G1)

Every smooth family of embedded closed curves has a smooth oriented normal frame that is periodic along the curve,
also where the curvature vanishes.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Node G1.** A smooth family of embedded closed curves has an oriented normal frame. -/
theorem periodic_frame {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (h : IsEmbeddedFamily L T γ) : ∃ e₁ e₂, IsOrientedNormalFrame L T γ e₁ e₂ := by
  obtain ⟨e₁, e₂, he⟩ := h.toTimeFirst.exists_isNormalFrame hL hT
  refine ⟨fun s t ↦ e₁ t s, fun s t ↦ e₂ t s,
    ⟨contDiffOn_time_last he.contDiffOn_fst, contDiffOn_time_last he.contDiffOn_snd⟩,
    fun t ht ↦ ⟨he.periodic_fst t ht, he.periodic_snd t ht⟩, fun t ht s ↦ ?_, he.cross_eq⟩
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [he.norm_fst t ht s, he.norm_snd t ht s, he.inner_eq_zero t ht s,
      real_inner_comm (e₁ t s) (e₂ t s)]

end GPFilament

end
