/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.CoreConstant
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The uniform bound for the core constant down to unit radius -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped Interval

namespace GPFilament.Approximation

theorem core_constant_from_one {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ R ≥ 1, |coreConstant w R| ≤ C := by
  obtain ⟨B,hB⟩ := coreConstant_bounded hw
  have hi := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_coreIntegrand hw (R := 2) (by norm_num)) (a := 0)
    (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 2)
  have hi' : ContinuousOn (fun R ↦ ∫ r in (0:ℝ)..R, coreIntegrand w r) (Icc 1 2) :=
    hi.mono (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]; exact Icc_subset_Icc_left (by norm_num))
  have hw' : ContinuousOn w (Icc 1 2) :=
    hw.contDiffOn_infty.continuousOn.mono (fun R hR ↦ zero_lt_one.trans_le hR.1)
  have hc : ContinuousOn (fun R ↦ |coreConstant w R|) (Icc 1 2) := by
    apply ContinuousOn.abs
    unfold coreConstant
    exact (hi'.div (hw'.pow 2) (fun R hR ↦ pow_ne_zero _ (hw.pos (zero_lt_one.trans_le hR.1)).ne')).sub
      continuousOn_const
  obtain ⟨R,hR,hMax⟩ := isCompact_Icc.exists_isMaxOn (⟨1,by norm_num⟩ : (Icc (1:ℝ) 2).Nonempty) hc
  refine ⟨max B |coreConstant w R|,fun r hr ↦ ?_⟩
  rcases le_total 2 r with h | h
  · exact (hB r h).trans (le_max_left _ _)
  · exact (hMax ⟨hr,h⟩).trans (le_max_right _ _)

end GPFilament.Approximation
