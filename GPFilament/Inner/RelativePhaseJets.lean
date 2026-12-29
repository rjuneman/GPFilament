/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseFamily

/-! # Estimates for parameter derivatives at a fixed positive radius -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.RelativePhase

open PhaseKernel

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jet_fderiv {S : Set H} (hu : UniqueDiffOn ℝ S) {f : H → E} {N : ℕ} {C : ℝ}
    (h : JetBound (N+1) S f C) : JetBound N S (fderivWithin ℝ f S) C := by
  refine ⟨h.nonneg,h.smooth.fderivWithin hu (by simp),fun j hj p hp ↦ ?_⟩
  rw [norm_iteratedFDerivWithin_fderivWithin hu hp]
  exact h.bound (j+1) (by omega) p hp

theorem jet_neg {S : Set H} (hu : UniqueDiffOn ℝ S) {f : H → E} {N : ℕ} {C : ℝ}
    (h : JetBound N S f C) : JetBound N S (fun p ↦ -f p) C := by
  refine ⟨h.nonneg,h.smooth.neg,fun j hj p hp ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ j (-f) S p‖ ≤ _
  rw [iteratedFDerivWithin_neg_apply hu hp,norm_neg]
  exact h.bound j hj p hp

theorem jet_integral [CompleteSpace E] {S : Set H} (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S)
    {a b : ℝ} (hab : a < b) {F : H → ℝ → E} {N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ Icc a b))
    (hf : ∀ t ∈ Icc a b, JetBound N S (F · t) C) :
    JetBound N S (fun p ↦ ∫ t in a..b, F p t) ((b-a)*C) := by
  have hd : UniqueDiffOn ℝ (S ∩ univ) := by simpa only [inter_univ] using hu
  have H := interval_integral_contDiffOn hS isOpen_univ hd hab (F := F)
    (by simpa only [inter_univ] using hs)
  refine ⟨mul_nonneg (sub_nonneg.mpr hab.le) hC,by simpa only [inter_univ] using H,fun j hj p hp ↦ ?_⟩
  have he := interval_integral_iterated hS isOpen_univ hd hab (F := F) (n := j)
    (by simpa only [inter_univ] using hs.of_le (show (j:ℕ∞ω) ≤ ∞ by simp)) (x := p)
    (by simpa only [inter_univ] using hp)
  simp only [inter_univ] at he
  rw [he]
  rw [mul_comm (b-a) C,← abs_of_nonneg (sub_nonneg.mpr hab.le)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' := uIoc_subset_uIcc ht
  rw [uIcc_of_le hab.le] at ht'
  exact (hf t ht').bound j hj p hp

end GPFilament.RelativePhase

end
