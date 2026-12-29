/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalGeometry

/-! # The real cutoff used in the planar phase identity -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Metric Function
open scoped ContDiff Topology

namespace GPFilament.Regional

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

/-- The smooth extension of the radial cutoff to negative radii. -/
def discCut (B : FilamentData) (r : ℝ) : ℝ := if r < 0 then 0 else B.cut r

theorem discCut_eq {r : ℝ} (hr : 0 ≤ r) : discCut B r = B.cut r := ite_eq_right (not_lt.mpr hr)

theorem discCut_zero (H : IsStaticBackground w K B t) {r : ℝ} (hr : r ≤ B.r₁) :
    discCut B r = 0 := by
  by_cases hn : r < 0
  · exact ite_eq_left hn
  · rw [discCut_eq (le_of_not_gt hn),cut_zero H (le_of_not_gt hn) hr]

theorem discCut_one (H : IsStaticBackground w K B t) {r : ℝ} (hr : 2*B.r₁ ≤ r) :
    discCut B r = 1 := by
  rw [discCut_eq (by linarith [(scales H).2.2.1]),cut_one H hr]

theorem discCut_smooth (H : IsStaticBackground w K B t) : ContDiff ℝ ∞ (discCut B) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  by_cases hr : r < B.r₁
  · apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ ↦ (0:ℝ)) r).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with q hq
    exact discCut_zero H hq.le
  · have hr' : 0 < r := (scales H).2.2.1.trans_le (le_of_not_gt hr)
    apply (cut_smooth B).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr'] with q hq
    exact discCut_eq hq.le

theorem deriv_discCut_eq (H : IsStaticBackground w K B t) {r : ℝ} (hr : 0 ≤ r) :
    deriv (discCut B) r = deriv B.cut r := by
  rcases hr.eq_or_lt with rfl | hr
  · apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos (scales H).2.2.1) (scales H).2.2.1] with q hq
    rw [discCut_zero H hq.2.le]
    symm
    unfold FilamentData.cut
    apply Real.smoothTransition.zero_of_nonpos
    have hp := (scales H).2.2.1
    have hq' := (abs_lt.mpr hq).le
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    rw [sub_nonpos,div_le_iff₀ (sq_pos_of_pos hp),one_mul]
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) hq' 2
  · exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioi_mem_nhds hr] with q hq using discCut_eq hq.le)

theorem deriv_discCut_zero (H : IsStaticBackground w K B t) {r : ℝ} (hr : r < B.r₁) :
    deriv (discCut B) r = 0 := by
  have he : discCut B =ᶠ[𝓝 r] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hr] with q hq using discCut_zero H hq.le
  rw [he.deriv_eq,deriv_const]

theorem deriv_discCut_one (H : IsStaticBackground w K B t) {r : ℝ} (hr : 2*B.r₁ < r) :
    deriv (discCut B) r = 0 := by
  have he : discCut B =ᶠ[𝓝 r] fun _ ↦ 1 := by
    filter_upwards [Ioi_mem_nhds hr] with q hq using discCut_one H hq.le
  rw [he.deriv_eq,deriv_const]

theorem contDiff_slice_reduced (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) {h : EuclideanSpace ℝ (Fin 3) → ℂ} (hh : ContDiff ℝ ∞ h) (s : ℝ) :
    ContDiffOn ℝ ∞ (B.reduced t w h s) (ball 0 (radius B)) := by
  have hm : MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) (ball 0 (radius B)) (U B) :=
    fun _ hy ↦ ⟨mem_univ _,hy⟩
  have hs : ContDiff ℝ ∞ (Prod.mk s : ℝ² → ℝ × ℝ²) := contDiff_prodMk_right s
  change ContDiffOn ℝ ∞ ((fun p : ℝ × ℝ² ↦ B.reduced t w h p.1 p.2) ∘ Prod.mk s) _
  exact (reduced_smooth H hw hε hh).comp hs.contDiffOn hm

end GPFilament.Regional

end
