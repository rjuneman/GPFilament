/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalGeometry

/-! # The spatial cutoff and the derivatives of the normal radius -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def aSpace (B : FilamentData) (t : ℝ) (x : ℝ³) : ℝ := B.cut (B.dist t x)

theorem aSpace_off (H : IsStaticBackground w K B t) {x : ℝ³} (hx : 2*B.r₁ < B.dist t x) :
    aSpace B t =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [(isOpen_lt continuous_const (continuous_axisDist (B.curve t))).mem_nhds hx] with y hy
  exact cut_one H hy.le

theorem aSpace_tsupport (H : IsStaticBackground w K B t) :
    tsupport (aSpace B t) ⊆ {x | B.r₁ ≤ B.dist t x} := by
  apply closure_minimal _ (isClosed_le continuous_const (continuous_axisDist (B.curve t)))
  intro x hx
  by_contra hn
  exact hx (cut_zero H infDist_nonneg (le_of_not_ge hn))

theorem aSpace_smooth (H : IsStaticBackground w K B t) : ContDiff ℝ ∞ (aSpace B t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : B.dist t x < radius B
  · obtain ⟨s,_,y,hy,rfl⟩ := exists_coords H hx
    obtain ⟨I,hI,hI₀,he⟩ := tubePoint_local_inverse H.tube s hy
    have hi : ∀ᶠ z in 𝓝 (B.point t s y), ‖(I z).2‖ < radius B := by
      exact hI.continuousAt.snd.norm (Iio_mem_nhds (by simpa only [hI₀] using hy))
    apply (((cut_norm_smooth B).comp_contDiffAt _ hI.snd).congr_of_eventuallyEq _)
    filter_upwards [hi,he] with z hz hz'
    change B.cut (B.dist t z) = B.cut ‖(I z).2‖
    congr 1
    exact (congrArg (B.dist t) hz').symm.trans (dist_point H _ hz)
  · have hx' : radius B ≤ B.dist t x := le_of_not_gt hx
    rw [(scales H).2.2.2.2.1] at hx'
    have hh : 2*B.r₁ < B.dist t x := by
      linarith only [hx',(scales H).2.2.1,(scales H).2.2.2.2.2]
    exact (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq (aSpace_off H hh)

theorem aSpace_bounded (H : IsStaticBackground w K B t) : IsBoundedSmooth (aSpace B t) := by
  let a := aSpace B t
  let g := fun x ↦ a x - 1
  have ha := aSpace_smooth H
  have hg : ContDiff ℝ ∞ g := ha.sub contDiff_const
  have hR : B.R ≤ radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  obtain ⟨C,hC,hsub⟩ := tube_subset_compact H.tube hR
  have hs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hC fun x hx ↦ hsub
    (by
      have hh : B.dist t x ≤ 2*B.r₁ := by
        by_contra hn
        exact hx (sub_eq_zero.mpr ((aSpace_off H (lt_of_not_ge hn)).eq_of_nhds))
      change B.dist t x < B.R
      linarith [(scales H).2.2.1,(scales H).2.2.2.2.2])
  refine ⟨ha,fun k ↦ ?_⟩
  by_cases hk : k = 0
  · subst k
    exact ⟨1,fun x ↦ by
      rw [norm_iteratedFDeriv_zero,aSpace,Real.norm_of_nonneg (cut_mem B _).1]
      exact (cut_mem B _).2⟩
  obtain ⟨M,hM⟩ := (hs.iteratedFDeriv (𝕜 := ℝ) k).exists_bound_of_continuous
    (hg.continuous_iteratedFDeriv (by simp))
  refine ⟨M,fun x ↦ ?_⟩
  have he := iteratedFDeriv_sub_const (𝕜 := ℝ) (f := a) (Nat.one_le_iff_ne_zero.mpr hk) (1:ℝ)
  rw [← he]
  exact hM x

end GPFilament.Regional

end
