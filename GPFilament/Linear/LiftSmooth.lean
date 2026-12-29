/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftChart
import GPFilament.Approximation.TubeCutoffGeometry
import GPFilament.Phase.Derivatives

/-! # Slab smoothness and compact support of translations -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftGeometry

open Exterior PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem radius_cover {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {t : ℝ}
    (ht : t ∈ Icc 0 B.T) {x : ℝ³} (hx : B.dist t x < B.R) :
    ∃ p : Q, p.2 ∈ ball 0 B.R ∧ B.point t p.1 p.2 = x := by
  have h := large_tube H ht
  have hR := radius_pos H
  have hr := h.radius.mono hR (by linarith) h.period (h.framed.smooth.of_le (by simp)) h.periodic.1
  obtain ⟨p,hp,he⟩ := (tubePoint_bijOn h.framed h.period h.periodic.1 hr).surjOn hx
  exact ⟨p,hp.2,he⟩

theorem normal_support {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) :
    ∃ r > 0, ∀ {t}, t ∈ Icc 0 B.T → ∀ {a : ℝ → ℝ²}, Periodic a B.L →
      ∀ x, r ≤ ‖x‖ → B.normalField t a x = 0 := by
  have hC : IsCompact (Icc 0 B.L ×ˢ Icc 0 B.T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn ((curve_smooth H).continuousOn.mono
    (show Icc 0 B.L ×ˢ Icc 0 B.T ⊆ univ ×ˢ Icc 0 B.T from fun _ hp ↦ ⟨mem_univ _,hp.2⟩))
  let r := max 0 M + B.R
  refine ⟨r,add_pos_of_nonneg_of_pos (le_max_left _ _) (radius_pos H),?_⟩
  intro t ht a ha x hx
  have hp := (H.tubes t ht).periodic.1
  have hc : ∀ s, ‖B.curve t s‖ ≤ max 0 M := by
    intro s
    obtain ⟨u,hu,he⟩ := hp.exists_mem_Ico₀ H.positive.1 s
    rw [he]
    exact (hM (u,t) ⟨Ico_subset_Icc_self hu,ht⟩).trans (le_max_right _ _)
  have he : B.R ≤ B.dist t x := by
    unfold FilamentData.dist
    apply (le_infDist (range_nonempty _)).mpr
    rintro z ⟨s,rfl⟩
    rw [dist_eq_norm]
    have H := norm_add_le (x-B.curve t s) (B.curve t s)
    rw [sub_add_cancel] at H
    linarith [hc s]
  exact ((lift_tube_aux H ht ha).2 x (by linarith [radius_pos H])).1

set_option maxHeartbeats 650000 in
theorem normal_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B)
    {a : ℝ → ℝ → ℝ²} (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 B.T))
    (hp : ∀ t ∈ Icc 0 B.T, Periodic (a · t) B.L) :
    ContDiffOn ℝ ∞ (uncurry fun x t ↦ B.normalField t (a · t) x) (univ ×ˢ Icc 0 B.T) := by
  let Kt := Icc 0 B.T
  let S := (univ : Set ℝ³) ×ˢ Kt
  let F (z : ℝ³ × ℝ) := B.normalField z.2 (a · z.2) z.1
  change ContDiffOn ℝ ∞ F S
  intro x hx
  by_cases h : B.dist x.2 x.1 < B.R
  · obtain ⟨p,hp',he⟩ := radius_cover H hx.2 h
    obtain ⟨O,hO,hxO,I,hIx,hIs,hI⟩ := moving_inverse H hx.2 p.1 (mem_ball_zero_iff.mp hp')
    have hxo : x ∈ O := by simpa only [he,Prod.eta] using hxO
    let A (q : ℝ³ × ℝ) := ((I q).1.1,q.2)
    have hA : ContDiffOn ℝ ∞ A (O ∩ S) := hIs.fst.fst.prodMk contDiffOn_snd
    have hm : MapsTo A (O ∩ S) (univ ×ˢ Kt) := fun q hq ↦ ⟨mem_univ _,hq.2.2⟩
    have hN : ContDiffOn ℝ ∞ (fun q ↦ B.normalVector q.2 (a (I q).1.1 q.2) (I q).1.1)
        (O ∩ S) := by
      have ha' := ha.comp hA hm
      have h₁ := (H.frameSmooth B.e₁ (by simp)).comp hA hm
      have h₂ := (H.frameSmooth B.e₂ (by simp)).comp hA hm
      exact (((EuclideanSpace.proj 0).contDiff.comp_contDiffOn ha').smul h₁).add
        (((EuclideanSpace.proj 1).contDiff.comp_contDiffOn ha').smul h₂)
    have hF := ((Matching.cutoff_smooth (B.R/4)).comp_contDiffOn hIs.fst.snd).smul hN
    have hFe : EqOn F (fun q ↦ matchingCutoff (B.R/4) (I q).1.2 •
        B.normalVector q.2 (a (I q).1.1 q.2) (I q).1.1) (O ∩ S) := by
      intro q hq
      obtain ⟨hy,hq'⟩ := hI q hq
      change B.normalField q.2 (a · q.2) q.1 = _
      rw [← hq']
      exact ((lift_tube_aux H hq.2.2 (hp q.2 hq.2.2)).1 _ _ (mem_ball_zero_iff.mpr hy)).1
    have hl := (hF.congr hFe) x ⟨hxo,hx⟩
    exact hl.congr_set (by
      filter_upwards [hO.mem_nhds hxo] with q hq
      exact ⟨fun h ↦ h.2,fun h ↦ ⟨hq,h⟩⟩)
  · have hR := radius_pos H
    have hr : 15/64*B.R < B.dist x.2 x.1 := by linarith [le_of_not_gt h]
    let γ (s t : ℝ) := B.curve t s
    have hc (t : ℝ) (ht : t ∈ Kt) : Periodic (γ · t) B.L := (H.tubes t ht).periodic.1
    have ho (s : ℝ) : 15/64*B.R < ‖x.1 - γ s x.2‖ :=
      hr.trans_le ((infDist_le_dist_of_mem (mem_range_self s)).trans_eq (dist_eq_norm _ _))
    obtain ⟨O,hO,hxO,hO'⟩ := TubeCutoff.separated_neighborhood H.positive.1 (curve_smooth H)
      hc hx.2 ho
    have he : F =ᶠ[𝓝[S] x] fun _ ↦ 0 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)] with q hq hqo
      have hd : 15/64*B.R ≤ B.dist q.2 q.1 := by
        unfold FilamentData.dist
        apply (le_infDist (range_nonempty _)).mpr
        rintro z ⟨s,rfl⟩
        rw [dist_eq_norm]
        exact (hO' q ⟨hq,hqo⟩ s).le
      exact ((lift_tube_aux H hq.2 (hp q.2 hq.2)).2 q.1 hd).1
    exact contDiffWithinAt_const.congr_of_eventuallyEq he (he.self_of_nhdsWithin hx)

theorem compact_slab {T r : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (hzero : ∀ t ∈ Icc 0 T, ∀ x, r ≤ ‖x‖ → f x t = 0) : IsSlabSobolev T f := by
  let S := (univ : Set ℝ³) ×ˢ Icc 0 T
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let C := closedBall (0:ℝ³) r
  refine ⟨hf,fun n ↦ ?_⟩
  let g (p : ℝ³ × ℝ) := ‖iteratedFDerivWithin ℝ n (uncurry f) S p‖^2
  have hg : ContinuousOn g S := (iterated_smooth hu hf n).continuousOn.norm.pow 2
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:ℝ³) r).prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.mono (show C ×ˢ Icc 0 T ⊆ S from fun _ hp ↦ ⟨mem_univ _,hp.2⟩))
  refine ⟨M * volume.real C,fun t ht ↦ ?_⟩
  have hs : Continuous (fun x ↦ g (x,t)) :=
    hg.comp_continuous (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨mem_univ _,ht⟩)
  have hz (x : ℝ³) (hx : x ∉ C) : g (x,t) = 0 := by
    have hr : r < ‖x‖ := lt_of_not_ge (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))
    have he : uncurry f =ᶠ[𝓝[S] (x,t)] fun _ ↦ 0 := by
      have hr' : {q : ℝ³ × ℝ | r < ‖q.1‖} ∈ 𝓝 (x,t) :=
        (isOpen_lt continuous_const continuous_fst.norm).mem_nhds hr
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hr'] with q hq hqr
      exact hzero q.2 hq.2 q.1 hqr.le
    change ‖iteratedFDerivWithin ℝ n (uncurry f) S (x,t)‖^2 = 0
    rw [he.iteratedFDerivWithin_eq (he.self_of_nhdsWithin ⟨mem_univ _,ht⟩)]
    cases n with
    | zero => simp
    | succ n => rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _),Pi.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  have hc : HasCompactSupport (fun x ↦ g (x,t)) := HasCompactSupport.intro (isCompact_closedBall _ _) hz
  have hi := hs.integrable_of_hasCompactSupport (μ := volume) hc
  change Integrable (fun x ↦ g (x,t)) ∧ ∫ x, g (x,t) ≤ _
  refine ⟨hi,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C) hz]
  exact (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (isCompact_closedBall _ _).measure_lt_top
    (fun x hx ↦ hM (x,t) ⟨hx,ht⟩))

theorem lift_regular {K : ℝ} {B : FilamentData} (H : IsMovingTube K B)
    {a : ℝ → ℝ → ℝ²} (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 B.T))
    (hp : ∀ t ∈ Icc 0 B.T, Periodic (a · t) B.L) :
    ContDiffOn ℝ ∞ (uncurry fun x t ↦ B.normalField t (a · t) x) (univ ×ˢ Icc 0 B.T) ∧
      IsSlabSobolev B.T (fun x t ↦ B.lift t (a · t) x) ∧
      ∃ r, ∀ t ∈ Icc 0 B.T, ∀ x, r ≤ ‖x‖ → B.normalField t (a · t) x = 0 := by
  have hs := normal_smooth H ha hp
  obtain ⟨r,hr,hz⟩ := normal_support H
  refine ⟨hs,compact_slab (r := r) H.positive.2.1 ((differential_smooth H).clm_apply hs) ?_,?_⟩
  · intro t ht x hx
    simp [FilamentData.lift,hz ht (hp t ht) x hx]
  · exact ⟨r,fun t ht ↦ hz ht (hp t ht)⟩

end GPFilament.LiftGeometry

end
