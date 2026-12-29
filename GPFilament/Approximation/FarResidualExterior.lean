/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseRegular
public import GPFilament.Phase.SolidAngleCurve
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Local representatives on the space-time exterior of a curve -/

@[expose] public noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology

namespace GPFilament.FarResidual

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ

private theorem compact_neighborhood {S : Set Q} {J : Set (ℝ × ℝ)} (hJ : IsCompact J)
    {p : Q} (hp : p ∈ S) {F : Q × (ℝ × ℝ) → ℝ} (hF : ContinuousOn F (S ×ˢ J))
    {d : ℝ} (h : ∀ j ∈ J, d < F (p,j)) :
    ∃ U : Set Q, IsOpen U ∧ p ∈ U ∧ ∀ q ∈ S ∩ U, ∀ j ∈ J, d < F (q,j) := by
  obtain ⟨O,hO,he⟩ := continuousOn_iff'.mp hF (Ioi d) isOpen_Ioi
  have hsub : {p} ×ˢ J ⊆ O := by
    rintro ⟨q,j⟩ ⟨hq,hj⟩
    change q ∈ ({p} : Set Q) at hq
    have heq : q = p := mem_singleton_iff.mp hq
    subst q
    have H : (p,j) ∈ F ⁻¹' Ioi d ∩ (S ×ˢ J) := ⟨h j hj,hp,hj⟩
    rw [he] at H
    exact H.1
  obtain ⟨U,V,hU,_,hpU,hJV,hUV⟩ := generalized_tube_lemma isCompact_singleton hJ hO hsub
  refine ⟨U,hU,hpU rfl,fun q hq j hj ↦ ?_⟩
  have H : (q,j) ∈ O ∩ (S ×ˢ J) := ⟨hUV ⟨hq.2,hJV hj⟩,hq.1,hj⟩
  rw [← he] at H
  exact H.1

theorem separation_neighborhood {L T : ℝ} (hL : 0 < L)
    {γ g : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (γ · t) L ∧ Periodic (g · t) L)
    {p : Q} (ht : p.2 ∈ Icc 0 T)
    (hx : ∀ σ ∈ Icc (0:ℝ) 1, ∀ s, p.1 ≠ γ s p.2 + σ • g s p.2) :
    ∃ d > 0, ∃ U : Set Q, IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ (univ ×ˢ Icc 0 T) ∩ U, ∀ σ ∈ Icc (0:ℝ) 1, ∀ s,
        d < ‖q.1 - (γ s q.2 + σ • g s q.2)‖ := by
  let S : Set Q := univ ×ˢ Icc 0 T
  let J := Icc (0:ℝ) 1 ×ˢ Icc 0 L
  let F (z : Q × (ℝ × ℝ)) := ‖z.1.1 - (γ z.2.2 z.1.2 + z.2.1 • g z.2.2 z.1.2)‖
  let A (z : Q × (ℝ × ℝ)) := (z.2.2,z.1.2)
  have hA : Continuous A := continuous_snd.snd.prodMk continuous_fst.snd
  have hmap : MapsTo A (S ×ˢ J) (univ ×ˢ Icc 0 T) := fun _ hz ↦ ⟨mem_univ _,hz.1.2⟩
  have hF : ContinuousOn F (S ×ˢ J) :=
    (continuous_fst.fst.continuousOn.sub ((hγ.continuousOn.comp hA.continuousOn hmap).add
      (continuous_snd.fst.continuousOn.smul (hg.continuousOn.comp hA.continuousOn hmap)))).norm
  have hJ : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hne : J.Nonempty := ⟨(0,0),left_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr hL.le⟩
  have hpc : Continuous (fun j : ℝ × ℝ ↦ (p,j)) := continuous_const.prodMk continuous_id
  have hFp : ContinuousOn (fun j ↦ F (p,j)) J :=
    hF.comp hpc.continuousOn (fun _ hj ↦ ⟨⟨mem_univ _,ht⟩,hj⟩)
  obtain ⟨j,hj,hmin⟩ := hJ.exists_isMinOn hne hFp
  have hpos : 0 < F (p,j) := norm_pos_iff.mpr (sub_ne_zero.mpr (hx _ hj.1 _))
  obtain ⟨U,hU,hpU,hsep⟩ := compact_neighborhood hJ (show p ∈ S from ⟨mem_univ _,ht⟩)
    hF (d := F (p,j)/2) (fun k hk ↦ (half_lt_self hpos).trans_le (hmin hk))
  refine ⟨F (p,j)/2,half_pos hpos,U,hU,hpU,fun q hq σ hσ s ↦ ?_⟩
  have hper : Periodic (fun s ↦ γ s q.2 + σ • g s q.2) L := fun s ↦ by
    exact congrArg₂ (fun u v ↦ u + σ • v) ((hp _ hq.1.2).1 s) ((hp _ hq.1.2).2 s)
  obtain ⟨s',hs',he⟩ := hper.exists_mem_Ico₀ hL s
  change γ s q.2 + σ • g s q.2 = γ s' q.2 + σ • g s' q.2 at he
  rw [he]
  exact hsep q hq (σ,s') ⟨hσ,Ico_subset_Icc_self hs'⟩

theorem localize {S U : Set Q} {p : Q} (hU : IsOpen U) (hp : p ∈ U)
    {f : Q → ℂ} (hf : ContDiffOn ℝ ∞ f (S ∩ U)) :
    ∃ F : Q → ℂ, ContDiffOn ℝ ∞ F S ∧ F =ᶠ[𝓝[S] p] f := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  let χ : ContDiffBump p := ⟨r/4,r/2,by positivity,by linarith⟩
  have hsup : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show χ.rOut < r by dsimp [χ]; linarith)).trans hball
  let F (q : Q) : ℂ := χ q • f q
  refine ⟨F,?_,?_⟩
  · intro q hq
    by_cases hqU : q ∈ U
    · have hloc := χ.contDiffWithinAt.smul (hf q ⟨hq,hqU⟩)
      exact hloc.congr_set (by
        filter_upwards [hU.mem_nhds hqU] with z hz
        exact ⟨fun h ↦ h.1,fun h ↦ ⟨h,hz⟩⟩)
    · have hzero : F =ᶠ[𝓝 q] (fun _ ↦ (0:ℂ)) := by
        filter_upwards [(isClosed_closure (s := support χ)).isOpen_compl.mem_nhds
          (show q ∈ (tsupport χ)ᶜ from fun h ↦ hqU (hsup h))] with z hz
        have hz' : χ z = 0 := image_eq_zero_of_notMem_tsupport (f := ⇑χ) hz
        simp [F,hz']
      exact (contDiffWithinAt_const (c := (0:ℂ))).congr_of_eventuallyEq
        (hzero.filter_mono nhdsWithin_le_nhds) hzero.eq_of_nhds
  · filter_upwards [χ.eventuallyEq_one.filter_mono nhdsWithin_le_nhds] with z hz
    change χ z = 1 at hz
    simp [F,hz]

end GPFilament.FarResidual
