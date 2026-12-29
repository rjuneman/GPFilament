/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.RelativePhaseBase
public import GPFilament.Phase.Derivatives
public import GPFilament.Phase.SolidAngleCalculus

/-! # Local higher-order bounds for smooth periodic families -/

@[expose] public noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace GPFilament.RelativePhase

open PhaseKernel

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem periodic_family_jet {K : Set P} (hu : UniqueDiffOn ℝ K) {f : ℝ → P → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) {L : ℝ}
    (hp : ∀ v ∈ K, Periodic (f · v) L) (n : ℕ) {v : P} (hv : v ∈ K) :
    Periodic (fun s ↦ iteratedFDerivWithin ℝ n (uncurry f) (univ ×ˢ K) (s,v)) L := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let A : (ℝ × P) →ᴬ[ℝ] (ℝ × P) :=
    { toFun := fun p ↦ (p.1+L,p.2)
      linear := LinearMap.id
      map_vadd' := fun p q ↦ by
        ext <;> simp [add_assoc]
      cont := (continuous_fst.add continuous_const).prodMk continuous_snd }
  have hA : MapsTo A S S := fun p hp ↦ ⟨mem_univ _,hp.2⟩
  have hcont : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have he : EqOn (uncurry f ∘ A) (uncurry f) S := fun p hp' ↦ hp p.2 hp'.2 p.1
  intro s
  have h := affine_iterated A hcont hcont hA (show (s,v) ∈ S from ⟨mem_univ _,hv⟩)
    (hf.of_le (by simp : (n : ℕ∞ω) ≤ ∞))
  rw [he.iteratedFDerivWithin n ⟨mem_univ _,hv⟩] at h
  have hlin : A.contLinear = ContinuousLinearMap.id ℝ (ℝ × P) := rfl
  rw [hlin] at h
  ext q
  exact (DFunLike.congr_fun h q).symm

theorem locally_bounded_family {K : Set P} (hu : UniqueDiffOn ℝ K) {f : ℝ → P → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K)) {L : ℝ} (hL : 0 < L)
    (hp : ∀ v ∈ K, Periodic (f · v) L) (N : ℕ) {v : P} (hv : v ∈ K) :
    ∃ B : ℝ, ∃ U : Set P, IsOpen U ∧ v ∈ U ∧ ∀ n ≤ N, ∀ s, ∀ w ∈ K ∩ U,
      ‖iteratedFDerivWithin ℝ n (uncurry f) (univ ×ˢ K) (s,w)‖ ≤ B := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let F (i : ℕ) (p : P × ℝ) := ‖iteratedFDerivWithin ℝ i (uncurry f) S (p.2,p.1)‖
  let G (p : P × ℝ) := ∑ i ∈ Finset.range (N+1), F i p
  have hF (i : ℕ) : ContinuousOn (F i) (K ×ˢ Icc 0 L) :=
    (((iterated_smooth (uniqueDiffOn_univ.prod hu) hf i).continuousOn.comp
      continuous_swap.continuousOn (fun p (h : p ∈ K ×ˢ Icc 0 L) ↦ ⟨mem_univ _,h.1⟩)).norm)
  have hG : ContinuousOn G (K ×ˢ Icc 0 L) := continuousOn_finsetSum _ (fun i _ ↦ hF i)
  have hGv : ContinuousOn (fun s ↦ G (v,s)) (Icc 0 L) :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs ↦ ⟨hv,hs⟩)
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn hGv).bddAbove
  obtain ⟨U,hU,hvU,hmap⟩ := SolidAngle.tube_open isCompact_Icc hv hG isOpen_Iio (fun s hs ↦
    (hB ⟨s,hs,rfl⟩).trans_lt (lt_add_one B))
  refine ⟨B+1,U,hU,hvU,fun n hn s w hw ↦ ?_⟩
  have hper := periodic_family_jet hu hf hp n hw.1
  obtain ⟨t,ht,hte⟩ := hper.exists_mem_Ico₀ hL s
  rw [hte]
  have hsingle : F n (w,t) ≤ G (w,t) :=
    Finset.single_le_sum (f := fun i ↦ F i (w,t)) (fun i _ ↦ norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact hsingle.trans (le_of_lt (hmap ⟨hw,Ico_subset_Icc_self ht⟩))

theorem local_tube_family {L m : ℝ} {M : ℕ → ℝ} {n : ℕ} (hL : 0 < L)
    {K : Set P} (_hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K)
    {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → EuclideanSpace ℝ (Fin 3)}
    (hf : IsTubeFamily L n M m K lam γ e₁ e₂) (N : ℕ) {v : P} (hv : v ∈ K) :
    ∃ δ > 0, ∃ A : ℕ → ℝ, IsTubeFamily L N A m (K ∩ Metric.ball v δ) lam γ e₁ e₂ := by
  obtain ⟨A,U,hU,hvU,hA⟩ := locally_bounded_family hu hf.curve.smooth hL (fun w hw ↦ (hf.periodic w hw).1) N hv
  obtain ⟨B,V,hV,hvV,hB⟩ := locally_bounded_family hu hf.fst.smooth hL (fun w hw ↦ (hf.periodic w hw).2.1) N hv
  obtain ⟨C,W,hW,hvW,hC⟩ := locally_bounded_family hu hf.snd.smooth hL (fun w hw ↦ (hf.periodic w hw).2.2) N hv
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ((hU.inter hV).inter hW) v ⟨⟨hvU,hvV⟩,hvW⟩
  let K' := K ∩ Metric.ball v δ
  have hb (w : P) (hw : w ∈ K') : w ∈ (U ∩ V) ∩ W := hd hw.2
  have hS : univ ×ˢ K' ⊆ (univ : Set ℝ) ×ˢ K := fun _ h ↦ ⟨h.1,h.2.1⟩
  have he (p : ℝ × P) (hp : p ∈ univ ×ˢ K') :
      (univ ×ˢ K' : Set (ℝ × P)) =ᶠ[𝓝 p] univ ×ˢ K := by
    filter_upwards [(isOpen_univ.prod Metric.isOpen_ball).mem_nhds
      (show p ∈ (univ : Set ℝ) ×ˢ Metric.ball v δ from ⟨mem_univ _,hp.2.2⟩)] with q hq
    exact ⟨fun h ↦ hS h,fun h ↦ ⟨h.1,h.2,hq.2⟩⟩
  have hbuild {f : ℝ → P → EuclideanSpace ℝ (Fin 3)}
      (h : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ K))
      {D : ℝ} (hD : ∀ i ≤ N, ∀ s, ∀ w ∈ K', ‖iteratedFDerivWithin ℝ i (uncurry f) (univ ×ˢ K) (s,w)‖ ≤ D)
      (hle : D ≤ max (max A B) C) :
      IsBoundedFamily N (fun _ ↦ max (max A B) C) K' f := by
    refine ⟨h.mono hS,fun i hi p hp ↦ ?_⟩
    rw [iteratedFDerivWithin_congr_set (he p hp)]
    exact (hD i hi p.1 p.2 hp.2).trans hle
  refine ⟨δ,hδ,fun _ ↦ max (max A B) C,fun w hw ↦ hf.framed w hw.1,fun w hw ↦ hf.periodic w hw.1,
    fun w hw ↦ hf.chord w hw.1, ?_, ?_, ?_⟩
  · exact hbuild hf.curve.smooth (fun i hi s w hw ↦ hA i hi s w ⟨hw.1,(hb w hw).1.1⟩)
      ((le_max_left A B).trans (le_max_left _ _))
  · exact hbuild hf.fst.smooth (fun i hi s w hw ↦ hB i hi s w ⟨hw.1,(hb w hw).1.2⟩)
      ((le_max_right A B).trans (le_max_left _ _))
  · exact hbuild hf.snd.smooth (fun i hi s w hw ↦ hC i hi s w ⟨hw.1,(hb w hw).2⟩)
      (le_max_right _ _)

end GPFilament.RelativePhase

end
