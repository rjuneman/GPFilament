/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartMotionRates
import GPFilament.Approximation.MotionFamilyBackground

/-! # Time changes and bounded families for the chart equation -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.ModulationTime

open MotionTaylor MotionFamily PhaseKernel

abbrev Slab (T : ℝ) := (univ : Set ℝ) ×ˢ Icc (0 : ℝ) T

theorem mul_mem {c T T' τ : ℝ} (hc : 0 < c) (he : c*T' = T)
    (hτ : τ ∈ Icc 0 T') : c*τ ∈ Icc 0 T :=
  ⟨mul_nonneg hc.le hτ.1,he ▸ mul_le_mul_of_nonneg_left hτ.2 hc.le⟩

theorem div_mem {c T T' t : ℝ} (hc : 0 < c) (he : c*T' = T)
    (ht : t ∈ Icc 0 T) : t/c ∈ Icc 0 T' :=
  ⟨div_nonneg ht.1 hc.le,(div_le_iff₀ hc).2 (by simpa only [mul_comm T' c,he] using ht.2)⟩

theorem positive {c T T' : ℝ} (hc : 0 < c) (hT : 0 < T) (he : c*T' = T) : 0 < T' :=
  (mul_pos_iff_of_pos_left hc).mp (he ▸ hT)

theorem unique {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (Slab T) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem family_of_jet {K : Set X} {n : ℕ} {B : ℝ} {f : ℝ → X → E}
    (h : JetBound n (Domain K) (uncurry f) B) : IsBoundedFamily n (fun _ ↦ B) K f :=
  ⟨h.smooth,h.bound⟩

theorem jet_of_family {K : Set X} {n : ℕ} {B : ℝ} {f : ℝ → X → E}
    (hB : 0 ≤ B) (h : IsBoundedFamily n (fun _ ↦ B) K f) :
    JetBound n (Domain K) (uncurry f) B :=
  ⟨hB,h.smooth,h.bound⟩

theorem family_comp {K : Set X} {V : Set Y} {n : ℕ} {B : ℝ} {f : ℝ → X → E}
    (q : Y →L[ℝ] X) (hq : ‖q‖ ≤ 1) (hm : MapsTo q V K)
    (hK : UniqueDiffOn ℝ K) (hV : UniqueDiffOn ℝ V) (hB : 0 ≤ B)
    (h : IsBoundedFamily n (fun _ ↦ B) K f) :
    IsBoundedFamily n (fun _ ↦ B) V (fun s t ↦ f s (q t)) := by
  let Q : (ℝ × Y) →L[ℝ] ℝ × X := (fst ℝ ℝ Y).prod (q.comp (snd ℝ ℝ Y))
  have hQ : ‖Q‖ ≤ 1 := by
    refine Q.opNorm_le_bound zero_le_one fun x ↦ ?_
    change max ‖x.1‖ ‖q x.2‖ ≤ 1 * max ‖x.1‖ ‖x.2‖
    rw [one_mul]
    exact max_le_max le_rfl ((q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hq))
  exact family_of_jet ((jet_of_family hB h).affine Q.toContinuousAffineMap
    (uniqueDiffOn_univ.prod hK) (uniqueDiffOn_univ.prod hV) (fun x hx ↦ ⟨hx.1,hm hx.2⟩) hQ)

theorem family_rescale {T T' c B : ℝ} {n : ℕ} {f : ℝ → ℝ → E}
    (hT : 0 < T) (hT' : 0 < T') (hc : 0 < c) (hc₁ : c ≤ 1) (he : c*T' = T)
    (hB : 0 ≤ B) (hf : IsBoundedFamily n (fun _ ↦ B) (Icc 0 T) f) :
    IsBoundedFamily n (fun _ ↦ B) (Icc 0 T') (fun s τ ↦ f s (c*τ)) := by
  let q : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hq : ‖q‖ ≤ 1 := by
    refine q.opNorm_le_bound zero_le_one fun t ↦ ?_
    change ‖c • t‖ ≤ 1 * ‖t‖
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_right hc₁ (abs_nonneg _)
  exact family_comp q hq (fun _ ht ↦ mul_mem hc he ht) (uniqueDiffOn_Icc hT)
    (uniqueDiffOn_Icc hT') hB hf

theorem time_slice {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ℝ} {f : X → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) (s : X) :
    ContDiffOn ℝ ∞ (f s) (Icc 0 T) :=
  hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ ht ↦ ⟨mem_univ _,ht⟩)

theorem space_slice {T t : ℝ} {f : X → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (f · t) :=
  contDiffOn_univ.mp (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ ↦ ⟨mem_univ _,ht⟩))

theorem smooth_mul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c T T' : ℝ} (hc : 0 < c) (he : c*T' = T) {f : X → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry fun s t ↦ f s (c*t)) (univ ×ˢ Icc 0 T') :=
  hf.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
    (fun _ hp ↦ ⟨hp.1,mul_mem hc he hp.2⟩)

theorem smooth_div {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c T T' : ℝ} (hc : 0 < c) (he : c*T' = T) {f : X → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T')) :
    ContDiffOn ℝ ∞ (uncurry fun s t ↦ f s (t/c)) (univ ×ˢ Icc 0 T) :=
  hf.comp (contDiff_fst.prodMk (contDiff_snd.div_const c)).contDiffOn
    (fun _ hp ↦ ⟨hp.1,div_mem hc he hp.2⟩)

theorem rate_mul {c T T' τ : ℝ} (hc : 0 < c) (hT' : 0 < T') (he : c*T' = T)
    (hτ : τ ∈ Icc 0 T') {f : ℝ → E}
    (hf : DifferentiableWithinAt ℝ f (Icc 0 T) (c*τ)) :
    derivWithin (fun t ↦ f (c*t)) (Icc 0 T') τ = c • derivWithin f (Icc 0 T) (c*τ) :=
  ((hf.hasDerivWithinAt.scomp τ (by simpa using
    ((hasDerivAt_id' τ).const_mul c).hasDerivWithinAt : HasDerivWithinAt (fun t ↦ c*t) c (Icc 0 T') τ)
    (fun _ ht ↦ mul_mem hc he ht)).derivWithin (uniqueDiffOn_Icc hT' _ hτ))

theorem rate_div {c T T' τ : ℝ} (hc : 0 < c) (hT : 0 < T) (he : c*T' = T)
    (hτ : τ ∈ Icc 0 T') {f : ℝ → E} (hf : DifferentiableWithinAt ℝ f (Icc 0 T') τ) :
    derivWithin (fun t ↦ f (t/c)) (Icc 0 T) (c*τ) = c⁻¹ • derivWithin f (Icc 0 T') τ := by
  have hv : c*τ/c = τ := by field_simp [hc.ne']
  have hd : HasDerivWithinAt f (derivWithin f (Icc 0 T') τ) (Icc 0 T') (c*τ/c) :=
    by simpa only [hv] using hf.hasDerivWithinAt
  have hdiv : HasDerivWithinAt (fun t : ℝ ↦ t/c) c⁻¹ (Icc 0 T) (c*τ) := by
    simpa only [one_div] using ((hasDerivAt_id' (c*τ)).div_const c).hasDerivWithinAt
  exact (hd.scomp (c*τ) hdiv (fun _ ht ↦ div_mem hc he ht)).derivWithin
    (uniqueDiffOn_Icc hT _ (mul_mem hc he hτ))

theorem smooth_rate {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (Slab T)) :
    ContDiffOn ℝ ∞ (uncurry fun s ↦ derivWithin (f s) (Icc 0 T)) (Slab T) := by
  refine (ChartMotion.parameterRate_smooth (uniqueDiffOn_Icc hT) hf 1).congr ?_
  intro x hx
  rw [ChartMotion.parameterRate_slice (uniqueDiffOn_Icc hT) hf 1 hx]
  exact fderivWithin_derivWithin.symm

theorem compact_family {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) (n : ℕ)
    {f : ℝ → ℝ → E} (hs : ContDiffOn ℝ ∞ (uncurry f) (Slab T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (f · t) L) :
    ∃ B ≥ 0, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T) f := by
  have hc (j : ℕ) := hs.continuousOn_iteratedFDerivWithin (m := j) (by simp) (unique hT)
  have hcpt : IsCompact (Icc 0 L ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  have hb (j : Fin (n+1)) :
      ∃ B ≥ 0, ∀ x ∈ Icc 0 L ×ˢ Icc 0 T, ‖iteratedFDerivWithin ℝ j (uncurry f) (Slab T) x‖ ≤ B := by
    obtain ⟨B,hB⟩ := hcpt.bddAbove_image ((hc j).norm.mono (prod_mono_left (subset_univ _)))
    exact ⟨max 0 B,le_max_left _ _,fun x hx ↦ (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩
  choose B hB hb using hb
  refine ⟨∑ j, B j,Finset.sum_nonneg fun j _ ↦ hB j,hs,?_⟩
  intro j hj x hx
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (period_extend (hc j) (periodic_jointJet (uniqueDiffOn_Icc hT) hs hp j)
    (fun s hs t ht ↦ hb i (s,t) ⟨hs,ht⟩) x hx).trans
    (Finset.single_le_sum (fun i _ ↦ hB i) (Finset.mem_univ _))

end GPFilament.ModulationTime
