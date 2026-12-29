/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ParametricIntegral
public import GPFilament.Phase.Derivatives

/-! # Parameter differentiation of integrals on a compact period -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology Interval

namespace GPFilament.SolidAngle

open PhaseKernel

variable {E H Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [CompleteSpace E] [NormedSpace ℝ H] [NormedSpace ℝ Z] in
theorem tube_open {S : Set H} {I : Set ℝ} (hI : IsCompact I) {p : H} (hp : p ∈ S)
    {F : H × ℝ → Z} (hF : ContinuousOn F (S ×ˢ I)) {D : Set Z} (hD : IsOpen D)
    (h : ∀ s ∈ I, F (p,s) ∈ D) :
    ∃ U : Set H, IsOpen U ∧ p ∈ U ∧ MapsTo F ((S ∩ U) ×ˢ I) D := by
  obtain ⟨O,hO,he⟩ := continuousOn_iff'.mp hF D hD
  have hsub : {p} ×ˢ I ⊆ O := by
    rintro ⟨q,s⟩ ⟨hq,hs⟩
    change q ∈ ({p} : Set H) at hq
    have hqp : q = p := mem_singleton_iff.mp hq
    subst q
    have H : (p,s) ∈ F ⁻¹' D ∩ (S ×ˢ I) := ⟨h s hs,hp,hs⟩
    rw [he] at H
    exact H.1
  obtain ⟨U,V,hU,_,hpU,hIV,hUV⟩ := generalized_tube_lemma isCompact_singleton hI hO hsub
  refine ⟨U,hU,hpU rfl,?_⟩
  rintro ⟨q,s⟩ ⟨⟨hqS,hqU⟩,hs⟩
  have H : (q,s) ∈ O ∩ (S ×ˢ I) := ⟨hUV ⟨hqU,hIV hs⟩,hqS,hs⟩
  rw [← he] at H
  exact H.1

theorem interval_fderiv_apply {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hSU : UniqueDiffOn ℝ (S ∩ U)) {a b : ℝ} (hab : a < b) {F : H → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ U) ×ˢ Icc a b))
    {x : H} (hx : x ∈ S ∩ U) (w : H) :
    fderivWithin ℝ (fun x ↦ ∫ t in a..b, F x t) (S ∩ U) x w =
      ∫ t in a..b, fderivWithin ℝ (F · t) (S ∩ U) x w := by
  let V := S ∩ U
  let e : (H [×1]→L[ℝ] E) →L[ℝ] E :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ H) E (fun _ ↦ w)
  have he := congrArg e (interval_integral_iterated hS hU hSU hab
    (hF.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)) hx)
  let A : ((H × ℝ) [×1]→L[ℝ] E) →L[ℝ] (H [×1]→L[ℝ] E) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ)
  have hprod := hSU.prod (uniqueDiffOn_Icc hab)
  have hi : IntervalIntegrable (fun t ↦ iteratedFDerivWithin ℝ 1 (F · t) V x) volume a b := by
    have hc := (A.continuous.comp_continuousOn (iterated_smooth hprod hF 1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun t : ℝ ↦ (x,t)) (Icc a b) (V ×ˢ Icc a b) from fun _ ht ↦ ⟨hx,ht⟩)
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    refine hc.congr fun t ht ↦ ?_
    change iteratedFDerivWithin ℝ 1 (F · t) V x =
      (iteratedFDerivWithin ℝ 1 (uncurry F) (V ×ˢ Icc a b) (x,t)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ H ℝ)
    exact affine_iterated (freezeRight t) hprod hSU (fun _ hp ↦ ⟨hp,ht⟩) hx (hF.of_le (by simp))
  rw [← e.intervalIntegral_comp_comm hi] at he
  change _ = ∫ t in a..b, e (iteratedFDerivWithin ℝ 1 (F · t) V x) at he
  simpa only [V,e,ContinuousMultilinearMap.apply_apply,iteratedFDerivWithin_one_apply (hSU x hx)] using he

theorem interval_fderiv_apply_convex {S : Set H} (hS : Convex ℝ S) (hSU : UniqueDiffOn ℝ S)
    {a b : ℝ} {F : H → ℝ → E} (hF : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ univ))
    {x : H} (hx : x ∈ S) (w : H) :
    fderivWithin ℝ (fun x ↦ ∫ t in a..b, F x t) S x w =
      ∫ t in a..b, fderivWithin ℝ (F · t) S x w := by
  have hab (a b : ℝ) (h : a < b) :
      fderivWithin ℝ (fun x ↦ ∫ t in a..b, F x t) S x w =
        ∫ t in a..b, fderivWithin ℝ (F · t) S x w := by
    simpa only [inter_univ] using interval_fderiv_apply hS isOpen_univ
      (by simpa only [inter_univ] using hSU) h
      (hF.mono (by simp only [inter_univ]; exact Set.prod_mono_right (subset_univ _))) ⟨hx,mem_univ _⟩ w
  rcases lt_trichotomy a b with h | rfl | h
  · exact hab a b h
  · simp
  · rw [show (fun z ↦ ∫ t in a..b, F z t) = -(fun z ↦ ∫ t in b..a, F z t) from
      funext fun z ↦ intervalIntegral.integral_symm _ _]
    rw [fderivWithin_neg (hSU x hx),neg_apply,hab b a h,intervalIntegral.integral_symm,neg_neg]

omit [CompleteSpace E] in
theorem partial_first {S : Set H} (_hS : UniqueDiffOn ℝ S) {F : ℝ → H → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ S)) {x : H} (hx : x ∈ S) (t : ℝ) :
    HasDerivAt (F · x) (fderivWithin ℝ (uncurry F) (univ ×ˢ S) (t,x) (1,0)) t := by
  have H := ((hF (t,x) ⟨mem_univ _,hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h := H.comp_hasDerivWithinAt (s := univ) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).hasDerivWithinAt
    (fun s _ ↦ show (s,x) ∈ univ ×ˢ S from ⟨mem_univ _,hx⟩)
  exact h.hasDerivAt (by simp)

omit [CompleteSpace E] in
theorem partial_second {S : Set H} {F : ℝ → H → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ S)) {x : H} (hx : x ∈ S) (t : ℝ) :
    HasFDerivWithinAt (F t)
      ((fderivWithin ℝ (uncurry F) (univ ×ˢ S) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ H)) S x := by
  have H := ((hF (t,x) ⟨mem_univ _,hx⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  exact H.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)).hasFDerivWithinAt
    (fun s hs ↦ show (t,s) ∈ univ ×ˢ S from ⟨mem_univ _,hs⟩)

omit [CompleteSpace E] in
theorem partial_first_smooth {S : Set H} (hS : UniqueDiffOn ℝ S) {F : ℝ → H → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ S)) :
    ContDiffOn ℝ ∞ (uncurry fun t x ↦ deriv (F · x) t) (univ ×ˢ S) := by
  have hDeriv := hF.fderivWithin (m := ∞) (uniqueDiffOn_univ.prod hS) (by simp)
  have B := (ContinuousLinearMap.apply ℝ E ((1,0) : ℝ × H)).contDiff.comp_contDiffOn hDeriv
  exact B.congr (fun p hp ↦ (partial_first hS hF hp.2 p.1).deriv)

omit [CompleteSpace E] in
theorem partial_second_smooth {S : Set H} (hS : UniqueDiffOn ℝ S) {F : ℝ → H → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ S)) (w : H) :
    ContDiffOn ℝ ∞ (fun p : ℝ × H ↦ fderivWithin ℝ (F p.1) S p.2 w) (univ ×ˢ S) := by
  have hDeriv := hF.fderivWithin (m := ∞) (uniqueDiffOn_univ.prod hS) (by simp)
  have B := (ContinuousLinearMap.apply ℝ E ((0,w) : ℝ × H)).contDiff.comp_contDiffOn hDeriv
  exact B.congr (fun p hp ↦ congrArg (· w) ((partial_second hF hp.2 p.1).fderivWithin (hS _ hp.2)))

/-- The order of differentiation along the curve and within the parameter
set can be exchanged for a convex parameter set. -/
theorem partial_commute {S : Set H} (hc : Convex ℝ S) (hS : UniqueDiffOn ℝ S) {F : ℝ → H → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ S)) {x : H} (hx : x ∈ S) (s : ℝ) (w : H) :
    HasDerivAt (fun t ↦ fderivWithin ℝ (F t) S x w)
      (fderivWithin ℝ (fun y ↦ deriv (F · y) s) S x w) s := by
  let G (x : H) (t : ℝ) := deriv (F · x) t
  have hG := partial_first_smooth hS hF
  have hG' : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ univ) :=
    hG.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2,hp.1⟩
  have hdiff (t : ℝ) : ∀ y ∈ S, (∫ u in (0:ℝ)..t, G y u) = F t y - F 0 y := by
    intro y hy
    have hg : Continuous (G y) := continuousOn_univ.mp (hG.continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun u _ ↦ show (u,y) ∈ univ ×ˢ S from ⟨mem_univ _,hy⟩))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ ((partial_first hS hF hy u).congr_deriv (partial_first hS hF hy u).deriv.symm))
      (hg.intervalIntegrable _ _)
  have hval (t : ℝ) : fderivWithin ℝ (F t) S x w =
      fderivWithin ℝ (F 0) S x w + ∫ u in (0:ℝ)..t, fderivWithin ℝ (G · u) S x w := by
    rw [← interval_fderiv_apply_convex hc hS hG' hx w]
    have H := fderivWithin_congr (𝕜 := ℝ) (hdiff t) (hdiff t x hx)
    change _ = fderivWithin ℝ (F t-F 0) S x at H
    rw [H,fderivWithin_sub (hS x hx) (partial_second hF hx t).differentiableWithinAt
      (partial_second hF hx 0).differentiableWithinAt,sub_apply]
    abel
  have hh := partial_second_smooth (F := fun t x ↦ G x t) hS hG w
  have hcont : Continuous (fun t ↦ fderivWithin ℝ (G · t) S x w) :=
    continuousOn_univ.mp (hh.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ _ ↦ ⟨mem_univ _,hx⟩))
  exact ((intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add _).congr_of_eventuallyEq
    (Eventually.of_forall hval)

end GPFilament.SolidAngle

end
