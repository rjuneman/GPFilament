/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseJets

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff

namespace GPFilament.FarPhase

open PhaseKernel

variable {H E F : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def directionWithin (S : Set H) (u : H) (f : H → E) (x : H) : E :=
  fderivWithin ℝ f S x u

theorem direction_apply {S : Set H} {f : H → E} {x : H} {u : H}
    (hS : UniqueDiffOn ℝ S) (hx : x ∈ S) :
    iteratedFDerivWithin ℝ 1 f S x (fun _ ↦ u) = directionWithin S u f x := by
  rw [iteratedFDerivWithin_one_apply (hS x hx)]
  rfl

theorem Bounds.dir {n : ℕ} {S : Set H} {f : H → E} {B : H → ℝ}
    (h : Bounds (n+1) S f B) (hS : UniqueDiffOn ℝ S) (u : H) :
    Bounds n S (directionWithin S u f) (fun x ↦ ‖u‖*B x) := by
  let L : (H →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E u
  have hD := h.smooth.fderivWithin hS (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  refine ⟨L.contDiff.comp_contDiffOn hD,fun i hi x hx ↦ ?_⟩
  have hb : ‖L‖ ≤ ‖u‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A ↦ by
    exact (A.le_opNorm u).trans_eq (mul_comm _ _)
  have he : ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f S) S x‖ ≤ B x := by
    rw [norm_iteratedFDerivWithin_fderivWithin hS hx]
    exact h.bound (i+1) (by omega) x hx
  exact (L.norm_iteratedFDerivWithin_comp_left (hD x hx) hS hx (by simp : (i:ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul hb he (norm_nonneg _) (norm_nonneg _))

theorem time_slice {T : ℝ} (hT : 0 < T) {f : H → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : H) :
    derivWithin (f x) (Icc 0 T) t =
      directionWithin (univ ×ˢ Icc 0 T) (0,1) (uncurry f) (x,t) := by
  let S : Set (H × ℝ) := univ ×ˢ Icc 0 T
  have hd := (hf.differentiableOn (by simp) (x,t) ⟨mem_univ _,ht⟩).hasFDerivWithinAt
  have hl := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hm : MapsTo (fun t ↦ (x,t)) (Icc 0 T) S := fun _ h ↦ ⟨mem_univ _,h⟩
  exact (hd.comp_hasDerivWithinAt t hl.hasDerivWithinAt hm).derivWithin
    (uniqueDiffOn_Icc hT t ht)

theorem direction_chain {S : Set H} {U : Set E} {f : H → E} {g : E → F}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ g U) (hm : MapsTo f S U) {x : H} (hx : x ∈ S) (u : H) :
    directionWithin S u (g ∘ f) x = fderiv ℝ g (f x) (directionWithin S u f x) := by
  have hF := (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hG := ((hg.contDiffAt (hU.mem_nhds (hm hx))).differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun ((hG.comp_hasFDerivWithinAt x hF).fderivWithin (hS x hx)) u

theorem direction_bilinear {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {S : Set H} {f : H → E} {g : H → F}
    (hS : UniqueDiffOn ℝ S) (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    {x : H} (hx : x ∈ S) (u : H) :
    directionWithin S u (fun x ↦ L (f x) (g x)) x =
      L (directionWithin S u f x) (g x)+L (f x) (directionWithin S u g x) := by
  have hdf := (hf.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hdg := (hg.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have H := ((L.hasFDerivAt.comp_hasFDerivWithinAt x hdf).clm_apply hdg).fderivWithin (hS x hx)
  have he := DFunLike.congr_fun H u
  change directionWithin S u (fun x ↦ L (f x) (g x)) x = _ at he
  rw [he]
  change L (f x) (directionWithin S u g x)+L (directionWithin S u f x) (g x) = _
  rw [add_comm]

theorem direction_commute {S : Set H} {f : H → E} (hS : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ ∞ f S) {x : H} (hx : x ∈ S) (hi : x ∈ closure (interior S))
    (u v : H) :
    directionWithin S u (directionWithin S v f) x = directionWithin S v (directionWithin S u f) x := by
  have hs := (hf x hx).isSymmSndFDerivWithinAt (by simp) hS hi hx
  let L (w : H) : (H →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E w
  have hd := hf.fderivWithin hS (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  have he (u v : H) : directionWithin S u (directionWithin S v f) x =
      fderivWithin ℝ (fderivWithin ℝ f S) S x u v := by
    have H := direction_chain hS hd isOpen_univ (L v).contDiff.contDiffOn
      (fun _ _ ↦ mem_univ _) hx u
    rw [(L v).fderiv] at H
    exact H
  rw [he,he,hs u v]

theorem direction_slice {S : Set H} {I : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (_hI : UniqueDiffOn ℝ I)
    {F : H → ℝ → E} (hF : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ I))
    {x : H} (hx : x ∈ S) {t : ℝ} (ht : t ∈ I) (u : H) :
    directionWithin S u (F · t) x = directionWithin (S ×ˢ I) (u,0) (uncurry F) (x,t) := by
  let A := PhaseKernel.freezeRight (H := H) t
  have hm : MapsTo A S (S ×ˢ I) := fun _ hz ↦ ⟨hz,ht⟩
  have hd := (hF.differentiableOn (by simp) (x,t) ⟨hx,ht⟩).hasFDerivWithinAt
  have he := (hd.comp x A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hS x hx)
  exact DFunLike.congr_fun he u

theorem direction_slices_smooth {S : Set H} {I : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hI : UniqueDiffOn ℝ I)
    {F : H → ℝ → E} (hF : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ I)) (u : H) :
    ContDiffOn ℝ ∞ (uncurry fun x t ↦ directionWithin S u (F · t) x) (S ×ˢ I) := by
  have hd := (hF.fderivWithin (hS.prod hI) (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply
    (contDiffOn_const (c := (u,(0:ℝ))))
  exact hd.congr (fun _ hx ↦ direction_slice hS hI hF hx.1 hx.2 u)

theorem direction_integral [CompleteSpace E] {S U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hu : UniqueDiffOn ℝ (S ∩ U)) {a b : ℝ} (hab : a < b) {F : H → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ U) ×ˢ Icc a b))
    {x : H} (hx : x ∈ S ∩ U) (u : H) :
    directionWithin (S ∩ U) u (fun x ↦ ∫ t in a..b, F x t) x =
      ∫ t in a..b, directionWithin (S ∩ U) u (F · t) x := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ H) E (fun _ ↦ u)
  have hc : ContinuousOn (fun t ↦ iteratedFDerivWithin ℝ 1 (F · t) (S ∩ U) x) (Icc a b) := by
    let V := (S ∩ U) ×ˢ Icc a b
    have hCont := hF.continuousOn_iteratedFDerivWithin
      (by simp : (1:ℕ∞ω) ≤ ∞) (hu.prod (uniqueDiffOn_Icc hab))
    let A : H →ᴬ[ℝ] H × ℝ := PhaseKernel.freezeRight a
    let M : ((H × ℝ) [×1]→L[ℝ] E) →L[ℝ] (H [×1]→L[ℝ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin 1 ↦ A.contLinear)
    have hm : MapsTo (fun t ↦ (x,t)) (Icc a b) V := fun t ht ↦ ⟨hx,ht⟩
    refine (M.continuous.comp_continuousOn (hCont.comp (continuous_const.prodMk continuous_id).continuousOn hm)).congr
      (fun t ht ↦ ?_)
    have HH := affine_iterated (PhaseKernel.freezeRight t) (hu.prod (uniqueDiffOn_Icc hab)) hu
      (fun _ hp ↦ ⟨hp,ht⟩) hx (hF.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
    exact HH
  rw [← direction_apply hu hx, interval_integral_iterated hS hU hu hab (hF.of_le (by simp)) hx]
  change L (∫ t in a..b, iteratedFDerivWithin ℝ 1 (F · t) (S ∩ U) x) = _
  have hi : IntervalIntegrable (fun t ↦ iteratedFDerivWithin ℝ 1 (F · t) (S ∩ U) x) volume a b :=
    (by simpa only [uIcc_of_le hab.le] using hc : ContinuousOn _ (uIcc a b)).intervalIntegrable
  rw [← L.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  exact fun t ht ↦ direction_apply hu hx

/-- Bounds for a function and its derivative in a fixed direction, with
separate sizes for the two families. -/
structure DirectionalBounds (n : ℕ) (S : Set H) (u : H) (f : H → E) (B D : H → ℝ) : Prop where
  value : Bounds n S f B
  directional : Bounds n S (directionWithin S u f) D

namespace DirectionalBounds

variable {n : ℕ} {S : Set H} {u : H} {f : H → E} {B D : H → ℝ}

theorem ofJetBound {C D' : ℝ} (hf : JetBound n S f C)
    (hd : JetBound n S (directionWithin S u f) D') :
    DirectionalBounds n S u f (fun _ ↦ C) (fun _ ↦ D') :=
  ⟨Bounds.ofJetBound hf,Bounds.ofJetBound hd⟩

theorem const (a : E) (hS : UniqueDiffOn ℝ S) :
    DirectionalBounds n S u (fun _ ↦ a) (fun _ ↦ ‖a‖) (fun _ ↦ 0) := by
  apply ofJetBound (JetBound.const a)
  refine ((JetBound.const (0:E)).mono (by simp)).congr (fun x hx ↦ ?_)
  rw [directionWithin,(hasFDerivWithinAt_const a x S).fderivWithin (hS x hx)]
  rfl

theorem linear (L : H →L[ℝ] E) (hS : UniqueDiffOn ℝ S) {C : ℝ}
    (hC : ‖L‖ ≤ C) (hx : ∀ x ∈ S, ‖L x‖ ≤ C) :
    DirectionalBounds n S u L (fun _ ↦ C) (fun _ ↦ ‖L u‖) := by
  apply ofJetBound (JetBound.linear L hS hC hx)
  exact (JetBound.const (L u)).congr (fun x hx ↦ by
    rw [directionWithin,L.hasFDerivWithinAt.fderivWithin (hS x hx)])

theorem bilinear {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] F →L[ℝ] G) {g : H → F} {B' D' : H → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : DirectionalBounds n S u f B D)
    (hg : DirectionalBounds n S u g B' D') :
    DirectionalBounds n S u (fun x ↦ L (f x) (g x)) (fun x ↦ ‖L‖*(2:ℝ)^n*B x*B' x)
      (fun x ↦ ‖L‖*(2:ℝ)^n*D x*B' x+‖L‖*(2:ℝ)^n*B x*D' x) :=
  ⟨hf.value.bilinear L hg.value hS,
    ((hf.directional.bilinear L hg.value hS).add (hf.value.bilinear L hg.directional hS) hS).congr
      (fun _ hx ↦ direction_bilinear L hS hf.value.smooth hg.value.smooth hx u)⟩

theorem add {g : H → E} {C E' : H → ℝ}
    (hS : UniqueDiffOn ℝ S) (hf : DirectionalBounds n S u f B D) (hg : DirectionalBounds n S u g C E') :
    DirectionalBounds n S u (fun x ↦ f x+g x) (fun x ↦ B x+C x) (fun x ↦ D x+E' x) := by
  refine ⟨hf.value.add hg.value hS,(hf.directional.add hg.directional hS).congr (fun x hx ↦ ?_)⟩
  have H := ((hf.value.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt.add
    (hg.value.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt).fderivWithin (hS x hx)
  exact DFunLike.congr_fun H u

theorem clm (L : E →L[ℝ] F) (hS : UniqueDiffOn ℝ S) (hf : DirectionalBounds n S u f B D) :
    DirectionalBounds n S u (L ∘ f) (fun x ↦ ‖L‖*B x) (fun x ↦ ‖L‖*D x) := by
  refine ⟨hf.value.clm L hS,(hf.directional.clm L hS).congr (fun x hx ↦ ?_)⟩
  have H := (L.hasFDerivAt.comp_hasFDerivWithinAt x
    (hf.value.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt).fderivWithin (hS x hx)
  exact DFunLike.congr_fun H u

theorem mono (hf : DirectionalBounds n S u f B D) {C E' : H → ℝ}
    (hb : ∀ x ∈ S, B x ≤ C x) (hd : ∀ x ∈ S, D x ≤ E' x) :
    DirectionalBounds n S u f C E' :=
  ⟨hf.value.mono hb,hf.directional.mono hd⟩

theorem smul (a : ℝ) (hS : UniqueDiffOn ℝ S) (hf : DirectionalBounds n S u f B D) :
    DirectionalBounds n S u (fun x ↦ a • f x) (fun x ↦ |a| *B x) (fun x ↦ |a| *D x) := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hn : ‖L‖ ≤ |a| := by
    rw [show ‖L‖ = ‖a‖ * ‖ContinuousLinearMap.id ℝ E‖ from norm_smul _ _, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
  apply (hf.clm L hS).mono
  · intro x hx
    exact mul_le_mul_of_nonneg_right hn ((norm_nonneg _).trans (hf.value.bound 0 (Nat.zero_le _) x hx))
  · intro x hx
    exact mul_le_mul_of_nonneg_right hn ((norm_nonneg _).trans (hf.directional.bound 0 (Nat.zero_le _) x hx))

theorem pair (hS : UniqueDiffOn ℝ S) {g : H → F} {C E' : H → ℝ}
    (hf : DirectionalBounds n S u f B D) (hg : DirectionalBounds n S u g C E') :
    DirectionalBounds n S u (fun x ↦ (f x,g x))
      (fun x ↦ max (B x) (C x)) (fun x ↦ max (D x) (E' x)) := by
  have pairBound {f : H → E} {g : H → F} {B C : H → ℝ}
      (hf : Bounds n S f B) (hg : Bounds n S g C) :
      Bounds n S (fun x ↦ (f x,g x)) (fun x ↦ max (B x) (C x)) := by
    refine ⟨hf.smooth.prodMk hg.smooth,fun i hi x hx ↦ ?_⟩
    rw [iteratedFDerivWithin_prodMk (hf.smooth x hx) (hg.smooth x hx) hS hx (by simp),
      ContinuousMultilinearMap.opNorm_prod]
    exact max_le_max (hf.bound i hi x hx) (hg.bound i hi x hx)
  refine ⟨pairBound hf.value hg.value,(pairBound hf.directional hg.directional).congr (fun x hx ↦ ?_)⟩
  have H := ((hf.value.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt.prodMk
    (hg.value.smooth.differentiableOn (by simp) x hx).hasFDerivWithinAt).fderivWithin (hS x hx)
  exact DFunLike.congr_fun H u

theorem integrate [CompleteSpace E] {U : Set H} (hS : Convex ℝ S) (hU : IsOpen U)
    (hu : UniqueDiffOn ℝ (S ∩ U)) {a b : ℝ} (hab : a < b) {F : H → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ U) ×ˢ Icc a b))
    (hD : ContDiffOn ℝ ∞ (uncurry fun x t ↦ directionWithin (S ∩ U) u (F · t) x)
      ((S ∩ U) ×ˢ Icc a b))
    (h : ∀ t ∈ Icc a b, DirectionalBounds n (S ∩ U) u (F · t) B D) :
    DirectionalBounds n (S ∩ U) u (fun x ↦ ∫ t in a..b, F x t)
      (fun x ↦ (b-a)*B x) (fun x ↦ (b-a)*D x) :=
  ⟨Bounds.integrate hS hU hu hab hF (fun t ht ↦ (h t ht).value),
    (Bounds.integrate hS hU hu hab hD (fun t ht ↦ (h t ht).directional)).congr
      (fun _ hx ↦ direction_integral hS hU hu hab hF hx u)⟩

theorem smoothMap {U : Set E} {g : E → F} (hU : IsOpen U) (hS : UniqueDiffOn ℝ S)
    (hg : ContDiffOn ℝ ∞ g U) (hm : MapsTo f S U) (hf : DirectionalBounds n S u f B D)
    {C C' : H → ℝ}
    (hc : Bounds n S (g ∘ f) C)
    (hc' : Bounds n S (fderiv ℝ g ∘ f) C') :
    DirectionalBounds n S u (g ∘ f) C
      (fun x ↦ ‖ContinuousLinearMap.flip (ContinuousLinearMap.apply (E' := E) ℝ F)‖*(2:ℝ)^n*C' x*D x) := by
  refine ⟨hc,?_⟩
  let L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F := ContinuousLinearMap.flip (ContinuousLinearMap.apply ℝ F)
  exact (hc'.bilinear L hf.directional hS).congr
    (fun x hx ↦ direction_chain hS hf.value.smooth hU hg hm hx u)

end DirectionalBounds

end GPFilament.FarPhase
