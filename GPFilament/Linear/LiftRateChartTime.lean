/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticDirections
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The material derivative of a spatial directional derivative in a chart -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftStatic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {D : Set E}

private theorem chart_space_eq (_hT : 0 < T) (hD : IsOpen D) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T)) {x : E} (hx : x ∈ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) (v : E) :
    fderivWithin ℝ (uncurry f) (D ×ˢ Icc 0 T) (x,t) (v,0) = fderiv ℝ (fun u ↦ f u t) x v := by
  have hw := ((hf (x,t) ⟨hx,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hl := (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).hasFDerivWithinAt (s := D)
  have hMap : MapsTo (fun u : E ↦ (u,t)) D (D ×ˢ Icc 0 T) := fun u hu ↦ ⟨hu,ht⟩
  have h := hw.comp x hl hMap
  have h' := (h.hasFDerivAt (hD.mem_nhds hx)).fderiv
  change fderiv ℝ (fun u ↦ f u t) x = _ at h'
  exact (congrArg (fun A : E →L[ℝ] F ↦ A v) h').symm

private theorem chart_time_eq (hT : 0 < T) (_hD : IsOpen D) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T)) {x : E} (hx : x ∈ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    fderivWithin ℝ (uncurry f) (D ×ˢ Icc 0 T) (x,t) (0,1) = derivWithin (f x) (Icc 0 T) t := by
  have hw := ((hf (x,t) ⟨hx,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((hw.comp_hasDerivWithinAt t h.hasDerivWithinAt
    (fun _ hv ↦ ⟨hx,hv⟩)).derivWithin (uniqueDiffOn_Icc hT t ht)).symm

theorem chart_time_smooth (hT : 0 < T) (hD : IsOpen D) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun w : E × ℝ ↦ derivWithin (f w.1) (Icc 0 T) w.2) (D ×ˢ Icc 0 T) := by
  have h := (ContinuousLinearMap.apply ℝ F ((0,1) : E × ℝ)).contDiff.comp_contDiffOn
    (hf.fderivWithin (hD.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) (by simp : (∞:ℕ∞ω)+1 ≤ ∞))
  exact h.congr (fun w hw ↦ (chart_time_eq hT hD hf hw.1 hw.2).symm)

theorem chart_space_smooth (hT : 0 < T) (hD : IsOpen D) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun w : E × ℝ ↦ fderiv ℝ (fun u ↦ f u w.2) w.1) (D ×ˢ Icc 0 T) := by
  let L : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have h := L.contDiff.comp_contDiffOn
    (hf.fderivWithin (hD.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) (by simp : (∞:ℕ∞ω)+1 ≤ ∞))
  refine h.congr (fun w hw ↦ ?_)
  ext v
  exact (chart_space_eq hT hD hf hw.1 hw.2 v).symm

theorem chart_along_smooth (hT : 0 < T) (hD : IsOpen D) {f : E → ℝ → F} {X : E → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T))
    (hX : ContDiffOn ℝ ∞ (uncurry X) (D ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (uncurry (fun x r ↦ along (X · r) (f · r) x)) (D ×ˢ Icc 0 T) :=
  (chart_space_smooth hT hD hf).clm_apply hX

theorem chart_time_fderiv (hT : 0 < T) (hD : IsOpen D) {f : E → ℝ → F}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T)) {x : E} (hx : x ∈ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ fderiv ℝ (f · r) x)
      (fderiv ℝ (fun u ↦ derivWithin (f u) (Icc 0 T) t) x) (Icc 0 T) t := by
  let S := Icc 0 T
  let U := D ×ˢ S
  let F₁ := fderivWithin ℝ (uncurry f) U
  let F₂ := fderivWithin ℝ F₁ U
  let v : E × ℝ := (0,1)
  let p := (x,t)
  have hu := hD.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)
  have hp : p ∈ U := ⟨hx,ht⟩
  have hF := hf.fderivWithin hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  have hP : p ∈ closure (interior U) := by
    rw [show U = D ×ˢ Icc 0 T from rfl,interior_prod_eq,hD.interior_eq,interior_Icc,closure_prod_eq,
      closure_Ioo hT.ne]
    exact ⟨subset_closure hx,ht⟩
  have hSym := (hf p hp).isSymmSndFDerivWithinAt (by simp) hu hP hp
  have hF' := ((hF p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  let L : ((E × ℝ) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) F).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have hTime := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h' : HasDerivWithinAt (fun r ↦ L (F₁ (x,r))) (L (F₂ p v)) S t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hF'.comp_hasDerivWithinAt t hTime.hasDerivWithinAt
      (fun r hr ↦ ⟨hx,hr⟩))
  have hEq (r : ℝ) (hr : r ∈ S) : fderiv ℝ (f · r) x = L (F₁ (x,r)) := by
    ext u
    exact (chart_space_eq hT hD hf hx hr u).symm
  refine (h'.congr hEq (hEq t ht)).congr_deriv ?_
  let H₁ : E →L[ℝ] F := (F₂ p).comp (ContinuousLinearMap.inl ℝ E ℝ) |> (ContinuousLinearMap.apply ℝ F v).comp
  have hMap : MapsTo (fun u : E ↦ (u,t)) D U := fun _ h ↦ ⟨h,ht⟩
  have hSpace := (hF'.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).hasFDerivWithinAt hMap).hasFDerivAt (hD.mem_nhds hx)
  have hA := ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x hSpace).fderiv
  have hA' : fderiv ℝ (fun u ↦ F₁ (u,t) v) x = H₁ := hA
  have hEq' : (fun u ↦ derivWithin (f u) S t) =ᶠ[𝓝 x] fun u ↦ F₁ (u,t) v := by
    filter_upwards [hD.mem_nhds hx] with u hu
    exact (chart_time_eq hT hD hf hu ht).symm
  rw [hEq'.fderiv_eq,hA']
  ext u
  exact hSym v (u,0)

theorem chart_time_along (hT : 0 < T) (hD : IsOpen D) {f : E → ℝ → F} {X : E → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (D ×ˢ Icc 0 T)) {x : E} (hx : x ∈ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) {z : E} (hX : HasDerivWithinAt (X x) z (Icc 0 T) t) :
    HasDerivWithinAt (fun r ↦ along (X · r) (f · r) x)
      (along (X · t) (fun u ↦ derivWithin (f u) (Icc 0 T) t) x+fderiv ℝ (f · t) x z) (Icc 0 T) t := by
  have h := (chart_time_fderiv hT hD hf hx ht).clm_apply hX
  simpa only [along,add_comm] using h

end GPFilament.LiftRate

end
