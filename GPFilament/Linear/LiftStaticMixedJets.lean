/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticDirections
public import GPFilament.Linear.LiftData

/-! # The mixed jets that control variation of the axial phase -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

def axialDirection : Q → Q := fun _ ↦ (1,0)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem along_axialDirection_eq {f : Q → E} {s : ℝ} {y : ℝ²}
    (hf : DifferentiableAt ℝ f (s,y)) :
    along axialDirection f (s,y) = deriv (fun s ↦ f (s,y)) s := by
  have hp : HasDerivAt (fun s : ℝ ↦ (s,y)) (1,0) s :=
    (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
  exact (hf.hasFDerivAt.comp_hasDerivAt s hp).deriv.symm

theorem along_const_comm {v d : Q} {f : Q → E} {p : Q} (hf : ContDiffAt ℝ 2 f p) :
    along (fun _ ↦ v) (along (fun _ ↦ d) f) p =
      along (fun _ ↦ d) (along (fun _ ↦ v) f) p := by
  have h := along_comm (X := fun _ ↦ v) (Y := fun _ ↦ d) (differentiableAt_const _)
    (differentiableAt_const _) hf
  unfold along at h
  have h0 : fderiv ℝ (fun _ : Q ↦ v) p = 0 := congrFun (fderiv_const _) _
  have h1 : fderiv ℝ (fun _ : Q ↦ d) p = 0 := congrFun (fderiv_const _) _
  rw [h0,h1] at h
  change _ - _ = fderiv ℝ f p ((0 : Q) - 0) at h
  rw [sub_self,map_zero] at h
  exact sub_eq_zero.mp h

theorem tubeJet_axial_normal_one {T : ℝ} {F : ℝ → ℝ² → ℝ → E} {s t : ℝ}
    {y v : ℝ²} (hF : ContDiffAt ℝ ∞ (fun p : Q ↦ F p.1 p.2 t) (s,y)) :
    fderiv ℝ (fun z ↦ deriv (fun u ↦ F u z t) s) y v =
      tubeJet T F 1 1 0 s y t (fun _ ↦ v) := by
  let f (p : Q) := F p.1 p.2 t
  let N := vertical v
  let A := axialDirection
  have hx : ∀ᶠ p in 𝓝 (s,y), DifferentiableAt ℝ f p :=
    ((hF.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun _ hp ↦
      hp.differentiableAt (by simp)
  have heA : along A f =ᶠ[𝓝 (s,y)] fun p ↦ deriv (fun u ↦ F u p.2 t) p.1 :=
    hx.mono fun p hp ↦ along_axialDirection_eq (s := p.1) (y := p.2) hp
  have heN : along N f =ᶠ[𝓝 (s,y)] fun p ↦ fderiv ℝ (fun z ↦ F p.1 z t) p.2 v :=
    hx.mono fun p hp ↦ along_vertical_eq (g := fun s y ↦ F s y t) (p := p) v hp
  have hN := along_smooth (X := N) (contDiffAt_const) hF
  have hA := along_smooth (X := A) (contDiffAt_const) hF
  have hy : (fun z ↦ along A f (s,z)) =ᶠ[𝓝 y] fun z ↦ deriv (fun u ↦ F u z t) s :=
    heA.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hS : (fun u ↦ along N f (u,y)) =ᶠ[𝓝 s] fun u ↦ fderiv ℝ (fun z ↦ F u z t) y v :=
    heN.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hl : fderiv ℝ (fun z ↦ deriv (fun u ↦ F u z t) s) y v = along N (along A f) (s,y) := by
    rw [← hy.fderiv_eq]
    exact (along_vertical_eq (g := fun s y ↦ along A f (s,y)) (p := (s,y)) v (hA.differentiableAt (by simp))).symm
  have hr : along A (along N f) (s,y) = deriv (fun u ↦ fderiv ℝ (fun z ↦ F u z t) y v) s := by
    rw [along_axialDirection_eq (hN.differentiableAt (by simp)),hS.deriv_eq]
  have hcomm : along N (along A f) (s,y) = along A (along N f) (s,y) :=
    along_const_comm (v := (0,v)) (d := (1,0)) (hF.of_le (by simp))
  rw [hl,hcomm,hr]
  let g (u : ℝ) := iteratedFDeriv ℝ 1 (fun z ↦ F u z t) y
  let L : (ℝ² [×1]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ (fun _ ↦ v)
  let J := ContinuousLinearMap.inr ℝ ℝ ℝ²
  let L₁ : (Q →L[ℝ] E) →L[ℝ] (ℝ² →L[ℝ] E) := ContinuousLinearMap.compL ℝ ℝ² Q E |>.flip J
  let L₂ := (continuousMultilinearCurryFin1 ℝ ℝ² E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heG : g =ᶠ[𝓝 s] fun u ↦ L₂ (L₁ (fderiv ℝ f (u,y))) := by
    have ht : Tendsto (fun u : ℝ ↦ (u,y)) (𝓝 s) (𝓝 (s,y)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hm := ht.eventually hx
    filter_upwards [hm] with u hu
    have hu' := (hu.hasFDerivAt.comp y (hasFDerivAt_prodMk_right u y)).fderiv
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_one_apply]
    change fderiv ℝ (fun z ↦ F u z t) y (v 0) = fderiv ℝ f (u,y) (0,v 0)
    exact congrArg (fun A : ℝ² →L[ℝ] E ↦ A (v 0)) hu'
  have hg : DifferentiableAt ℝ g s :=
    (L₂.differentiableAt.comp s (L₁.differentiableAt.comp s
      (((hF.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).comp s
        (differentiableAt_id.prodMk (differentiableAt_const y))))).congr_of_eventuallyEq heG
  have heq : (fun u ↦ fderiv ℝ (fun z ↦ F u z t) y v) = L ∘ g := by
    funext u
    exact (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := fun z ↦ F u z t) (x := y) (fun _ ↦ v)).symm
  rw [heq,(L.hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt).deriv]
  simp only [tubeJet,iteratedDerivWithin_zero,iteratedDeriv_one,L,g,
    ContinuousMultilinearMap.apply_apply]

theorem along_axialDirection_two_eq {f : Q → E} {s : ℝ} {y : ℝ²}
    (hf : ContDiffAt ℝ 2 f (s,y)) :
    along axialDirection (along axialDirection f) (s,y) =
      iteratedDeriv 2 (fun s ↦ f (s,y)) s := by
  have he : (fun u ↦ along axialDirection f (u,y)) =ᶠ[𝓝 s]
      fun u ↦ deriv (fun v ↦ f (v,y)) u := by
    have H := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)
    have hmap : Tendsto (fun u : ℝ ↦ (u,y)) (𝓝 s) (𝓝 (s,y)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hmap.eventually H] with u hu
    exact along_axialDirection_eq (hu.differentiableAt (by norm_num))
  have h : DifferentiableAt ℝ (along axialDirection f) (s,y) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply (g := axialDirection) contDiffAt_const).differentiableAt (by norm_num)
  rw [along_axialDirection_eq h,he.deriv_eq]
  have H := iteratedDeriv_succ (n := 1) (f := fun u ↦ f (u,y))
  rw [iteratedDeriv_one] at H
  exact (congrFun H s).symm

theorem along_vertical_comm_axial_two {f : Q → E} {p : Q} {v : ℝ²}
    (hf : ContDiffAt ℝ ∞ f p) :
    along (vertical v) (along axialDirection (along axialDirection f)) p =
      along axialDirection (along axialDirection (along (vertical v) f)) p := by
  let N := vertical v
  let A := axialDirection
  have hN : ContDiffAt ℝ ∞ N p := contDiffAt_const
  have hA : ContDiffAt ℝ ∞ A p := contDiffAt_const
  have hz : directionBracket N A = 0 := by
    funext p
    unfold directionBracket along N A vertical axialDirection
    simp
  have h := along_square_comm hN hA hf
  rw [hz] at h
  have hzero : along (0 : Q → Q) f = 0 := by funext p; simp [along]
  have hzero' : along (0 : Q → Q) (along A f) p = 0 := by simp [along]
  rw [hzero,hzero'] at h
  have hzero'' : along A (0 : Q → E) p = 0 := by unfold along; simp
  rw [hzero'',zero_add] at h
  exact sub_eq_zero.mp h

theorem tubeJet_axial_normal_two {T : ℝ} {F : ℝ → ℝ² → ℝ → E} {s t : ℝ}
    {y v : ℝ²} (hF : ContDiffAt ℝ ∞ (fun p : Q ↦ F p.1 p.2 t) (s,y)) :
    fderiv ℝ (fun z ↦ iteratedDeriv 2 (fun u ↦ F u z t) s) y v =
      tubeJet T F 1 2 0 s y t (fun _ ↦ v) := by
  let f (p : Q) := F p.1 p.2 t
  let N := vertical v
  let A := axialDirection
  have hs : ∀ᶠ p in 𝓝 (s,y), ContDiffAt ℝ 2 f p := (hF.of_le (by simp)).eventually (by norm_num)
  have heA : along A (along A f) =ᶠ[𝓝 (s,y)] fun p ↦ iteratedDeriv 2 (fun u ↦ F u p.2 t) p.1 := by
    filter_upwards [hs] with p hp
    exact along_axialDirection_two_eq (s := p.1) (y := p.2) hp
  have heN : along N f =ᶠ[𝓝 (s,y)] fun p ↦ fderiv ℝ (fun z ↦ F p.1 z t) p.2 v :=
    hs.mono fun p hp ↦ along_vertical_eq (g := fun s y ↦ F s y t) (p := p) v
      (hp.differentiableAt (by simp))
  have hN := (along_smooth (X := N) contDiffAt_const hF).of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hAA := along_smooth (X := A) contDiffAt_const
    (along_smooth (X := A) contDiffAt_const hF)
  have hy : (fun z ↦ along A (along A f) (s,z)) =ᶠ[𝓝 y]
      fun z ↦ iteratedDeriv 2 (fun u ↦ F u z t) s :=
    heA.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have hS : (fun u ↦ along N f (u,y)) =ᶠ[𝓝 s] fun u ↦ fderiv ℝ (fun z ↦ F u z t) y v :=
    heN.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hl : fderiv ℝ (fun z ↦ iteratedDeriv 2 (fun u ↦ F u z t) s) y v =
      along N (along A (along A f)) (s,y) := by
    rw [← hy.fderiv_eq]
    exact (along_vertical_eq (g := fun s y ↦ along A (along A f) (s,y)) (p := (s,y)) v
      (hAA.differentiableAt (by simp))).symm
  have hr : along A (along A (along N f)) (s,y) =
      iteratedDeriv 2 (fun u ↦ fderiv ℝ (fun z ↦ F u z t) y v) s := by
    rw [along_axialDirection_two_eq hN,hS.iteratedDeriv_eq 2]
  rw [hl,along_vertical_comm_axial_two hF,hr]
  let g (u : ℝ) := iteratedFDeriv ℝ 1 (fun z ↦ F u z t) y
  let L : (ℝ² [×1]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ (fun _ ↦ v)
  let J := ContinuousLinearMap.inr ℝ ℝ ℝ²
  let L₁ : (Q →L[ℝ] E) →L[ℝ] (ℝ² →L[ℝ] E) := ContinuousLinearMap.compL ℝ ℝ² Q E |>.flip J
  let L₂ := (continuousMultilinearCurryFin1 ℝ ℝ² E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heG : g =ᶠ[𝓝 s] fun u ↦ L₂ (L₁ (fderiv ℝ f (u,y))) := by
    have ht : Tendsto (fun u : ℝ ↦ (u,y)) (𝓝 s) (𝓝 (s,y)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hm := ht.eventually (hs.mono fun _ h ↦ h.differentiableAt (by simp))
    filter_upwards [hm] with u hu
    have hu' := (hu.hasFDerivAt.comp y (hasFDerivAt_prodMk_right u y)).fderiv
    apply ContinuousMultilinearMap.ext
    intro v
    rw [iteratedFDeriv_one_apply]
    change fderiv ℝ (fun z ↦ F u z t) y (v 0) = fderiv ℝ f (u,y) (0,v 0)
    exact congrArg (fun A : ℝ² →L[ℝ] E ↦ A (v 0)) hu'
  have hg : ContDiffAt ℝ 2 g s :=
    (L₂.contDiff.contDiffAt.comp s (L₁.contDiff.contDiffAt.comp s
      ((hF.fderiv_right (m := 2) (by norm_num)).comp s
        (contDiffAt_id.prodMk contDiffAt_const)))).congr_of_eventuallyEq heG
  have heq : (fun u ↦ fderiv ℝ (fun z ↦ F u z t) y v) = L ∘ g := by
    funext u
    exact (iteratedFDeriv_one_apply (𝕜 := ℝ) (f := fun z ↦ F u z t) (x := y) (fun _ ↦ v)).symm
  rw [heq]
  have hL : deriv (L ∘ g) =ᶠ[𝓝 s] fun u ↦ L (deriv g u) := by
    filter_upwards [hg.eventually (by norm_num)] with u hu
    exact (L.hasFDerivAt.comp_hasDerivAt u (hu.differentiableAt (by norm_num)).hasDerivAt).deriv
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,tubeJet,iteratedDerivWithin_zero]
  change deriv (deriv (L ∘ g)) s = L (deriv (deriv g) s)
  rw [hL.deriv_eq]
  have hd : DifferentiableAt ℝ (deriv g) s :=
    (((hg.fderiv_right (m := 1) (by norm_num)).clm_apply (g := fun _ ↦ (1 : ℝ))
      contDiffAt_const).differentiableAt (by norm_num))
  exact (L.hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv

end GPFilament.LiftStatic

end
