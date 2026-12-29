/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.CircleMaps
public import GPFilament.Phase.Quantitative
import Mathlib.Analysis.Normed.Group.AddCircle

/-! # Smooth families of translates in the sup norm -/

@[expose] public noncomputable section

open Set Metric Function Filter Asymptotics
open scoped ContDiff Topology NNReal

set_option maxSynthPendingDepth 4

namespace GPFilament.MotionTaylor

open PhaseKernel

universe w

variable {P E : Type w} {X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {L : ℝ} [Fact (0 < L)] {K : Set P}

abbrev Domain (K : Set P) : Set (ℝ × P) := univ ×ˢ K

def shift (a : ℝ) (x : ℝ × P) : ℝ × P := (a+x.1,x.2)

def circleFamily (L : ℝ) (f : ℝ × P → E) (x : ℝ × P) : C(AddCircle L,E) :=
  toCircle L fun t ↦ f (shift t x)

def PeriodicFamily (L : ℝ) (K : Set P) (f : ℝ × P → E) : Prop :=
  ∀ v ∈ K, Periodic (fun s ↦ f (s,v)) L

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem shift_mem (a : ℝ) {x : ℝ × P} (hx : x ∈ Domain K) :
    shift a x ∈ Domain K := ⟨mem_univ _,hx.2⟩

theorem slice_smooth {f : ℝ × P → E} (hs : ContDiffOn ℝ ∞ f (Domain K))
    {v : P} (hv : v ∈ K) : ContDiff ℝ ∞ (fun t ↦ f (t,v)) :=
  contDiffOn_univ.mp (hs.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun t _ ↦ ⟨mem_univ t,hv⟩))

omit [NormedSpace ℝ E] [Fact (0 < L)] [NormedSpace ℝ P] in
theorem circleFamily_apply {f : ℝ × P → E} (hs : ContinuousOn f (Domain K)) (hp : PeriodicFamily L K f)
    {x : ℝ × P} (hx : x ∈ Domain K) (t : ℝ) :
    circleFamily L f x (t : AddCircle L) = f (shift t x) := by
  apply toCircle_apply
  · exact hs.comp_continuous ((continuous_id.add continuous_const).prodMk continuous_const)
      (fun t ↦ shift_mem t hx)
  · intro s
    exact (by simpa only [shift,add_right_comm] using hp x.2 hx.2 (s+x.1))

def restrictPeriod (L : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (0 < L)] : C(AddCircle L,E) →L[ℝ] C(Icc (0:ℝ) L,E) :=
  ContinuousMap.compCLM ℝ E ⟨fun t ↦ ((t.val : ℝ) : AddCircle L),continuous_quotient_mk'.comp continuous_subtypeVal⟩

theorem restrictPeriod_norm (f : C(AddCircle L,E)) : ‖restrictPeriod L E f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr (fun t ↦ f.norm_coe_le_norm _)
  · apply (ContinuousMap.norm_le _ (norm_nonneg (restrictPeriod L E f))).mpr
    intro x
    obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico x
    exact (restrictPeriod L E f).norm_coe_le_norm (⟨t,Ico_subset_Icc_self ht⟩ : Icc (0:ℝ) L)

omit [NormedSpace ℝ P] in
/-- Continuity of the lift follows from joint continuity on a compact period. -/
theorem circleFamily_continuousOn {f : ℝ × P → E} (hs : ContinuousOn f (Domain K))
    (hp : PeriodicFamily L K f) : ContinuousOn (circleFamily L f) (Domain K) := by
  let G := fun x : ℝ × P ↦ restrictPeriod L E (circleFamily L f x)
  have hG : ContinuousOn G (Domain K) := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry G
    have hm : MapsTo (fun p : (ℝ × P) × Icc (0:ℝ) L ↦ shift p.2.val p.1)
        (Domain K ×ˢ univ) (Domain K) := fun p hp ↦ shift_mem p.2.val hp.1
    refine (hs.comp ?_ hm).congr ?_
    · exact (((continuous_subtypeVal.comp continuous_snd).add continuous_fst.fst).prodMk continuous_fst.snd).continuousOn
    · exact fun p hmem ↦ circleFamily_apply hs hp hmem.1 p.2.val
  have hIso : Isometry (restrictPeriod L E) :=
    AddMonoidHomClass.isometry_of_norm _ restrictPeriod_norm
  exact hIso.isEmbedding.continuousOn_iff.mpr hG

def circleLinear (L : ℝ) (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (0 < L)] :
    C(AddCircle L,X →L[ℝ] E) →L[ℝ] (X →L[ℝ] C(AddCircle L,E)) :=
  let A (D : C(AddCircle L,X →L[ℝ] E)) : X →ₗ[ℝ] C(AddCircle L,E) :=
    { toFun := fun x ↦ ⟨fun s ↦ D s x, (ContinuousLinearMap.apply ℝ E x).continuous.comp D.continuous⟩
      map_add' := fun x y ↦ by ext s; exact map_add (D s) x y
      map_smul' := fun c x ↦ by ext s; exact map_smul (D s) c x }
  have hA (D : C(AddCircle L,X →L[ℝ] E)) (x : X) : ‖A D x‖ ≤ ‖D‖ * ‖x‖ :=
    (ContinuousMap.norm_le _ (by positivity)).mpr fun s ↦
      ((D s).le_opNorm x).trans (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm s) (norm_nonneg x))
  let B (D : C(AddCircle L,X →L[ℝ] E)) := (A D).mkContinuous ‖D‖ (hA D)
  let C₁ : C(AddCircle L,X →L[ℝ] E) →ₗ[ℝ] (X →L[ℝ] C(AddCircle L,E)) :=
    { toFun := B
      map_add' := fun D F ↦ by ext x s; rfl
      map_smul' := fun c D ↦ by ext x s; rfl }
  have hC (D : C(AddCircle L,X →L[ℝ] E)) : ‖C₁ D‖ ≤ 1 * ‖D‖ := by
    rw [one_mul]
    exact LinearMap.mkContinuous_norm_le (A D) (norm_nonneg D) (hA D)
  C₁.mkContinuous 1 hC

theorem circleLinear_apply (D : C(AddCircle L,X →L[ℝ] E)) (x : X) (s : AddCircle L) :
    circleLinear L X E D x s = D s x := rfl

theorem circleLinear_norm_le : ‖circleLinear L X E‖ ≤ 1 := by
  unfold circleLinear
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem hasFDeriv_shift (a : ℝ) (x : ℝ × P) :
    HasFDerivAt (shift a) (ContinuousLinearMap.id ℝ (ℝ × P)) x := by
  have H := (hasFDerivAt_id (𝕜 := ℝ) x).const_add ((a,0) : ℝ × P)
  convert H using 1
  funext y
  exact Prod.ext rfl (zero_add y.2).symm

omit [Fact (0 < L)] in
theorem fderiv_periodic {f : ℝ × P → E} (hK : UniqueDiffOn ℝ K)
    (hs : ContDiffOn ℝ ∞ f (Domain K)) (hp : PeriodicFamily L K f) :
    PeriodicFamily L K (fderivWithin ℝ f (Domain K)) := by
  intro v hv s
  let x := (s,v)
  have hx : x ∈ Domain K := ⟨mem_univ _,hv⟩
  have huv := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hK
  have he : EqOn (f ∘ shift L) f (Domain K) := fun y hy ↦ by
    change f (L+y.1,y.2) = f (y.1,y.2)
    rw [add_comm]
    exact hp y.2 hy.2 y.1
  have hd := ((hs (shift L x) (shift_mem _ hx)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hh := (hd.comp x (hasFDeriv_shift L x).hasFDerivWithinAt (fun _ hx ↦ shift_mem L hx)).fderivWithin (huv x hx)
  rw [ContinuousLinearMap.comp_id,fderivWithin_congr he (he hx)] at hh
  simpa only [x,shift,add_comm L] using hh.symm

/-- The derivative of the lift is the pointwise derivative, with a uniform remainder on the circle. -/
theorem circleFamily_deriv {f : ℝ × P → E} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    (hs : ContDiffOn ℝ ∞ f (Domain K)) (hp : PeriodicFamily L K f)
    {x : ℝ × P} (hx : x ∈ Domain K) :
    HasFDerivWithinAt (circleFamily L f)
      (circleLinear L (ℝ × P) E (circleFamily L (fderivWithin ℝ f (Domain K)) x)) (Domain K) x := by
  let S := Domain K
  let D := fderivWithin ℝ f S
  let G := circleFamily L D
  have hSu : UniqueDiffOn ℝ S := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hKu
  have hDc : ContinuousOn D S := hs.continuousOn_fderivWithin hSu (by simp)
  have hDp := fderiv_periodic hKu hs hp
  have hG := circleFamily_continuousOn hDc hDp x hx
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  rw [Metric.continuousWithinAt_iff] at hG
  obtain ⟨δ,hδ,hGδ⟩ := hG ε hε
  let V := S ∩ ball x δ
  have hV : Convex ℝ V := (convex_univ.prod hK).inter (convex_ball _ _)
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds x hδ)] with y hy hyδ
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro a
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico a
  have hDer (z : ℝ × P) (hz : z ∈ V) :
      HasFDerivWithinAt (f ∘ shift t) (D (shift t z)) V z := by
    have H := ((hs (shift t z) (shift_mem _ hz.1)).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hm : MapsTo (shift t) V S := fun p hp ↦ shift_mem t hp.1
    simpa only [ContinuousLinearMap.comp_id] using
      H.comp z (hasFDeriv_shift t z).hasFDerivWithinAt hm
  have hLe (z : ℝ × P) (hz : z ∈ V) : ‖D (shift t z) - D (shift t x)‖ ≤ ε := by
    have H := (G z-G x).norm_coe_le_norm (t : AddCircle L)
    change ‖G z (t : AddCircle L) - G x (t : AddCircle L)‖ ≤ ‖G z-G x‖ at H
    rw [circleFamily_apply hDc hDp hz.1, circleFamily_apply hDc hDp hx] at H
    exact H.trans ((by simpa only [dist_eq_norm] using hGδ hz.1 (mem_ball.mp hz.2)) : ‖G z-G x‖ < ε).le
  have H := hV.norm_image_sub_le_of_norm_hasFDerivWithin_le' hDer hLe
    ⟨hx,mem_ball_self hδ⟩ ⟨hy,hyδ⟩
  change ‖circleFamily L f y _ - circleFamily L f x _ -
      circleLinear L (ℝ × P) E (G x) (y-x) _‖ ≤ _
  rw [circleLinear_apply, circleFamily_apply hs.continuousOn hp hy,
    circleFamily_apply hs.continuousOn hp hx, show G x (t : AddCircle L) = D (shift t x) from circleFamily_apply hDc hDp hx t]
  exact H

theorem circleFamily_smooth {f : ℝ × P → E} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    (hs : ContDiffOn ℝ ∞ f (Domain K)) (hp : PeriodicFamily L K f) :
    ContDiffOn ℝ ∞ (circleFamily L f) (Domain K) := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing E with
  | zero => exact contDiffOn_zero.mpr (circleFamily_continuousOn hs.continuousOn hp)
  | succ n ih =>
    have hSu := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hKu
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hSu]
    refine ⟨fun x hx ↦ (circleFamily_deriv hK hKu hs hp hx).differentiableWithinAt,by simp,?_⟩
    let D := fderivWithin ℝ f (Domain K)
    have hD : ContDiffOn ℝ (n : ℕ∞ω) (circleFamily L D) (Domain K) :=
      ih (hs.fderivWithin hSu (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)) (fderiv_periodic hKu hs hp)
    have he : EqOn (fderivWithin ℝ (circleFamily L f) (Domain K))
        ((circleLinear L (ℝ × P) E) ∘ circleFamily L D) (Domain K) :=
      fun x hx ↦ (circleFamily_deriv hK hKu hs hp hx).fderivWithin (hSu x hx)
    exact ((circleLinear L (ℝ × P) E).contDiff.comp_contDiffOn hD).congr he

/-- Lifting does not increase the joint derivative bounds. -/
theorem circleFamily_bound {f : ℝ × P → E} (hK : Convex ℝ K) (hKu : UniqueDiffOn ℝ K)
    {n : ℕ} {B : ℝ} (hf : JetBound n (Domain K) f B) (hp : PeriodicFamily L K f) :
    JetBound n (Domain K) (circleFamily L f) B := by
  have hSu := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hKu
  refine ⟨hf.nonneg,circleFamily_smooth hK hKu hf.smooth hp,?_⟩
  intro j hj x hx
  induction j generalizing E n with
  | zero =>
    rw [norm_iteratedFDerivWithin_zero]
    apply (ContinuousMap.norm_le _ hf.nonneg).mpr
    intro a
    obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico a
    rw [circleFamily_apply hf.smooth.continuousOn hp hx]
    simpa only [norm_iteratedFDerivWithin_zero] using hf.bound 0 (Nat.zero_le _) _ (shift_mem t hx)
  | succ j ih =>
    let D := fderivWithin ℝ f (Domain K)
    have hD : JetBound j (Domain K) D B := by
      refine ⟨hf.nonneg,hf.smooth.fderivWithin hSu (by simp),?_⟩
      intro i hi y hy
      rw [norm_iteratedFDerivWithin_fderivWithin hSu hy]
      exact hf.bound (i+1) (by omega) y hy
    have hpD := fderiv_periodic hKu hf.smooth hp
    rw [← norm_iteratedFDerivWithin_fderivWithin hSu hx]
    have he : EqOn (fderivWithin ℝ (circleFamily L f) (Domain K))
        ((circleLinear L (ℝ × P) E) ∘ circleFamily L D) (Domain K) :=
      fun x hx ↦ (circleFamily_deriv hK hKu hf.smooth hp hx).fderivWithin (hSu x hx)
    rw [he.iteratedFDerivWithin j hx,
      (circleLinear L (ℝ × P) E).iteratedFDerivWithin_comp_left
        (circleFamily_smooth hK hKu hD.smooth hpD x hx) hSu hx (by simp : (j:ℕ∞ω) ≤ ∞)]
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) circleLinear_norm_le |>.trans (ih hD hpD le_rfl))

end GPFilament.MotionTaylor
