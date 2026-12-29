/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public noncomputable section

open Set Filter Function Metric Asymptotics
open scoped ContDiff Topology NNReal

namespace GPFilament.ZeroFamily

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem contraction_fixed {f : Y → Y} {r b : ℝ} (hb : 0 ≤ b) (hbr : 2*b < r)
    (hf : DifferentiableOn ℝ f (ball 0 r)) (h₀ : ‖f 0‖ ≤ b)
    (hd : ∀ y ∈ ball 0 r, ‖fderivWithin ℝ f (ball 0 r) y‖ ≤ 1/2) :
    ∃ z ∈ ball 0 r, ‖z‖ ≤ 2*b ∧ IsFixedPt f z ∧ ∀ y ∈ ball 0 r, IsFixedPt f y → y = z := by
  let S := closedBall (0:Y) (2*b)
  have hl := (convex_ball (0:Y) r).lipschitzOnWith_of_nnNorm_fderivWithin_le (C := (1/2:ℝ≥0))
    hf (by
      intro y hy
      exact_mod_cast hd y hy)
  have hs : S ⊆ ball 0 r := closedBall_subset_ball hbr
  have h0S : (0:Y) ∈ S := mem_closedBall_self (by positivity)
  have hm : MapsTo f S S := by
    intro y hy
    have H := hl.dist_le_mul y (hs hy) 0 (hs h0S)
    rw [dist_zero_right,dist_eq_norm] at H
    have H' := norm_add_le (f y - f 0) (f 0)
    rw [sub_add_cancel] at H'
    have hY : ‖y‖ ≤ 2*b := by simpa [S,mem_closedBall,dist_eq_norm] using hy
    rw [show (f y ∈ S) ↔ ‖f y‖ ≤ 2*b by simp [S,mem_closedBall,dist_eq_norm]]
    norm_num at H
    linarith
  have hc : ContractingWith (1/2 : ℝ≥0) (hm.restrict f S S) :=
    ⟨by norm_num,fun x y ↦ hl (hs x.2) (hs y.2)⟩
  obtain ⟨z,hz,hfix,_,_⟩ := ContractingWith.exists_fixedPoint' (isClosed_closedBall.isComplete)
    hm hc h0S (edist_ne_top _ _)
  refine ⟨z,hs hz,by simpa [S,mem_closedBall,dist_eq_norm] using hz,hfix,?_⟩
  intro y hy hfy
  have H := hl.dist_le_mul y hy z (hs hz)
  change f y = y at hfy
  change f z = z at hfix
  rw [hfy,hfix] at H
  apply dist_eq_zero.mp
  norm_num at H
  linarith [dist_nonneg (x := y) (y := z)]

def fixedSlope (L : X × Y →L[ℝ] Y) : X →L[ℝ] Y :=
  (Ring.inverse (1 - L.comp (ContinuousLinearMap.inr ℝ X Y))).comp
    (L.comp (ContinuousLinearMap.inl ℝ X Y))

theorem fixedSlope_smooth :
    ContDiffOn ℝ ∞ (fixedSlope (X := X) (Y := Y))
      {L | ‖L.comp (ContinuousLinearMap.inr ℝ X Y)‖ < 1} := by
  let R (L : X × Y →L[ℝ] Y) := L.comp (ContinuousLinearMap.inr ℝ X Y)
  let A (L : X × Y →L[ℝ] Y) := L.comp (ContinuousLinearMap.inl ℝ X Y)
  have hr : ContDiff ℝ ∞ R := contDiff_id.clm_comp contDiff_const
  have ha : ContDiff ℝ ∞ A := contDiff_id.clm_comp contDiff_const
  apply ContDiffOn.clm_comp _ ha.contDiffOn
  intro L hL
  have hU : IsUnit (1 - R L) := (Units.oneSub _ hL).isUnit
  obtain ⟨u,hu⟩ := hU
  have h := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu] at h
  exact h.comp_contDiffWithinAt L (contDiff_const.sub hr).contDiffWithinAt

theorem fixedSlope_eq (L : X × Y →L[ℝ] Y)
    (hL : ‖L.comp (ContinuousLinearMap.inr ℝ X Y)‖ < 1) (x : X) :
    L (x,fixedSlope L x) = fixedSlope L x := by
  let N := L.comp (ContinuousLinearMap.inr ℝ X Y)
  let B := L.comp (ContinuousLinearMap.inl ℝ X Y)
  have hU : IsUnit (1-N) := (Units.oneSub _ hL).isUnit
  have he := congrArg (fun A : Y →L[ℝ] Y ↦ A (B x)) (Ring.mul_inverse_cancel _ hU)
  change (1-N) (fixedSlope L x) = B x at he
  change fixedSlope L x - L (0,fixedSlope L x) = L (x,0) at he
  rw [show (x,fixedSlope L x) = (x,0)+(0,fixedSlope L x) by simp,map_add]
  rw [← he, sub_add_cancel]

theorem fixed_hasFDeriv {S : Set X} {D : Set Y} (hD : IsOpen D)
    {F : X × Y → Y} {ζ : X → Y} (hζ : MapsTo ζ S D)
    (hfix : ∀ x ∈ S, F (x,ζ x) = ζ x)
    (hc : ∀ x ∈ S, ∀ y ∈ D, ∀ z ∈ D, ‖F (x,y) - F (x,z)‖ ≤ (1/2:ℝ)*‖y-z‖)
    {x : X} (hx : x ∈ S) {L : X × Y →L[ℝ] Y}
    (hL : HasFDerivWithinAt F L (S ×ˢ D) (x,ζ x))
    (hN : ‖L.comp (ContinuousLinearMap.inr ℝ X Y)‖ < 1) :
    HasFDerivWithinAt ζ (fixedSlope L) S x := by
  let B := fixedSlope L
  let g (t : X) := ζ x + B (t-x)
  let A : X →L[ℝ] X × Y := (ContinuousLinearMap.id ℝ X).prod B
  have hg : HasFDerivAt g B x := by
    exact (B.hasFDerivAt.comp x ((ContinuousLinearMap.id ℝ X).hasFDerivAt.sub_const x)).const_add _
  have hgx : g x = ζ x := by simp [g]
  have hOpen : IsOpen (g ⁻¹' D) := hD.preimage (by unfold g; fun_prop)
  have hlocal : g ⁻¹' D ∈ 𝓝 x := hOpen.mem_nhds (by simpa only [mem_preimage,hgx] using hζ hx)
  let S' := S ∩ g ⁻¹' D
  have hS' : S' =ᶠ[𝓝 x] S := by
    filter_upwards [hlocal] with t ht
    simp [S',ht]
  have hG : HasFDerivWithinAt (fun t ↦ (t,g t)) A S' x :=
    (hasFDerivAt_id x).hasFDerivWithinAt.prodMk hg.hasFDerivWithinAt
  have he : L.comp A = B := by
    ext t
    exact fixedSlope_eq L hN t
  have hL' : HasFDerivWithinAt F L (S ×ˢ D) (x,g x) := by rwa [hgx]
  have hgMap : MapsTo (fun t ↦ (t,g t)) S' (S ×ˢ D) := fun _ ht ↦ ⟨ht.1,ht.2⟩
  have hF := hL'.comp x hG hgMap
  rw [he] at hF
  have hR := hF.sub hg.hasFDerivWithinAt
  rw [sub_self,hasFDerivWithinAt_iff_isLittleO] at hR
  simp only [zero_apply,sub_zero] at hR
  rw [hasFDerivWithinAt_iff_isLittleO]
  apply IsLittleO.of_bound
  intro c hc₀
  have hRl := hR.bound (half_pos hc₀)
  rw [show 𝓝[S'] x = 𝓝[S] x from nhdsWithin_eq_iff_eventuallyEqSet.mpr hS'] at hRl
  filter_upwards [hRl,(show ∀ᶠ t in 𝓝[S] x, t ∈ S from eventually_mem_nhdsWithin), eventually_nhdsWithin_of_eventually_nhds hlocal] with t ht htS htD
  have H := norm_add_le (F (t,ζ t) - F (t,g t)) (F (t,g t) - g t)
  rw [sub_add_sub_cancel,hfix t htS] at H
  have H' := hc t htS (ζ t) (hζ htS) (g t) htD
  rw [hfix t htS] at H'
  change ‖F (t,g t)-g t - (F (x,g x)-g x)‖ ≤ _ at ht
  rw [hgx,hfix x hx,sub_self,sub_zero] at ht
  rw [sub_sub]
  change ‖ζ t - g t‖ ≤ _
  linarith

theorem fixed_smooth {S : Set X} {D : Set Y} (hS : UniqueDiffOn ℝ S) (hD : IsOpen D)
    {F : X × Y → Y} (hF : ContDiffOn ℝ ∞ F (S ×ˢ D))
    {ζ : X → Y} (hζ : MapsTo ζ S D)
    (hfix : ∀ x ∈ S, F (x,ζ x) = ζ x)
    (hc : ∀ x ∈ S, ∀ y ∈ D, ∀ z ∈ D, ‖F (x,y) - F (x,z)‖ ≤ (1/2:ℝ)*‖y-z‖)
    (hN : ∀ p ∈ S ×ˢ D,
      ‖(fderivWithin ℝ F (S ×ˢ D) p).comp (ContinuousLinearMap.inr ℝ X Y)‖ < 1) :
    ContDiffOn ℝ ∞ ζ S := by
  let L (x : X) := fderivWithin ℝ F (S ×ˢ D) (x,ζ x)
  have hd (x : X) (hx : x ∈ S) : HasFDerivWithinAt ζ (fixedSlope (L x)) S x :=
    fixed_hasFDeriv hD hζ hfix hc hx
      ((hF.differentiableOn (by simp)) _ ⟨hx,hζ hx⟩).hasFDerivWithinAt (hN _ ⟨hx,hζ hx⟩)
  have he : EqOn (fderivWithin ℝ ζ S) (fixedSlope ∘ L) S :=
    fun x hx ↦ (hd x hx).fderivWithin (hS x hx)
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr fun x hx ↦ (hd x hx).continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderivWithin hS]
    refine ⟨fun x hx ↦ (hd x hx).differentiableWithinAt,by simp,?_⟩
    have hL : ContDiffOn ℝ n L S :=
      ((hF.fderivWithin (hS.prod hD.uniqueDiffOn) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).of_le
        (by simp : (n:ℕ∞ω) ≤ ∞)).comp (contDiffOn_id.prodMk ih) (fun x hx ↦ ⟨hx,hζ hx⟩)
    exact (((fixedSlope_smooth (X := X) (Y := Y)).of_le (by simp : (n:ℕ∞ω) ≤ ∞)).comp hL
      (fun x hx ↦ hN _ ⟨hx,hζ hx⟩)).congr he

end GPFilament.ZeroFamily
