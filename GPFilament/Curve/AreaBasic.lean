/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ParametricIntegral
public import GPFilament.Curve.FinitePartIdentities

/-! # Calculus for the vector area of a moving closed curve -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

namespace Area

theorem cross_cross (u v w : ℝ³) :
    Field.cross (Field.cross u v) w = ⟪u,w⟫_ℝ • v - ⟪v,w⟫_ℝ • u := by
  apply WithLp.ofLp_injective
  simpa only [Field.cross_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_smul,
    PiLp.inner_apply, Real.inner_apply, dotProduct, mul_comm] using
    cross_cross_eq_smul_sub_smul u.ofLp v.ofLp w.ofLp

theorem periodic_deriv {f : ℝ → ℝ³} {L : ℝ} (hf : Periodic f L) : Periodic (deriv f) L :=
  fun s ↦ (deriv_comp_add_const f L s).symm.trans (congrArg (fun g ↦ deriv g s) (funext hf))

theorem integral_deriv_periodic {f : ℝ → ℝ³} {L : ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) :
    (∫ s in (0:ℝ)..L, deriv f s) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ ((hf.differentiable (by simp)) s).hasDerivAt)
    ((Field.smooth_deriv hf).continuous.intervalIntegrable _ _)]
  simpa only [zero_add, sub_eq_zero] using hp 0

private theorem int_deriv_of_lt {T a b : ℝ} (hT : 0 < T) (hab : a < b)
    {F : ℝ → ℝ → ℝ³} (hf : ContDiffOn ℝ ∞ (uncurry F) (Icc 0 T ×ˢ Icc a b))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ s in a..b, F t s)
      (∫ s in a..b, derivWithin (F · s) (Icc 0 T) t) (Icc 0 T) t := by
  let S := Icc (0:ℝ) T
  have hu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc hT
  have hu' : UniqueDiffOn ℝ (S ∩ univ) := by simpa only [inter_univ] using hu
  have ht' : t ∈ S ∩ univ := ⟨ht,mem_univ _⟩
  have hf' : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ univ) ×ˢ Icc a b) := by
    simpa only [inter_univ] using hf
  have H := PhaseKernel.interval_integral_contDiffOn (convex_Icc 0 T) isOpen_univ hu' hab hf'
  have HD := PhaseKernel.interval_integral_iterated (convex_Icc 0 T) isOpen_univ hu' hab
    (hf'.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)) ht'
  rw [inter_univ] at H HD
  let ev : (ℝ [×1]→L[ℝ] ℝ³) →L[ℝ] ℝ³ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ³ (fun _ ↦ 1)
  have he := congrArg (fun f ↦ ev f) HD
  have hi : IntervalIntegrable (fun s ↦ iteratedFDerivWithin ℝ 1 (F · s) S t) volume a b := by
    let B : ((ℝ × ℝ) [×1]→L[ℝ] ℝ³) →L[ℝ] (ℝ [×1]→L[ℝ] ℝ³) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ)
    have hsu := hu.prod (uniqueDiffOn_Icc hab)
    have hc := (B.continuous.comp_continuousOn (PhaseKernel.iterated_smooth hsu hf 1).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun s : ℝ ↦ (t,s)) (Icc a b) (S ×ˢ Icc a b) from fun _ hs ↦ ⟨ht,hs⟩)
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    refine hc.congr ?_
    intro s hs
    change iteratedFDerivWithin ℝ 1 (F · s) S t =
      (iteratedFDerivWithin ℝ 1 (uncurry F) (S ×ˢ Icc a b) (t,s)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ ℝ ℝ)
    exact PhaseKernel.affine_iterated (PhaseKernel.freezeRight s) hsu hu
      (fun _ hx ↦ ⟨hx,hs⟩) ht (hf.of_le (by simp))
  rw [← ev.intervalIntegral_comp_comm hi] at he
  have hD (f : ℝ → ℝ³) : ev (iteratedFDerivWithin ℝ 1 f S t) = derivWithin f S t := by
    change iteratedFDerivWithin ℝ 1 f S t (fun _ ↦ 1) = derivWithin f S t
    rw [iteratedFDerivWithin_one_apply (hu t ht),derivWithin]
  change ev (iteratedFDerivWithin ℝ 1 _ S t) = ∫ s in a..b, ev (iteratedFDerivWithin ℝ 1 (F · s) S t) at he
  simp only [hD] at he
  rw [← he]
  exact ((H.differentiableOn (by simp)) t ht).hasDerivWithinAt

private theorem int_deriv {T a b : ℝ} (hT : 0 < T) {F : ℝ → ℝ → ℝ³}
    (hf : ContDiffOn ℝ ∞ (uncurry F) (Icc 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ s in a..b, F t s)
      (∫ s in a..b, derivWithin (F · s) (Icc 0 T) t) (Icc 0 T) t := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact int_deriv_of_lt hT hab (hf.mono (fun _ hx ↦ ⟨hx.1,mem_univ _⟩)) ht
  · simpa only [intervalIntegral.integral_same] using hasDerivWithinAt_const t (Icc 0 T) (0:ℝ³)
  · have H := (int_deriv_of_lt hT hab (hf.mono (fun _ hx ↦ ⟨hx.1,mem_univ _⟩)) ht).neg
    have H' : (-(fun t ↦ ∫ s in b..a, F t s)) = fun t ↦ ∫ s in a..b, F t s := by
      funext t
      exact (intervalIntegral.integral_symm (a := b) (b := a) (f := fun s ↦ F t s)).symm
    rw [H',← intervalIntegral.integral_symm] at H
    exact H

private theorem slice_deriv {T : ℝ} {F : ℝ → ℝ → ℝ³}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    HasDerivWithinAt (F s) (derivWithin (F s) (Icc 0 T) t) (Icc 0 T) t := by
  have H : ContDiffOn ℝ ∞ (F s) (Icc 0 T) :=
    hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ ht ↦ ⟨mem_univ s,ht⟩)
  exact ((H.differentiableOn (by simp)) t ht).hasDerivWithinAt

private theorem cross_ibp {L : ℝ} {c v : ℝ → ℝ³}
    (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) (hp : Periodic c L) (hq : Periodic v L) :
    (∫ s in (0:ℝ)..L, Field.cross (c s) (deriv v s)) =
      ∫ s in (0:ℝ)..L, Field.cross (v s) (deriv c s) := by
  have Hc : ContDiff ℝ ∞ (fun s ↦ Field.cross (c s) (v s)) :=
    (Field.cross.contDiff.comp hc).clm_apply hv
  have HD (s : ℝ) : HasDerivAt (fun s ↦ Field.cross (c s) (v s))
      (Field.cross (deriv c s) (v s) + Field.cross (c s) (deriv v s)) s :=
    ((Field.cross.hasFDerivAt.comp_hasDerivAt s ((hc.differentiable (by simp)) s).hasDerivAt).clm_apply
      ((hv.differentiable (by simp)) s).hasDerivAt)
  have hi : IntervalIntegrable (fun s ↦ Field.cross (v s) (deriv c s)) volume 0 L :=
    ((Field.cross.continuous.comp hv.continuous).clm_apply (Field.smooth_deriv hc).continuous).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s ↦ Field.cross (c s) (deriv v s)) volume 0 L :=
    ((Field.cross.continuous.comp hc.continuous).clm_apply (Field.smooth_deriv hv).continuous).intervalIntegrable _ _
  have H := integral_deriv_periodic Hc (show Periodic (fun s ↦ Field.cross (c s) (v s)) L from
    fun s ↦ by
      change Field.cross (c (s+L)) (v (s+L)) = _
      rw [hp s,hq s])
  have hD : deriv (fun s ↦ Field.cross (c s) (v s)) =
      fun s ↦ Field.cross (deriv c s) (v s) + Field.cross (c s) (deriv v s) :=
    funext fun s ↦ (HD s).deriv
  rw [hD] at H
  have HE : (fun s ↦ Field.cross (deriv c s) (v s) + Field.cross (c s) (deriv v s)) =
      fun s ↦ -Field.cross (v s) (deriv c s) + Field.cross (c s) (deriv v s) := by
    funext s
    rw [Field.cross_flip (deriv c s)]
  have hi' : IntervalIntegrable (fun s ↦ -Field.cross (v s) (deriv c s)) volume 0 L := hi.neg
  rw [HE,intervalIntegral.integral_add hi' hj,intervalIntegral.integral_neg] at H
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg,add_comm] using H)

end Area

/-- The vector area `½ ∮ γ × dγ` of a closed curve. -/
def vectorArea (L : ℝ) (γ : ℝ → ℝ³) : ℝ³ := (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..L, γ s ×ₑ deriv γ s

/-- The vector area changes by the normal velocity only. -/
theorem hasDerivWithinAt_vectorArea {L T : ℝ} (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (γ · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ vectorArea L (γ · t))
      (∫ s in (0 : ℝ)..L, derivWithin (γ s) (Icc 0 T) t ×ₑ deriv (γ · t) s) (Icc 0 T) t := by
  let D (s t : ℝ) := deriv (γ · t) s
  let v (s : ℝ) := derivWithin (γ s) (Icc 0 T) t
  let F (t s : ℝ) := Field.cross (γ s t) (D s t)
  have hD : ContDiffOn ℝ ∞ (uncurry D) (univ ×ˢ Icc 0 T) := contDiffOn_deriv hT hγ
  have hF : ContDiffOn ℝ ∞ (uncurry F) (Icc 0 T ×ˢ univ) :=
    (Field.cross.contDiff.comp_contDiffOn (contDiffOn_time_first hγ)).clm_apply (contDiffOn_time_first hD)
  have hv : ContDiff ℝ ∞ v := contDiff_slice (contDiffOn_derivWithin hT hγ) ht
  have hvp : Periodic v L := fun s ↦ by
    apply derivWithin_congr
    · exact fun τ hτ ↦ hp τ hτ s
    · exact hp t ht s
  have hs := contDiff_slice hγ ht
  have H (s : ℝ) : derivWithin (F · s) (Icc 0 T) t =
      Field.cross (v s) (D s t) + Field.cross (γ s t) (deriv v s) := by
    have H₁ := Area.slice_deriv hγ ht s
    have H₂ := Area.slice_deriv hD ht s
    have H₃ := (Field.cross.hasFDerivAt.comp_hasDerivWithinAt t H₁).clm_apply H₂
    have hh := H₃.derivWithin (uniqueDiffOn_Icc hT t ht)
    rw [Prelim.derivWithin_deriv_comm (F := fun t s ↦ γ s t) (s := s)
      hT ht (contDiffOn_time_first hγ)] at hh
    exact hh
  have HI := (Area.int_deriv (a := 0) (b := L) hT hF ht).const_smul (1/2:ℝ)
  have hu : IntervalIntegrable (fun s ↦ Field.cross (v s) (D s t)) volume 0 L :=
    ((Field.cross.continuous.comp hv.continuous).clm_apply (Field.smooth_deriv hs).continuous).intervalIntegrable _ _
  have hw : IntervalIntegrable (fun s ↦ Field.cross (γ s t) (deriv v s)) volume 0 L :=
    ((Field.cross.continuous.comp hs.continuous).clm_apply (Field.smooth_deriv hv).continuous).intervalIntegrable _ _
  simp only [H] at HI
  rw [intervalIntegral.integral_add hu hw,Area.cross_ibp hs hv (hp t ht) hvp,
    ← two_smul ℝ,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at HI
  exact HI

end GPFilament

end
