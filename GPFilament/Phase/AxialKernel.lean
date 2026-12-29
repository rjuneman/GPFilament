/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SpatialBounds
import all GPFilament.Curve.FinitePart

/-! # The finite-part coefficient on the axis and its parameter derivatives -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.PhaseKernel

open _root_.GPFilament.Field

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

def axialData (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ × ℝ³ × ℝ³ :=
  (dividedDiff c s h, dividedDiffDeriv c s h, average (deriv (deriv (deriv c))) 2 s h)

def axialAverage (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  ∫ t in (0 : ℝ)..1, offsetSource (axialData c s (t*h))

theorem dividedDiff_bound_below {L m : ℝ} {M : ℕ → ℝ} {N : ℕ} (_hm : 0 < m)
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hf : IsTubeFamily L N M m K lam γ e₁ e₂) (v : P) (hv : v ∈ K) (s h : ℝ)
    (hL : 0 < L) (hh : |h| ≤ L/2) :
    m ≤ ‖dividedDiff (γ · v) s h‖ := by
  by_cases h0 : h = 0
  · rw [h0,diff_zero,(hf.framed v hv).speed]
    exact chord_speed_lower hL hf hv s
  · have H := hf.chord v hv s h hh
    rw [← dividedDiff_eq (hf.framed v hv).smooth,norm_smul,Real.norm_eq_abs] at H
    exact (mul_le_mul_iff_right₀ (abs_pos.mpr h0)).mp (by rwa [mul_comm |h|])

theorem axialAverage_smooth {L m : ℝ} {M : ℕ → ℝ} {N : ℕ} (hL : 0 < L) (hm : 0 < m)
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × P) × ℝ ↦ axialAverage (γ · q.1.2) q.1.1 q.2)
      ((univ ×ˢ K) ×ˢ Icc (-(L/2)) (L/2)) := by
  let S : Set ((ℝ × P) × ℝ) := (univ ×ˢ K) ×ˢ Icc (-(L/2)) (L/2)
  have hc : Convex ℝ S := (convex_univ.prod hK).prod (convex_Icc _ _)
  have hs : UniqueDiffOn ℝ S :=
    (uniqueDiffOn_univ.prod hu).prod (uniqueDiffOn_Icc (by linarith))
  let T (s : ℝ) (v : P) := deriv (γ · v) s
  let Q (s : ℝ) (v : P) := deriv (T · v) s
  let W (s : ℝ) (v : P) := deriv (Q · v) s
  have h₁ : ContDiffOn ℝ ∞ (uncurry T) (univ ×ˢ K) := spatial_deriv_smooth hu hf.curve.smooth
  have h₂ : ContDiffOn ℝ ∞ (uncurry Q) (univ ×ˢ K) := spatial_deriv_smooth hu h₁
  have h₃ : ContDiffOn ℝ ∞ (uncurry W) (univ ×ˢ K) := spatial_deriv_smooth hu h₂
  have hd : ContDiffOn ℝ ∞
      (fun p : (ℝ × P) × ℝ ↦ axialData (γ · p.1.2) p.1.1 p.2)
      ((univ ×ˢ K) ×ˢ univ) := by
    have H₁ := param_average_smooth hK hu h₁ (w := fun t ↦ t^0) (by fun_prop)
    have H₂ := param_average_smooth hK hu h₂ (w := fun t ↦ t^1) (by fun_prop)
    have H₃ := param_average_smooth hK hu h₃ (w := fun t ↦ t^2) (by fun_prop)
    exact (H₁.prodMk (H₂.prodMk H₃)).congr (by
      intro p hp
      simp only [axialData,dividedDiff,dividedDiffDeriv,Field.average,pow_zero,pow_one,one_smul,T,Q,W])
  let A (p : ((ℝ × P) × ℝ) × ℝ) := (p.1.1,p.2*p.1.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  have ha : MapsTo A ((S ∩ univ) ×ˢ Icc 0 1) ((univ ×ˢ K) ×ˢ univ) :=
    fun _ hp ↦ ⟨hp.1.1.1,mem_univ _⟩
  have hMaps : MapsTo ((fun q : (ℝ × P) × ℝ ↦ axialData (γ · q.1.2) q.1.1 q.2) ∘ A)
      ((S ∩ univ) ×ˢ Icc 0 1) jetDomain := by
    intro p hp
    change dividedDiff (γ · p.1.1.2) p.1.1.1 (p.2*p.1.2) ≠ 0
    have hab := abs_le.mpr hp.1.1.2
    have hab' : |p.2*p.1.2| ≤ L/2 := by
      rw [abs_mul,abs_of_nonneg hp.2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hp.2.2).trans hab
    exact norm_ne_zero_iff.mp
      ((dividedDiff_bound_below hm hf _ hp.1.1.1.2 _ _ hL hab').trans_lt' hm).ne'
  have H := interval_integral_contDiffOn hc isOpen_univ
    (by simpa only [inter_univ] using hs) (by norm_num : (0:ℝ) < 1)
    (F := fun p t ↦ offsetSource (axialData (γ · p.1.2) p.1.1 (t*p.2)))
    (offsetSource_smooth.comp (hd.comp hA.contDiffOn ha) hMaps)
  simpa only [inter_univ,axialAverage] using H

theorem spatialRest_axis_smul {L m : ℝ} {M : ℕ → ℝ} {N : ℕ} (hL : 0 < L) (hm : 0 < m)
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    (v : P) (hv : v ∈ K) (s h : ℝ) (hh : h ∈ Icc (-(L/2)) (L/2)) (h0 : h ≠ 0) :
    spatialRest (γ · v) (e₁ · v) (e₂ · v) s 0 h =
      (|h|⁻¹*h) • axialAverage (γ · v) s h := by
  let c : ℝ → ℝ³ := (γ · v)
  have hC := (hf.framed v hv).smooth
  have hn (t : ℝ) (ht : t ∈ Icc (-(L/2)) (L/2)) : dividedDiff c s t ≠ 0 :=
    norm_ne_zero_iff.mp ((dividedDiff_bound_below hm hf v hv s t hL (abs_le.mpr ht)).trans_lt' hm).ne'
  have hc' : ContinuousOn (fun t ↦ offsetSource (axialData c s t)) (Icc (-(L/2)) (L/2)) := by
    apply offsetSource_smooth.continuousOn.comp _ (fun t ht ↦ hn t ht)
    unfold axialData
    exact (((diff_smooth hC).prodMk ((diffDeriv_smooth hC).prodMk
      (average_smooth (smooth_deriv (smooth_deriv (smooth_deriv hC))) 2))).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have H := scale_sub_eq hL (f := fieldNumerator c s)
    (f' := fun t ↦ offsetSource (axialData c s t))
    (fun t ht ↦ deriv_curveNumerator hC s t (hn t ht)) hc' ⟨h,hh⟩
  change h • axialAverage c s h = fieldNumerator c s h - fieldNumerator c s 0 at H
  rw [spatialRest_on_axis (hf.framed v hv) s h h0, ← H,smul_smul]

private theorem integral_of_signed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 < a) {F G : ℝ → E} (hc : ContinuousOn G (Icc (-a) a))
    (he : ∀ h ∈ Icc (-a) a, h ≠ 0 → F h = (|h|⁻¹*h) • G h) :
    IntervalIntegrable F volume (-a) a ∧
      (∫ h in -a..a, F h) = (∫ h in (0:ℝ)..a, G h) - ∫ h in -a..(0:ℝ), G h := by
  have hi₁ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ha.le
    (hc.mono (show Icc 0 a ⊆ Icc (-a) a from Icc_subset_Icc_left (neg_nonpos.mpr ha.le)))
  have hi₂ := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) (neg_nonpos.mpr ha.le)
    (hc.mono (show Icc (-a) 0 ⊆ Icc (-a) a from Icc_subset_Icc_right ha.le))
  have hpos : EqOn F G (uIoo 0 a) := by
    intro t ht
    rw [uIoo_of_le ha.le] at ht
    rw [he t ⟨(neg_nonpos.mpr ha.le).trans ht.1.le,ht.2.le⟩ ht.1.ne',
      abs_of_pos ht.1,inv_mul_cancel₀ ht.1.ne',one_smul]
  have hneg : EqOn F (fun t ↦ -G t) (uIoo (-a) 0) := by
    intro t ht
    rw [uIoo_of_le (neg_nonpos.mpr ha.le)] at ht
    rw [he t ⟨ht.1.le,ht.2.le.trans ha.le⟩ ht.2.ne,
      abs_of_neg ht.2,inv_neg,neg_mul,inv_mul_cancel₀ ht.2.ne,neg_one_smul]
  have hj₁ := hi₁.congr_uIoo hpos.symm
  have hj₂ := hi₂.neg.congr_uIoo hneg.symm
  refine ⟨hj₂.trans hj₁,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hj₂ hj₁,
    intervalIntegral.integral_congr_uIoo hneg,intervalIntegral.integral_congr_uIoo hpos,
    intervalIntegral.integral_neg,sub_eq_add_neg,add_comm]

set_option maxHeartbeats 1500000 in
theorem spatialRest_axis_integral {L m : ℝ} {M : ℕ → ℝ} {N : ℕ} (hL : 0 < L) (hm : 0 < m)
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂)
    (v : P) (hv : v ∈ K) (s : ℝ) :
    let F := spatialRest (γ · v) (e₁ · v) (e₂ · v) s 0
    let G := axialAverage (γ · v) s
    IntervalIntegrable F volume (-(L/2)) (L/2) ∧
    (∫ h in -(L/2)..(L/2), F h) =
      (∫ h in (0:ℝ)..(L/2), G h) - ∫ h in -(L/2)..(0:ℝ), G h := by
  intro F G
  have hG : ContinuousOn G (Icc (-(L/2)) (L/2)) := by
    let J (p : (ℝ × P) × ℝ) := axialAverage (γ · p.1.2) p.1.1 p.2
    have H : ContinuousOn J ((univ ×ˢ K) ×ˢ Icc (-(L/2)) (L/2)) :=
      (axialAverage_smooth hL hm hK hu hf).continuousOn
    have A : Continuous (fun t : ℝ ↦ ((s,v),t)) := continuous_const.prodMk continuous_id
    have hA : MapsTo (fun t : ℝ ↦ ((s,v),t)) (Icc (-(L/2)) (L/2))
        ((univ ×ˢ K) ×ˢ Icc (-(L/2)) (L/2)) := fun _ hx ↦ ⟨⟨mem_univ _,hv⟩,hx⟩
    have H' : ContinuousOn (J ∘ (fun t : ℝ ↦ ((s,v),t))) (Icc (-(L/2)) (L/2)) :=
      H.comp A.continuousOn hA
    exact H'
  exact integral_of_signed (half_pos hL) hG (spatialRest_axis_smul hL hm hf v hv s)

/-- For a signed smooth integrand, the pointwise derivative formula remains valid
across the jump at the origin since the integration interval splits there. -/
theorem signed_integral_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set P} (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) {a : ℝ} (ha : 0 < a)
    {F G : P → ℝ → E} (hG : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc (-a) a))
    (hFG : ∀ x ∈ S, ∀ h ∈ Icc (-a) a, h ≠ 0 → F x h = (|h|⁻¹*h) • G x h)
    (n : ℕ) {x : P} (hx : x ∈ S) :
    IntervalIntegrable (fun h ↦ iteratedFDerivWithin ℝ n (F · h) S x) volume (-a) a ∧
    iteratedFDerivWithin ℝ n (fun p ↦ ∫ h in -a..a, F p h) S x =
      ∫ h in -a..a, iteratedFDerivWithin ℝ n (F · h) S x := by
  let I₁ := Icc (-a) 0
  let I₂ := Icc 0 a
  have H (p : P) (hp : p ∈ S) :
      IntervalIntegrable (F p) volume (-a) a ∧
      (∫ h in -a..a, F p h) = (∫ h in (0:ℝ)..a, G p h) - ∫ h in -a..(0:ℝ), G p h := by
    have hc : ContinuousOn (G p) (Icc (-a) a) :=
      hG.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx ↦ ⟨hp,hx⟩)
    exact integral_of_signed ha hc (hFG p hp)
  let J (p : P) (h : ℝ) :=
    (iteratedFDerivWithin ℝ n (uncurry G) (S ×ˢ Icc (-a) a) (p,h)).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.inl ℝ P ℝ)
  let A (p : P) (h : ℝ) := iteratedFDerivWithin ℝ n (F · h) S p
  have hJ : ContDiffOn ℝ ∞ (uncurry J) (S ×ˢ Icc (-a) a) := by
    let B : ((P × ℝ) [×n]→L[ℝ] E) →L[ℝ] (P [×n]→L[ℝ] E) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ P ℝ)
    exact B.contDiff.comp_contDiffOn (iterated_smooth (hu.prod (uniqueDiffOn_Icc (by linarith))) hG n)
  have he (p : P) (hp : p ∈ S) (h : ℝ) (hh : h ∈ Icc (-a) a) :
      iteratedFDerivWithin ℝ n (G · h) S p = J p h :=
    affine_iterated (freezeRight h) (hu.prod (uniqueDiffOn_Icc (by linarith))) hu
      (fun _ hy ↦ ⟨hy,hh⟩) hp (hG.of_le (by simp))
  have hAJ (p : P) (hp : p ∈ S) (h : ℝ) (hh : h ∈ Icc (-a) a) (h0 : h ≠ 0) :
      A p h = (|h|⁻¹*h) • J p h := by
    have hEq : EqOn (F · h) ((|h|⁻¹*h) • (G · h)) S :=
      fun q hq ↦ hFG q hq h hh h0
    have hg : ContDiffOn ℝ n (G · h) S :=
      (hG.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)).comp (freezeRight h).contDiff.contDiffOn
        (fun _ hy ↦ ⟨hy,hh⟩)
    change iteratedFDerivWithin ℝ n (F · h) S p = _
    rw [hEq.iteratedFDerivWithin n hp,iteratedFDerivWithin_const_smul_apply (hg p hp) hu hp,he p hp h hh]
  -- Apply the same signed decomposition to the Taylor coefficient.
  have HA : IntervalIntegrable (A x) volume (-a) a ∧
      (∫ h in -a..a, A x h) = (∫ h in (0:ℝ)..a, J x h) - ∫ h in -a..(0:ℝ), J x h := by
    have hc : ContinuousOn (J x) (Icc (-a) a) :=
      hJ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h ↦ ⟨hx,h⟩)
    exact integral_of_signed ha hc (hAJ x hx)
  refine ⟨HA.1,?_⟩
  let S₁ (p : P) := ∫ h in (0:ℝ)..a, G p h
  let S₂ (p : P) := ∫ h in -a..(0:ℝ), G p h
  have hG₁ : ContDiffOn ℝ ∞ (uncurry G) ((S ∩ univ) ×ˢ I₂) :=
    hG.mono (fun _ h ↦ ⟨h.1.1,Icc_subset_Icc_left (neg_nonpos.mpr ha.le) h.2⟩)
  have hG₂ : ContDiffOn ℝ ∞ (uncurry G) ((S ∩ univ) ×ˢ I₁) :=
    hG.mono (fun _ h ↦ ⟨h.1.1,Icc_subset_Icc_right ha.le h.2⟩)
  have hSu : UniqueDiffOn ℝ (S ∩ univ) := by simpa only [inter_univ] using hu
  have hS₁ : ContDiffOn ℝ ∞ S₁ S := by
    simpa only [inter_univ] using interval_integral_contDiffOn hS isOpen_univ hSu ha hG₁
  have hS₂ : ContDiffOn ℝ ∞ S₂ S := by
    simpa only [inter_univ] using interval_integral_contDiffOn hS isOpen_univ hSu (neg_lt_zero.mpr ha) hG₂
  have hEq : EqOn (fun p ↦ ∫ h in -a..a, F p h) (fun p ↦ S₁ p-S₂ p) S := fun p hp ↦ (H p hp).2
  rw [hEq.iteratedFDerivWithin n hx,
    fun_iteratedFDerivWithin_sub_apply ((hS₁.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)) x hx)
      ((hS₂.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)) x hx) hu hx,
    HA.2]
  congr 1
  · have H := interval_integral_iterated hS isOpen_univ hSu ha
      (hG₁.of_le (by simp : (n:ℕ∞ω) ≤ ∞)) (show x ∈ S ∩ univ from ⟨hx,mem_univ _⟩)
    rw [inter_univ] at H
    rw [H]
    apply intervalIntegral.integral_congr
    intro h hh
    rw [uIcc_of_le ha.le] at hh
    exact he x hx h (Icc_subset_Icc_left (neg_nonpos.mpr ha.le) hh)
  · have H := interval_integral_iterated hS isOpen_univ hSu (neg_lt_zero.mpr ha)
      (hG₂.of_le (by simp : (n:ℕ∞ω) ≤ ∞)) (show x ∈ S ∩ univ from ⟨hx,mem_univ _⟩)
    rw [inter_univ] at H
    rw [H]
    apply intervalIntegral.integral_congr
    intro h hh
    rw [uIcc_of_le (neg_nonpos.mpr ha.le)] at hh
    exact he x hx h (Icc_subset_Icc_right ha.le hh)

end GPFilament.PhaseKernel

end
