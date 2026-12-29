/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.AxialKernel

/-! # Integration of the spatial remainder after subtraction of its axial value -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem IsTubeFamily.of_le {L m : ℝ} {M : ℕ → ℝ} {N n : ℕ}
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (h : IsTubeFamily L N M m K lam γ e₁ e₂) (hn : n ≤ N) :
    IsTubeFamily L n M m K lam γ e₁ e₂ :=
  ⟨h.framed,h.periodic,h.chord,
    ⟨h.curve.smooth,fun j hj ↦ h.curve.bound j (hj.trans hn)⟩,
    ⟨h.fst.smooth,fun j hj ↦ h.fst.bound j (hj.trans hn)⟩,
    ⟨h.snd.smooth,fun j hj ↦ h.snd.bound j (hj.trans hn)⟩⟩

private theorem parameter_integral_smooth {S : Set P} {a b : ℝ}
    (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hab : a < b)
    {F : P → ℝ → ℝ³} (hf : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in a..b, F x t) S := by
  simpa only [inter_univ] using interval_integral_contDiffOn hS isOpen_univ
    (by simpa only [inter_univ] using hu) hab (by simpa only [inter_univ] using hf)

private theorem parameter_integral_iterated {S : Set P} {a b : ℝ}
    (hS : Convex ℝ S) (hu : UniqueDiffOn ℝ S) (hab : a < b)
    {F : P → ℝ → ℝ³} {n : ℕ} (hf : ContDiffOn ℝ ∞ (uncurry F) (S ×ˢ Icc a b))
    {x : P} (hx : x ∈ S) :
    (iteratedFDerivWithin ℝ n (fun x ↦ ∫ t in a..b, F x t) S x =
      ∫ t in a..b, iteratedFDerivWithin ℝ n (F · t) S x) ∧
    IntervalIntegrable (fun t ↦ iteratedFDerivWithin ℝ n (F · t) S x) volume a b := by
  have hn := hf.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)
  constructor
  · simpa only [inter_univ] using interval_integral_iterated hS isOpen_univ
      (by simpa only [inter_univ] using hu) hab (by simpa only [inter_univ] using hn)
      (show x ∈ S ∩ univ from ⟨hx,mem_univ _⟩)
  · have hs : UniqueDiffOn ℝ (S ×ˢ Icc a b) := hu.prod (uniqueDiffOn_Icc hab)
    let B : ((P × ℝ) [×n]→L[ℝ] ℝ³) →L[ℝ] (P [×n]→L[ℝ] ℝ³) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (fun _ ↦ ContinuousLinearMap.inl ℝ P ℝ)
    have ht : MapsTo (fun t : ℝ ↦ (x,t)) (Icc a b) (S ×ˢ Icc a b) := fun _ h ↦ ⟨hx,h⟩
    have hc := (B.continuous.comp_continuousOn (iterated_smooth hs hf n).continuousOn).comp
      (continuous_const.prodMk continuous_id).continuousOn ht
    apply ContinuousOn.intervalIntegrable_of_Icc hab.le
    refine hc.congr ?_
    intro t ht
    change iteratedFDerivWithin ℝ n (F · t) S x =
      (iteratedFDerivWithin ℝ n (uncurry F) (S ×ˢ Icc a b) (x,t)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ P ℝ)
    exact affine_iterated (freezeRight t) hs hu (fun _ h ↦ ⟨h,ht⟩) hx hn

private theorem spatial_axisSmooth {L m : ℝ} {M : ℕ → ℝ} {N : ℕ} (hL : 0 < L) (hm : 0 < m)
    {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hK : Convex ℝ K) (hu : UniqueDiffOn ℝ K) (hf : IsTubeFamily L N M m K lam γ e₁ e₂) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × P ↦ ∫ h in -(L/2)..(L/2),
        spatialRest (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 0 h)
      (univ ×ˢ K) := by
  let G (p : ℝ × P) (h : ℝ) := axialAverage (γ · p.2) p.1 h
  let S : Set (ℝ × P) := univ ×ˢ K
  have ha := half_pos hL
  have hG := axialAverage_smooth hL hm hK hu hf
  have h₁ : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc 0 (L/2)) :=
    hG.mono (fun _ hx ↦ ⟨hx.1,Icc_subset_Icc_left (neg_nonpos.mpr ha.le) hx.2⟩)
  have h₂ : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc (-(L/2)) 0) :=
    hG.mono (fun _ hx ↦ ⟨hx.1,Icc_subset_Icc_right ha.le hx.2⟩)
  have hs : Convex ℝ S := convex_univ.prod hK
  have hsu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  exact ((parameter_integral_smooth hs hsu ha h₁).sub
    (parameter_integral_smooth hs hsu (neg_lt_zero.mpr ha) h₂)).congr
      (fun p hp ↦ (spatialRest_axis_integral hL hm hK hu hf p.2 hp.2 p.1).2)

def integratedSpatialRest (L : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ³ :=
  ∫ h in -(L/2)..(L/2), spatialRest c e₁ e₂ s z h - spatialRest c e₁ e₂ s 0 h

set_option maxHeartbeats 2500000 in
theorem integrated_spatial_symbol {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ > 0, ∀ N, ∃ B, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
    Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L (N+5) M m K lam γ e₁ e₂ →
    IsTubeSymbol N B ρ 1 1 K
      (fun s v z ↦ integratedSpatialRest L (γ · v) (e₁ · v) (e₂ · v) s z) := by
  obtain ⟨ρ₀,hρ₀,hρ₀',hker⟩ := spatialRest_uniform (P := P) hL hm M
  obtain ⟨ρ₁,hρ₁,hsep⟩ := tube_distance (P := P) hL hm M
  let ρ := min ρ₀ ρ₁
  refine ⟨ρ,lt_min hρ₀ hρ₁,?_⟩
  intro N
  obtain ⟨C,hC,hbound⟩ := hker (N+1)
  let a := L/2
  have ha : 0 < a := half_pos hL
  refine ⟨8*C*(1+Real.log (1+a)),?_⟩
  intro K lam γ e₁ e₂ hK hu hf
  let S : Set (ℝ × P) := univ ×ˢ K
  let V : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}
  let W : Set ℝ² := Metric.ball 0 ρ
  have hs : Convex ℝ S := convex_univ.prod hK
  have hsu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let F (p : ((ℝ × P) × ℝ²) × ℝ) := spatialRest (γ · p.1.1.2) (e₁ · p.1.1.2) (e₂ · p.1.1.2) p.1.1.1 p.1.2 p.2
  let G (p : ℝ × P) (h : ℝ) := axialAverage (γ · p.2) p.1 h
  have hfAll := spatialRest_smooth hK hu hf (L := L) (ρ := ρ) (m := m)
    (fun s v hv z hz h hh hp ↦ lt_of_lt_of_le (offset_weight_pos hm (norm_nonneg z) hp)
      (hsep (by omega : 2 ≤ N+5) hu hf s v hv z (hz.trans_le (min_le_right _ _)) h hh))
  have hF : ContDiffOn ℝ ∞ F ((S ×ˢ V) ×ˢ Icc (-a) a) :=
    hfAll.mono fun _ hx ↦ ⟨hx.1.1.2,hx.1.2.2,abs_le.mpr hx.2,add_pos_of_pos_of_nonneg hx.1.2.1 (abs_nonneg _)⟩
  have hG : ContDiffOn ℝ ∞ (uncurry G) (S ×ˢ Icc (-a) a) := axialAverage_smooth hL hm hK hu hf
  have hf₀ (p : ℝ × P) (hp : p ∈ S) :
      IntervalIntegrable (fun h ↦ F ((p,0),h)) volume (-a) a :=
    (spatialRest_axis_integral hL hm hK hu hf p.2 hp.2 p.1).1
  let U₀ : Set ((ℝ × P) × ℝ²) := univ ×ˢ V
  have hS₀ : Convex ℝ (S ×ˢ (univ : Set ℝ²)) := hs.prod convex_univ
  have hU₀ : IsOpen U₀ := isOpen_univ.prod hV
  have hD₀ : (S ×ˢ univ) ∩ U₀ = S ×ˢ V := by ext x; simp [U₀,Set.mem_prod]
  have hSu₀ : UniqueDiffOn ℝ ((S ×ˢ univ) ∩ U₀) := by rw [hD₀]; exact hsu.prod hV.uniqueDiffOn
  have hF₀ : ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ ∫ h in -a..a, F (p,h)) (S ×ˢ V) := by
    rw [← hD₀]
    exact interval_integral_contDiffOn hS₀ hU₀ hSu₀ (by linarith) (by rwa [hD₀])
  have hg₀ := (spatial_axisSmooth hL hm hK hu hf).comp contDiffOn_fst
    (show MapsTo (Prod.fst : (ℝ × P) × ℝ² → ℝ × P) (S ×ˢ V) S from fun _ hp ↦ hp.1)
  have hfi (p : ℝ × P) (hp : p ∈ S) (z : ℝ²) (hz : z ∈ V) :
      IntervalIntegrable (fun h ↦ F ((p,z),h)) volume (-a) a := by
    have H := hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (show MapsTo (fun h : ℝ ↦ ((p,z),h)) (Icc (-a) a) ((S ×ˢ V) ×ˢ Icc (-a) a) from
        fun _ hh ↦ ⟨⟨hp,hz⟩,hh⟩)
    exact H.intervalIntegrable_of_Icc (by linarith)
  have hrw (p : ℝ × P) (hp : p ∈ S) (z : ℝ²) (hz : z ∈ V) :
      integratedSpatialRest L (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 z =
        (∫ h in -a..a, F ((p,z),h)) - ∫ h in -a..a, F ((p,0),h) :=
    intervalIntegral.integral_sub (hfi p hp z hz) (hf₀ p hp)
  refine ⟨(hF₀.sub hg₀).congr (fun p hp ↦ hrw p.1 hp.1 p.2 hp.2),?_⟩
  intro n k hnk s v hv z hz hz'
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have hzV : z ∈ V := ⟨hz,hz'⟩
  have hz₀ : ‖z‖ < ρ₀ := hz'.trans_le (min_le_left _ _)
  have hz₁ : ‖z‖ ≤ 1 := hz₀.le.trans hρ₀'
  have mixed (j : ℕ) := interval_integral_mixed hs isOpen_univ
    (by simpa only [inter_univ] using hsu) hV (a := -a) (b := a) (by linarith) (F := F)
    (by simpa only [inter_univ] using hF) n j (show (s,v) ∈ S ∩ univ from ⟨hp,mem_univ _⟩) hzV
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mixed_zero_norm hsu hp]
    have hA := signed_integral_iterated hs hsu ha hG
      (F := fun p h ↦ F ((p,0),h)) (fun p hp h hh h0 ↦ spatialRest_axis_smul hL hm hf p.2 hp.2 p.1 h hh h0)
      n hp
    let A (p : ℝ × P) (w : ℝ²) (h : ℝ) :=
      iteratedFDerivWithin ℝ n (fun p ↦ F ((p,w),h)) S p
    have hA' : iteratedFDerivWithin ℝ n (fun p ↦ ∫ h in -a..a, F ((p,0),h)) S (s,v) =
        ∫ h in -a..a, A (s,v) 0 h := hA.2
    let B₀ (p : ℝ × P) := ∫ h in -a..a, F ((p,z),h)
    let B₁ (p : ℝ × P) := ∫ h in -a..a, F ((p,0),h)
    have hC₀ : ContDiffOn ℝ ∞ B₀ S :=
      hF₀.comp (show ContDiffOn ℝ ∞ (fun p : ℝ × P ↦ (p,z)) S by fun_prop)
        (fun _ hh ↦ ⟨hh,hzV⟩)
    have hC₁ : ContDiffOn ℝ ∞ B₁ S := spatial_axisSmooth hL hm hK hu hf
    have hEq : EqOn (fun p : ℝ × P ↦ integratedSpatialRest L (γ · p.2) (e₁ · p.2)
        (e₂ · p.2) p.1 z) (fun p ↦ B₀ p - B₁ p) S := fun p hp ↦ hrw p hp z hzV
    rw [hEq.iteratedFDerivWithin n hp,fun_iteratedFDerivWithin_sub_apply
      ((hC₀.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)) _ hp)
      ((hC₁.of_le (show (n:ℕ∞ω) ≤ ∞ by simp)) _ hp) hsu hp]
    have hZ := parameter_integral_iterated hs hsu (a := -a) (b := a) (by linarith)
      (F := fun p h ↦ F ((p,z),h)) (n := n)
      (hF.comp
        (show ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ ↦ ((p.1,z),p.2)) (S ×ˢ Icc (-a) a) by fun_prop)
        (fun _ hh ↦ ⟨⟨hh.1,hzV⟩,hh.2⟩)) hp
    have hZ' : iteratedFDerivWithin ℝ n B₀ S (s,v) = ∫ h in -a..a, A (s,v) z h := hZ.1
    rw [hZ',show iteratedFDerivWithin ℝ n B₁ S (s,v) = _ from hA']
    have hZint : IntervalIntegrable (A (s,v) z) volume (-a) a := hZ.2
    rw [← intervalIntegral.integral_sub hZint hA.1]
    simp only [Nat.cast_zero,sub_zero,zpow_one,pow_one]
    apply integral_subtracted_bound ha.le hz hz₁ hC (hZint.sub hA.1)
    intro h hh h0
    have hab := abs_le.mpr hh
    have hhpos := abs_pos.mpr h0
    have hb (w : ℝ²) (hw : ‖w‖ < ρ) : ‖A (s,v) w h‖ ≤ C := by
      have H := (hbound hK hu (PhaseKernel.IsTubeFamily.of_le hf (by omega)) n 0 (by omega) s v hv w h
        (hw.trans_le (min_le_left _ _)) hab (add_pos_of_nonneg_of_pos (norm_nonneg _) hhpos)).1
      rwa [pow_zero,one_mul,mixed_zero_norm hsu hp] at H
    have h₁ := (norm_sub_le (A (s,v) z h) (A (s,v) 0 h)).trans
      (add_le_add (hb z hz') (hb 0 (by simpa only [norm_zero] using lt_min hρ₀ hρ₁)))
    rw [← two_mul] at h₁
    have hwball {w : ℝ²} (hw : w ∈ W) : ‖w‖ < ρ := by
      change w ∈ Metric.ball (0:ℝ²) ρ at hw
      rwa [Metric.mem_ball,dist_zero_right] at hw
    have hhW : ContDiffOn ℝ ∞ (fun q : (ℝ × P) × ℝ² ↦ F (q,h)) (S ×ˢ W) :=
      hfAll.comp (show ContDiffOn ℝ ∞ (fun q : (ℝ × P) × ℝ² ↦ (q,h)) (S ×ˢ W) by fun_prop)
        (fun p hp ↦ ⟨hp.1.2,hwball hp.2,hab,add_pos_of_nonneg_of_pos (norm_nonneg _) hhpos⟩)
    have hAcont : ContDiffOn ℝ ∞ (fun w : ℝ² ↦ A (s,v) w h) W :=
      base_iterated_smooth hsu Metric.isOpen_ball hp hhW n
    have hray (w : ℝ²) (hw : w ∈ W) :
        ‖fderiv ℝ (fun w ↦ A (s,v) w h) w‖ ≤ C/|h| := by
      have H := (hbound hK hu (PhaseKernel.IsTubeFamily.of_le hf (by omega)) n 0 (by omega) s v hv w h
        ((hwball hw).trans_le (min_le_left _ _))
        hab (add_pos_of_nonneg_of_pos (norm_nonneg _) hhpos)).2 (by omega)
      let D := fderiv ℝ (fun w ↦ A (s,v) w h) w
      change (‖w‖ + |h|) * ‖D‖ ≤ C at H
      apply (le_div_iff₀ hhpos).mpr
      change ‖D‖ * |h| ≤ C
      rw [mul_comm]
      have hle : |h| ≤ ‖w‖ + |h| := le_add_of_nonneg_left (norm_nonneg w)
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg D)).trans H
    have h₀W : (0 : ℝ²) ∈ W := Metric.mem_ball_self (lt_min hρ₀ hρ₁)
    have hzW : z ∈ W := by
      change z ∈ Metric.ball (0:ℝ²) ρ
      rwa [Metric.mem_ball,dist_zero_right]
    have h₂ := (convex_ball (0:ℝ²) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ ((hAcont w hw).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by simp))
      hray h₀W hzW
    rw [sub_zero] at h₂
    exact subtracted_weight hz hhpos hC h₁ (by simpa only [div_mul_eq_mul_div,mul_comm (C:ℝ)] using h₂)
  · have Hrel : EqOn
        (fun p : ℝ × P ↦ iteratedFDeriv ℝ k (fun w ↦ integratedSpatialRest L
          (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 w) z)
        (fun p ↦ iteratedFDeriv ℝ k (fun w ↦ ∫ h in -a..a, F ((p,w),h)) z) S := by
      intro p hp
      have H' : (fun w ↦ integratedSpatialRest L (γ · p.2) (e₁ · p.2) (e₂ · p.2) p.1 w) =ᶠ[𝓝 z]
          (fun w ↦ (∫ h in -a..a, F ((p,w),h)) - ∫ h in -a..a, F ((p,0),h)) :=
        mem_of_superset (hV.mem_nhds hzV) (fun w hw ↦ hrw p hp w hw)
      change iteratedFDeriv ℝ k (fun w ↦ integratedSpatialRest L (γ · p.2)
        (e₁ · p.2) (e₂ · p.2) p.1 w) z = _
      rw [(H'.iteratedFDeriv ℝ k).eq_of_nhds,
        iteratedFDeriv_sub_const_apply (by omega : 1 ≤ k) _]
    rw [Hrel.iteratedFDerivWithin n hp]
    have hmixed := mixed k
    rw [inter_univ] at hmixed
    rw [hmixed.1]
    have hi := hmixed.2
    apply (integral_derivative_weight_bound ha.le hz hz₁ hC hk hi ?_).trans
    · simp only [pow_one]
      have hp' : 0 ≤ ‖z‖ ^ (1-(k:ℤ)) := zpow_nonneg (norm_nonneg _) _
      have hlog : 0 ≤ Real.log (1+a) := Real.log_nonneg (by linarith)
      gcongr
      linarith
    · intro h hh
      have H' := (hbound hK hu (PhaseKernel.IsTubeFamily.of_le hf (by omega)) n k (by omega) s v hv z h hz₀
        (abs_le.mpr hh) (by positivity)).1
      have he : 0 < ‖z‖+|h| := by positivity
      have he' : 0 < (‖z‖+|h|)^k := pow_pos he _
      rw [inv_pow,← div_eq_mul_inv]
      exact (le_div_iff₀ he').mpr (by simpa only [mul_comm] using H')

end GPFilament.PhaseKernel

end
