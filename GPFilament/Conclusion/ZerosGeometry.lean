/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.Construction
public import GPFilament.Curve.CurveExistenceBounds
public import GPFilament.Basic.Profile
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.Zeros

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem slice_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {f : ℝ → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (f · t) :=
  contDiffOn_univ.mp (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun s _ ↦ ⟨mem_univ s,ht⟩))

theorem spatial_slice {T t : ℝ} {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (f · t) :=
  contDiffOn_univ.mp (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun s _ ↦ ⟨mem_univ s,ht⟩))

theorem vortex_equiv {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ (A : ℝ² ≃L[ℝ] ℂ) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
      ∀ y ∈ ball (0:ℝ²) r,
        ‖fderiv ℝ (vortex w) y - A‖ ≤ (8*‖(A.symm : ℂ →L[ℝ] ℝ²)‖)⁻¹ := by
  obtain ⟨α,hα,_,hαD⟩ := hw.exists_hasFDerivAt_zero
  let L : ℝ² →L[ℝ] ℂ := α • planeToComplex
  have hn (y : ℝ²) : ‖L y‖ = α*‖y‖ := by
    change ‖α • planeToComplex y‖ = _
    rw [norm_smul,Real.norm_of_nonneg hα.le,norm_planeToComplex]
  have hi : Injective L := by
    intro x y he
    have H := hn (x-y)
    rw [map_sub,he,sub_self,norm_zero,eq_comm,mul_eq_zero] at H
    exact sub_eq_zero.mp (norm_eq_zero.mp (H.resolve_left hα.ne'))
  have hs : Surjective L := by
    intro z
    let x := WithLp.toLp 2 ![(α⁻¹ • z).re,(α⁻¹ • z).im]
    refine ⟨x,?_⟩
    change α • planeToComplex x = z
    have h : planeToComplex x = α⁻¹ • z := by
      rw [planeToComplex_apply]
      exact Complex.re_add_im _
    rw [h,smul_smul,mul_inv_cancel₀ hα.ne',one_smul]
  let A := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have hA : 0 < ‖(A.symm : ℂ →L[ℝ] ℝ²)‖ := by
    apply norm_pos_iff.mpr
    intro h
    have H := congrArg (fun T : ℂ →L[ℝ] ℝ² ↦ T 1) h
    exact one_ne_zero (A.symm.injective (H.trans A.symm.map_zero.symm))
  have h0 : fderiv ℝ (vortex w) 0 = A := hαD.fderiv
  have hc := (hw.contDiff_vortex.continuous_fderiv (by simp)).continuousAt (x := (0:ℝ²))
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc _ (show 0 < (8*‖(A.symm : ℂ →L[ℝ] ℝ²)‖)⁻¹ by positivity)
  refine ⟨A,min δ 1,lt_min hδ zero_lt_one,min_le_right _ _,fun y hy ↦ ?_⟩
  have hy' : dist y 0 < δ := hy.trans_le (min_le_left _ _)
  have H := hd hy'
  rw [h0,dist_eq_norm] at H
  exact H.le

theorem graph_embedded {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T γ₀) :
    ∃ d > 0, ∀ {γ : ℝ → ℝ → ℝ³},
    ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T) →
    (∀ t ∈ Icc 0 T, Periodic (γ · t) L) →
    (∀ t ∈ Icc 0 T, ∀ s, ‖deriv (γ · t) s - deriv (γ₀ · t) s‖ ≤ d) →
    IsEmbeddedFamily L T γ := by
  let : Fact (0 < L) := ⟨hγ₀.length_pos⟩
  obtain ⟨m,hm,hch⟩ := CurveExistence.uniform_chord hγ₀
  let d := min (1/2) (m/2)
  have hd : 0 < d := lt_min (by norm_num) (half_pos hm)
  refine ⟨d,hd,fun {γ} hg hper hclose ↦ ⟨hg,hper,?_,?_⟩⟩
  · intro t ht
    let c := (γ · t)
    let c₀ := (γ₀ · t)
    have hc := slice_smooth hg ht
    have hc₀ := slice_smooth hγ₀.embedded.smooth ht
    have hf : ContDiff ℝ ∞ (c-c₀) := hc.sub hc₀
    have hΔ (s u : ℝ) : ‖(c-c₀) u - (c-c₀) s‖ ≤ d*|u-s| := by
      apply (convex_univ.norm_image_sub_le_of_norm_deriv_le (f := c-c₀)
        (fun s _ ↦ hf.differentiable (by simp) s) (fun s _ ↦ ?_)
        (mem_univ s) (mem_univ u)).trans_eq (by rw [Real.norm_eq_abs])
      rw [deriv_sub (hc.differentiable (by simp) s) (hc₀.differentiable (by simp) s)]
      exact hclose t ht s
    have hshort (s u : ℝ) (hu : |u| ≤ L/2) (hne : u ≠ 0) : c (s+u) ≠ c s := by
      intro he
      have H := hch t ht s u (abs_le.mp hu)
      have hd' := congrArg norm (dividedDiff_eq hc₀ s u)
      rw [norm_smul,Real.norm_eq_abs] at hd'
      have H' := mul_le_mul_of_nonneg_left H (abs_nonneg u)
      have H'' := hΔ s (s+u)
      rw [add_sub_cancel_left] at H''
      change ‖(c (s+u) - c₀ (s+u))-(c s-c₀ s)‖ ≤ _ at H''
      rw [he,show (c s-c₀ (s+u))-(c s-c₀ s) = -(c₀ (s+u)-c₀ s) by abel,norm_neg] at H''
      nlinarith only [H',H'',hd',mul_pos (half_pos hm) (abs_pos.mpr hne),
        mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (m/2)) (abs_nonneg u)]
    have hordered (s s' : ℝ) (hs : s ∈ Ico 0 L) (hs' : s' ∈ Ico 0 L) (hlt : s < s') :
        c s ≠ c s' := by
      by_cases h : s'-s ≤ L/2
      · have H := hshort s (s'-s) (by rwa [abs_of_pos (sub_pos.mpr hlt)]) (sub_ne_zero.mpr hlt.ne')
        rwa [show s+(s'-s) = s' by ring,ne_comm] at H
      · have hdlt : s'-L-s < 0 := by linarith [hs.1,hs'.2]
        have H := hshort s (s'-L-s) (by rw [abs_of_neg hdlt]; linarith) hdlt.ne
        rw [show s+(s'-L-s) = s'-L by ring] at H
        have hper' : c (s'-L) = c s' := by
          have H := hper t ht (s'-L)
          rw [sub_add_cancel] at H
          exact H.symm
        exact (hper' ▸ H).symm
    intro s hs s' hs' he
    rcases lt_trichotomy s s' with hlt | h' | hlt
    · exact (hordered s s' hs hs' hlt he).elim
    · exact h'
    · exact (hordered s' s hs' hs hlt he.symm).elim
  · intro t ht s he
    have H := hclose t ht s
    rw [he,zero_sub,norm_neg,hγ₀.unit_speed t ht] at H
    have hd' : d ≤ 1/2 := min_le_left _ _
    linarith

theorem normal_representation {L T : ℝ} (hL : 0 < L) {c e₁ e₂ : ℝ → ℝ → ℝ³}
    (hc : IsEmbeddedFamily L T c) (he : IsOrientedNormalFrame L T c e₁ e₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) {ε r : ℝ} (hε : 0 < ε)
    (hx : infDist x (range (c · t)) < ε*r) :
    ∃ s, ∃ y ∈ ball (0:ℝ²) r, x = tubePoint (c · t) (e₁ · t) (e₂ · t) s (ε • y) := by
  have hc' := slice_smooth hc.smooth ht
  have hcomp : IsCompact (range (c · t)) := by
    rw [← (hc.periodic t ht).image_Icc hL 0]
    exact isCompact_Icc.image hc'.continuous
  obtain ⟨-,⟨s,rfl⟩,hs⟩ := hcomp.exists_infDist_eq_dist (range_nonempty _) x
  let d := x-c s t
  have hnorm : ‖d‖ < ε*r := by rwa [hs,dist_eq_norm] at hx
  have hMin : IsLocalMin (fun u ↦ ‖x-c u t‖^2) s := Eventually.of_forall fun u ↦ by
    have H := Metric.infDist_le_dist_of_mem (x := x) (mem_range_self u : c u t ∈ range (c · t))
    rw [hs,dist_eq_norm,dist_eq_norm] at H
    exact pow_le_pow_left₀ (norm_nonneg _) H 2
  have hd := ((hc'.differentiable (by simp) s).hasDerivAt.const_sub x).norm_sq
  have hO := hMin.hasDerivAt_eq_zero hd
  rw [inner_neg_right] at hO
  have hO' : ⟪d,deriv (c · t) s⟫_ℝ = 0 := by dsimp [d]; linarith
  let τ := deriv (c · t) s
  let v₀ := ‖τ‖
  let line (u : ℝ) : ℝ³ := u • τ
  let n₁ : ℝ → ℝ³ := fun _ ↦ e₁ s t
  let n₂ : ℝ → ℝ³ := fun _ ↦ e₂ s t
  have hτ : 0 < v₀ := norm_pos_iff.mpr (hc.deriv_ne_zero t ht s)
  have hline (u : ℝ) : deriv line u = τ := (hasDerivAt_id' u |>.smul_const τ).deriv.trans (one_smul _ _)
  have hframe : IsFramedCurve v₀ line n₁ n₂ := by
    refine ⟨hτ,by unfold line; fun_prop,contDiff_const,contDiff_const,fun u ↦ by rw [hline],
      fun _ ↦ he.orthonormal t ht s,fun u ↦ ?_⟩
    rw [hline]
    exact he.cross_eq t ht s
  let a : ℝ² := WithLp.toLp 2 ![⟪d,e₁ s t⟫_ℝ,⟪d,e₂ s t⟫_ℝ]
  have ha : a 0 • e₁ s t + a 1 • e₂ s t = d := by
    have H := hframe.expand 0 d
    have H' : ⟪d,framedTangent v₀ line 0⟫_ℝ = 0 := by
      rw [framedTangent,hline,real_inner_smul_right]
      change _ * ⟪d,deriv (c · t) s⟫_ℝ = _
      rw [hO',mul_zero]
    rw [H',zero_smul,zero_add] at H
    exact H
  have han : ‖a‖ = ‖d‖ := (hframe.normal_norm 0 a).symm.trans (congrArg norm ha)
  refine ⟨s,ε⁻¹ • a,mem_ball_zero_iff.mpr ?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le),han,inv_mul_eq_div]
    exact (div_lt_iff₀ hε).mpr (by simpa [mul_comm] using hnorm)
  · rw [smul_smul,mul_inv_cancel₀ hε.ne',one_smul]
    change x = c s t + a 0 • e₁ s t + a 1 • e₂ s t
    rw [add_assoc,ha]
    dsimp [d]
    abel

end GPFilament.Zeros
