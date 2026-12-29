/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorPullback

/-! # The estimates for the transverse mean of each normal slice -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric EuclideanSpace
open scoped ContDiff Interval Topology Real InnerProductSpace Matrix

namespace GPFilament.Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {K L ρ lam r : ℝ} {c e₁ e₂ : ℝ → ℝ³} {F : ℝ³ → ℝ}

def angularSpan : ℝ := π - -π

theorem angularSpan_pos : 0 < angularSpan := by unfold angularSpan; linarith [Real.pi_pos]

def polarEnergy (c e₁ e₂ : ℝ → ℝ³) (F : ℝ³ → ℝ) (s t θ : ℝ) : ℝ :=
  pullGrad c e₁ e₂ F s (polar t θ)^2

theorem annulus_in_middle {y : ℝ²} (hr : 0 < r) (hρ : 2*r < ρ)
    (hy : r ≤ ‖y‖ ∧ ‖y‖ ≤ 2*r) : y ∈ annulus (r/2) ρ :=
  ⟨(by linarith [hy.1]),hy.2.trans_lt hρ⟩

theorem polar_in_middle (hr : 0 < r) (hρ : 2*r < ρ) {t : ℝ}
    (ht : t ∈ Icc r (2*r)) (θ : ℝ) : polar t θ ∈ annulus (r/2) ρ := by
  apply annulus_in_middle hr hρ
  rwa [norm_polar_of_pos (hr.trans_le ht.1)]

theorem pullGradSq_continuous_slice (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) (s : ℝ) :
    ContinuousOn (fun z ↦ pullGrad c e₁ e₂ F s z ^ 2)
      (closedBall 0 (2*r) \ ball 0 r) := by
  have hm : MapsTo (fun z : ℝ² ↦ (s,z)) (closedBall 0 (2*r) \ ball 0 r)
      ((univ : Set ℝ) ×ˢ annulus (r/2) ρ) := fun z hz ↦
    ⟨mem_univ _,annulus_in_middle hr hρ (y := z)
      ⟨le_of_not_gt (fun hh ↦ hz.2 (mem_ball_zero_iff.mpr hh)),mem_closedBall_zero_iff.mp hz.1⟩⟩
  have H := (pullGrad_continuous (F := F) h hF).comp
    (continuous_const.prodMk continuous_id).continuousOn hm
  exact H.pow 2

theorem polarEnergy_continuous (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) (s : ℝ) :
    ContinuousOn (uncurry (polarEnergy c e₁ e₂ F s)) (Icc r (2*r) ×ˢ Icc (-π) π) := by
  let X (q : ℝ × ℝ) := (s,polar q.1 q.2)
  have hc : Continuous X := continuous_const.prodMk contDiff_uncurry_polar.continuous
  exact ((pullGrad_continuous h hF).comp hc.continuousOn
    (fun q (hq : q ∈ Icc r (2*r) ×ˢ Icc (-π) π) ↦ ⟨mem_univ _,polar_in_middle hr hρ hq.1 q.2⟩)).pow 2

theorem annularEnergy_eq_polar (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) (s : ℝ) :
    annularEnergy c e₁ e₂ F r s =
      ∫ t in r..2*r, t * ∫ θ in -π..π, polarEnergy c e₁ e₂ F s t θ := by
  apply integral_annulus hr.le (by linarith)
  have hc := pullGradSq_continuous_slice h hF hr hρ s
  apply (hc.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
  intro z hz
  exact ⟨mem_closedBall_zero_iff.mpr hz.2.le,fun hball ↦ hz.1.not_ge (mem_ball_zero_iff.mp hball).le⟩

theorem unweightedEnergy_le (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) (s : ℝ) :
    r * (∫ t in r..2*r, ∫ θ in -π..π, polarEnergy c e₁ e₂ F s t θ) ≤ annularEnergy c e₁ e₂ F r s := by
  have hg := intervalIntegral_continuousOn (by linarith [Real.pi_pos] : -π ≤ π)
    (polarEnergy_continuous h hF hr hρ s)
  rw [annularEnergy_eq_polar h hF hr hρ,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith : r ≤ 2*r)
    ((hg.const_mul r).intervalIntegrable_of_Icc (by linarith))
    ((continuousOn_id.mul hg).intervalIntegrable_of_Icc (by linarith))
  intro t ht
  exact mul_le_mul_of_nonneg_right ht.1
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ sq_nonneg _)

theorem slice_oscillation (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) (s : ℝ) :
    (∫ z in annulus r (2*r), (pull c e₁ e₂ F s z-tubeMean c e₁ e₂ F r s)^2) ≤
      (4+16*angularSpan^2)*r^2*annularEnergy c e₁ e₂ F r s := by
  let u (t θ : ℝ) := pull c e₁ e₂ F s (polar t θ)
  let m := tubeMean c e₁ e₂ F r s
  let J := Ioo (r/2) ρ
  let U := Icc r (2*r)
  let V := Icc (-π) π
  let G := polarEnergy c e₁ e₂ F s
  have hU : U ⊆ J := fun _ ht ↦ ⟨by linarith [ht.1],ht.2.trans_lt hρ⟩
  have hM : MapsTo (fun q : ℝ × ℝ ↦ ((s,q.1),q.2)) (J ×ˢ univ)
      ((univ ×ˢ J) ×ˢ (univ : Set ℝ)) := fun q hq ↦ ⟨⟨mem_univ _,hq.1⟩,hq.2⟩
  have hs : ContDiffOn ℝ 1 (uncurry u) (J ×ˢ univ) :=
    (polarPull_smooth h hr hF).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn hM
  have hd (t : ℝ) (ht : t ∈ U) (θ : ℝ) : DifferentiableAt ℝ (pull c e₁ e₂ F s) (polar t θ) := by
    have H := pull_smooth h hF
    have hj : MapsTo (fun z : ℝ² ↦ (s,z)) (annulus (r/2) ρ) (univ ×ˢ annulus (r/2) ρ) :=
      fun z hz ↦ ⟨mem_univ _,hz⟩
    exact (((H.comp (contDiff_const.prodMk contDiff_id).contDiffOn hj).contDiffAt
      ((isOpen_annulus _ _).mem_nhds (polar_in_middle hr hρ ht θ))).differentiableAt (by simp))
  have h₁ (t : ℝ) (ht : t ∈ U) (θ : ℝ) (_ : θ ∈ V) : deriv (u · θ) t ^2 ≤ G t θ := by
    have H := hasDerivAt_comp_polar_radial (r := t) (θ := θ) (hd t ht θ)
    rw [show deriv (u · θ) t = _ from H.deriv]
    have hb := pull_normal_deriv h hF s (polar_in_middle hr hρ ht θ) ( !₂[Real.cos θ,Real.sin θ] : ℝ²)
    rw [norm_polar_direction,mul_one] at hb
    simpa only [Real.norm_eq_abs,sq_abs,G,polarEnergy] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  have h₂ (t : ℝ) (ht : t ∈ U) (θ : ℝ) (_ : θ ∈ V) :
      deriv (u t) θ ^2 ≤ (2*r)^2 * G t θ := by
    have H := hasDerivAt_comp_polar_angular (r := t) (θ := θ) (hd t ht θ)
    rw [show deriv (u t) θ = _ from H.deriv]
    have hb := pull_normal_deriv h hF s (polar_in_middle hr hρ ht θ) ( !₂[-(t*Real.sin θ),t*Real.cos θ] : ℝ²)
    rw [norm_polar_angular (hr.trans_le ht.1)] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _))
    simpa only [Real.norm_eq_abs,sq_abs,G,polarEnergy,mul_pow,mul_comm] using
      pow_le_pow_left₀ (norm_nonneg _) hb' 2
  have hG := polarEnergy_continuous h hF hr hρ s
  have hRect := rectangle_oscillation (by linarith : r < 2*r) (by linarith [Real.pi_pos] : -π < π)
    isOpen_Ioo isOpen_univ hU (subset_univ V) hs hG (sq_nonneg (2*r)) h₁ h₂
  let W := ∫ t in r..2*r, ∫ θ in -π..π, G t θ
  let D := 2*(2*r-r)^2+2*(π - -π)^2*(2*r)^2
  change (∫ t in r..2*r, ∫ θ in -π..π, (u t θ-m)^2) ≤ D*W at hRect
  have hI : IntegrableOn (fun z ↦ (pull c e₁ e₂ F s z-m)^2) (annulus r (2*r)) := by
    have hmap : MapsTo (fun z ↦ (s,z)) (closedBall 0 (2*r) \ ball 0 r)
        (univ ×ˢ annulus (r/2) ρ) := fun z hz ↦ ⟨mem_univ _,annulus_in_middle hr hρ
          ⟨le_of_not_gt (fun hlt ↦ hz.2 (mem_ball_zero_iff.mpr hlt)),mem_closedBall_zero_iff.mp hz.1⟩⟩
    have H := (((pull_smooth h hF).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn hmap).sub (continuousOn_const (c := m))).pow 2
    exact (H.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
      (fun z hz ↦ ⟨mem_closedBall_zero_iff.mpr hz.2.le,fun hb ↦ hz.1.not_ge (mem_ball_zero_iff.mp hb).le⟩)
  change _ ≤ _
  rw [integral_annulus hr.le (by linarith) hI]
  let Q (t : ℝ) := ∫ θ in -π..π, (u t θ-m)^2
  have hQc : ContinuousOn Q U := intervalIntegral_continuousOn (by linarith [Real.pi_pos] : -π ≤ π)
    (((hs.continuousOn.mono (prod_mono hU (subset_univ V))).sub continuousOn_const).pow 2)
  have hQ (t : ℝ) (ht : t ∈ U) : 0 ≤ Q t :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ sq_nonneg _
  change (∫ t in r..2*r, t*Q t) ≤ _
  have HE := unweightedEnergy_le h hF hr hρ s
  calc
    _ ≤ ∫ t in r..2*r, (2*r)*Q t :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuousOn_id.mul hQc).intervalIntegrable_of_Icc (by linarith))
        ((hQc.const_mul _).intervalIntegrable_of_Icc (by linarith))
        (fun t ht ↦ mul_le_mul_of_nonneg_right ht.2 (hQ t ht))
    _ = (2*r)*(∫ t in r..2*r, Q t) := intervalIntegral.integral_const_mul _ _
    _ ≤ (2*r)*(D*W) := mul_le_mul_of_nonneg_left hRect (by positivity)
    _ = (4+16*angularSpan^2)*r^2*(r*W) := by dsimp [D,angularSpan]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left HE (by positivity)

theorem tubeMean_periodic (h : IsControlledTube K L ρ lam c e₁ e₂) :
    Periodic (tubeMean c e₁ e₂ F r) L := by
  intro s
  have hX (t θ : ℝ) := tubePoint_periodic h (polar t θ) s
  simp only [tubeMean,intervalMean,pull,hX]

private theorem deriv_freeze_snd {f : ℝ × ℝ → ℝ} {s t : ℝ} (hf : DifferentiableAt ℝ f (s,t)) :
    deriv (fun s ↦ f (s,t)) s = fderiv ℝ f (s,t) (1,0) :=
  (hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv

theorem tubeMean_C1_bound (h : IsControlledTube K L ρ lam c e₁ e₂)
    (hF : ContDiffOn ℝ 1 F {x | r/2 < axisDist c x}) (hr : 0 < r) (hρ : 2*r < ρ) :
    ContDiff ℝ 1 (tubeMean c e₁ e₂ F r) ∧ ∀ s,
      (deriv (tubeMean c e₁ e₂ F r) s)^2 ≤
        (tubeSpeedBound K*lam)^2 / (angularSpan*r^2) * annularEnergy c e₁ e₂ F r s := by
  let J := Ioo (r/2) ρ
  let S : Set (ℝ × ℝ) := univ ×ˢ J
  let I := Icc r (2*r)
  let T := Icc (-π) π
  let u (p : ℝ × ℝ) (θ : ℝ) := pull c e₁ e₂ F p.1 (polar p.2 θ)
  let M (p : ℝ × ℝ) := intervalMean (-π) π (u p)
  let D (s t θ : ℝ) := deriv (fun q ↦ u (q,t) θ) s
  let a := tubeMean c e₁ e₂ F r
  let B := tubeSpeedBound K*lam
  have hB : 0 ≤ B := mul_nonneg (tubeSpeedBound_nonneg K) h.framed.pos.le
  have hS : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hI : I ⊆ J := fun _ hq ↦ ⟨by linarith [hq.1],hq.2.trans_lt hρ⟩
  have hr₂ : r < 2*r := by linarith
  have hπ : -π < π := by linarith [Real.pi_pos]
  have hu : ContDiffOn ℝ 1 (uncurry u) (S ×ˢ T) :=
    (polarPull_smooth h hr hF).mono (prod_mono_right (subset_univ _))
  have hM : ContDiffOn ℝ 1 M S := intervalMean_C1 hS hπ hu
  have haI : ContDiffOn ℝ 1 (uncurry fun s t ↦ M (s,t)) ((univ : Set ℝ) ×ˢ I) :=
    hM.mono (prod_mono_right hI)
  have ha : ContDiffOn ℝ 1 a univ := intervalMean_C1 isOpen_univ hr₂ haI
  refine ⟨contDiffOn_univ.mp ha,fun s ↦ ?_⟩
  have hD (t : ℝ) (ht : t ∈ I) (θ : ℝ) : ‖D s t θ‖ ≤ B * pullGrad c e₁ e₂ F s (polar t θ) := by
    have hz : polar t θ ∈ annulus (r / 2) ρ := polar_in_middle hr hρ ht θ
    have H := pull_deriv_s (F := F) h (r := r) hF s hz
    exact H
  have hdM (t : ℝ) (ht : t ∈ I) :
      deriv (fun q ↦ M (q,t)) s = intervalMean (-π) π (D s t) := by
    have hp : (s,t) ∈ S := ⟨mem_univ _,hI ht⟩
    have H := deriv_freeze_snd ((hM.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))
    have hMv := intervalMean_fderiv hS hπ (F := u) hu hp (1,0)
    change fderiv ℝ M (s,t) (1,0) = _ at hMv
    rw [H,hMv]
    apply congrArg (intervalMean (-π) π)
    funext θ
    have hu₀ := polarPull_smooth h hr hF
    have hmap : MapsTo (fun q : ℝ × ℝ ↦ (q,θ)) S (S ×ˢ univ) := fun q hq ↦ ⟨hq,mem_univ _⟩
    have hi : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ (q,θ)) S :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have hh := hu₀.comp hi hmap
    change ContDiffOn ℝ 1 (fun q ↦ u q θ) S at hh
    exact (deriv_freeze_snd ((hh.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp))).symm
  have hdA : deriv a s = intervalMean r (2*r) (fun t ↦ deriv (fun q ↦ M (q,t)) s) := by
    change fderiv ℝ a s 1 = intervalMean r (2*r) (fun t ↦ fderiv ℝ (fun q ↦ M (q,t)) s 1)
    exact intervalMean_fderiv isOpen_univ hr₂ haI (mem_univ s) 1
  have hcM : ContinuousOn (fun t ↦ deriv (fun q ↦ M (q,t)) s) I := by
    let A : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
    have hmap : MapsTo (fun t ↦ (s,t)) I S := fun t ht ↦ ⟨mem_univ _,hI ht⟩
    have hC := (hM.fderiv_of_isOpen hS (by norm_num : (0:ℕ∞ω)+1 ≤ 1)).continuousOn
    refine (A.continuous.comp_continuousOn (hC.comp (continuous_const.prodMk continuous_id).continuousOn hmap)).congr ?_
    intro t ht
    exact deriv_freeze_snd ((hM.contDiffAt (hS.mem_nhds (hmap ht))).differentiableAt (by simp))
  let G := polarEnergy c e₁ e₂ F s
  have hG := polarEnergy_continuous h hF hr hρ s
  have hcD (t : ℝ) (ht : t ∈ I) : ContinuousOn (D s t) T := by
    let A : (((ℝ × ℝ) × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1,0),0)
    have hC := (hu.fderivWithin (hS.uniqueDiffOn.prod (uniqueDiffOn_Icc hπ))
      (by norm_num : (0:ℕ∞ω)+1 ≤ 1)).continuousOn
    have hp : (s,t) ∈ S := ⟨mem_univ _,hI ht⟩
    have hm : MapsTo (fun θ : ℝ ↦ ((s,t),θ)) T (S ×ˢ T) := fun θ hθ ↦ ⟨hp,hθ⟩
    refine (A.continuous.comp_continuousOn (hC.comp
      (continuous_const.prodMk continuous_id).continuousOn hm)).congr (fun θ hθ ↦ ?_)
    have hθOpen : ((s,t),θ) ∈ S ×ˢ univ := ⟨hp,mem_univ _⟩
    have H := ((polarPull_smooth h hr hF).contDiffAt ((hS.prod isOpen_univ).mem_nhds hθOpen))
    have hE : fderivWithin ℝ (uncurry u) (S ×ˢ T) ((s,t),θ) = fderiv ℝ (uncurry u) ((s,t),θ) :=
      H.differentiableAt (by simp) |>.fderivWithin ((hS.uniqueDiffOn.prod (uniqueDiffOn_Icc hπ)) _ (hm hθ))
    change D s t θ = fderivWithin ℝ (uncurry u) (S ×ˢ T) ((s,t),θ) ((1,0),0)
    rw [hE]
    have hL : HasDerivAt (fun q : ℝ ↦ ((q,t),θ)) ((1,0),0) s :=
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).prodMk (hasDerivAt_const s θ)
    exact (H.differentiableAt (by simp) |>.hasFDerivAt.comp_hasDerivAt s hL).deriv
  let B' := B^2 * angularSpan⁻¹
  let W := ∫ t in r..2*r, ∫ θ in -π..π, G t θ
  have hB' : 0 ≤ B' := by dsimp [B']; positivity [angularSpan_pos]
  have hdb (t : ℝ) (ht : t ∈ I) :
      deriv (fun q ↦ M (q,t)) s ^ 2 ≤ B' * ∫ θ in -π..π, G t θ := by
    rw [hdM t ht]
    have hP (θ : ℝ) (hθ : θ ∈ T) : D s t θ ^2 ≤ B^2 * G t θ := by
      have H := pow_le_pow_left₀ (norm_nonneg _) (hD t ht θ) 2
      simpa only [Real.norm_eq_abs,sq_abs,mul_pow,G,polarEnergy] using H
    have hm : MapsTo (fun θ : ℝ ↦ (t,θ)) T (I ×ˢ T) := fun θ hθ ↦ ⟨ht,hθ⟩
    have H := hG.comp (continuous_const.prodMk continuous_id).continuousOn hm
    have hG₀ : ContinuousOn (G t) T := H
    refine (intervalMean_sq hπ (hcD t ht)).trans ((intervalMean_mono hπ
      ((hcD t ht).pow 2 |>.intervalIntegrable_of_Icc hπ.le)
      ((hG₀.const_mul (B^2)).intervalIntegrable_of_Icc hπ.le) hP).trans_eq ?_)
    rw [intervalMean,intervalIntegral.integral_const_mul]
    dsimp [B',angularSpan]
    ring
  have hW := unweightedEnergy_le h hF hr hρ s
  have hcG := intervalIntegral_continuousOn hπ.le hG
  rw [hdA]
  calc
    _ ≤ intervalMean r (2*r) (fun t ↦ deriv (fun q ↦ M (q,t)) s ^ 2) := intervalMean_sq hr₂ hcM
    _ ≤ intervalMean r (2*r) (fun t ↦ B' * ∫ θ in -π..π, G t θ) :=
      intervalMean_mono hr₂ ((hcM.pow 2).intervalIntegrable_of_Icc hr₂.le)
        ((hcG.const_mul B').intervalIntegrable_of_Icc hr₂.le) hdb
    _ = (B' / r^2) * (r*W) := by
      rw [intervalMean,show 2*r-r = r by ring,intervalIntegral.integral_const_mul]
      change r⁻¹ * (B' * W) = (B' / r^2) * (r*W)
      field_simp [hr.ne']
    _ ≤ _ := ((mul_le_mul_of_nonneg_left hW (div_nonneg hB' (sq_nonneg _))).trans_eq (by
      dsimp [B',B]
      simp only [div_eq_mul_inv, mul_inv]
      ring))

end GPFilament.Exterior
