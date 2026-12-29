/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorMean

/-! # Square oscillation about the product mean on a rectangle -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff Interval Topology

namespace GPFilament.Exterior

open PhaseKernel

theorem intervalIntegral_continuousOn {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set H} {a b : ℝ} (hab : a ≤ b) {F : H → ℝ → ℝ}
    (hF : ContinuousOn (uncurry F) (U ×ˢ Icc a b)) :
    ContinuousOn (fun p ↦ ∫ t in a..b, F p t) U := by
  let I := Icc a b
  let G (p : H) (t : I) := F p t
  let j (p : H × I) := (p.1,p.2.val)
  have hc : Continuous j := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hh : ContinuousOn (uncurry G) (U ×ˢ univ) :=
    hF.comp hc.continuousOn (fun _ hp ↦ ⟨hp.1,Subtype.property _⟩)
  exact (integral_continuousOn Field.intervalMeasure hh).congr
    (fun p _ ↦ (Field.integral_intervalMeasure hab (F p)).symm)

theorem rectangle_oscillation {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hu : Icc a b ⊆ U) (hv : Icc c d ⊆ V)
    {f : ℝ → ℝ → ℝ} (hf : ContDiffOn ℝ 1 (uncurry f) (U ×ˢ V))
    {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (uncurry G) (Icc a b ×ˢ Icc c d))
    {k : ℝ} (_hk : 0 ≤ k)
    (ht : ∀ t ∈ Icc a b, ∀ θ ∈ Icc c d, deriv (f · θ) t ^2 ≤ G t θ)
    (hθ : ∀ t ∈ Icc a b, ∀ θ ∈ Icc c d, deriv (f t) θ ^2 ≤ k * G t θ) :
    let m := intervalMean a b (fun t ↦ intervalMean c d (f t))
    (∫ t in a..b, ∫ θ in c..d, (f t θ-m)^2) ≤
      (2*(b-a)^2+2*(d-c)^2*k) * ∫ t in a..b, ∫ θ in c..d, G t θ := by
  let M (t : ℝ) := intervalMean c d (f t)
  let m := intervalMean a b M
  let I := Icc a b
  let J := Icc c d
  let G₁ (t : ℝ) := ∫ θ in c..d, G t θ
  let W := ∫ t in a..b, G₁ t
  have hd : 0 < d-c := sub_pos.mpr hcd
  have ha : 0 < b-a := sub_pos.mpr hab
  have hfb : ContDiffOn ℝ 1 (uncurry f) (U ×ˢ J) := hf.mono (prod_mono_right hv)
  have hM : ContDiffOn ℝ 1 M U := intervalMean_C1 hU hcd hfb
  have hMe (t : ℝ) (ht' : t ∈ U) :
      deriv M t = intervalMean c d (fun θ ↦ deriv (f · θ) t) := by
    simpa only [fderiv_apply_one_eq_deriv] using intervalMean_fderiv hU hcd hfb ht' (1:ℝ)
  have hG₁ : ContinuousOn G₁ I := intervalIntegral_continuousOn hcd.le hG
  have hGsl (t : ℝ) (ht' : t ∈ I) : ContinuousOn (G t) J :=
    hG.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ' ↦ ⟨ht',hθ'⟩)
  have htD (θ : ℝ) (hθ' : θ ∈ J) : ContDiffOn ℝ 1 (f · θ) U :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun t ht' ↦ ⟨ht',hv hθ'⟩)
  have hθD (t : ℝ) (ht' : t ∈ I) : ContDiffOn ℝ 1 (f t) V :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun θ hθ' ↦ ⟨hu ht',hθ'⟩)
  have htC (t : ℝ) (ht' : t ∈ I) : ContinuousOn (fun θ ↦ deriv (f · θ) t) J := by
    have hC := (hf.fderivWithin (hU.prod hV).uniqueDiffOn (by norm_num : (0:ℕ∞ω)+1 ≤ 1)).continuousOn
    let A : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1,0)
    have hmap : MapsTo (fun θ ↦ (t,θ)) J (U ×ˢ V) := fun θ hθ' ↦ ⟨hu ht',hv hθ'⟩
    refine (A.continuous.comp_continuousOn (hC.comp
      (continuous_const.prodMk continuous_id).continuousOn hmap)).congr (fun θ hθ' ↦ ?_)
    have hp := hmap hθ'
    have h := ((hf.contDiffAt ((hU.prod hV).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hv (s : ℝ) : HasDerivAt (fun x : ℝ ↦ (x,θ)) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s θ)
    have H := (h.comp_hasDerivAt t (hv t)).deriv
    change deriv (f · θ) t = fderivWithin ℝ (uncurry f) (U ×ˢ V) (t,θ) (1,0)
    rw [fderivWithin_of_mem_nhds ((hU.prod hV).mem_nhds hp)]
    exact H
  have hMt (t : ℝ) (ht' : t ∈ I) : deriv M t ^2 ≤ (d-c)⁻¹ * G₁ t := by
    rw [hMe t (hu ht')]
    have h := intervalMean_sq hcd (htC t ht')
    refine h.trans (intervalMean_mono hcd ?_ ?_ (ht t ht'))
    · exact ((htC t ht').pow 2).intervalIntegrable_of_Icc hcd.le
    · exact (hGsl t ht').intervalIntegrable_of_Icc hcd.le
  have hMtC : ContinuousOn (deriv M) I := (hM.deriv_of_isOpen hU (by norm_num : (0:ℕ∞ω)+1 ≤ 1)).continuousOn.mono hu
  have hMb (t : ℝ) (ht' : t ∈ I) : (M t-m)^2 ≤ (b-a)*((d-c)⁻¹ * W) := by
    have hD (q : ℝ) (hq : q ∈ I) : HasDerivAt M (deriv M q) q :=
      ((hM.contDiffAt (hU.mem_nhds (hu hq))).differentiableAt (by simp)).hasDerivAt
    refine (intervalMean_osc_sq hab hD hMtC ht').trans (mul_le_mul_of_nonneg_left ?_ ha.le)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab.le ((hMtC.pow 2).intervalIntegrable_of_Icc hab.le)
      ((hG₁.const_mul _).intervalIntegrable_of_Icc hab.le) hMt
  have hfbθ (t : ℝ) (ht' : t ∈ I) (θ : ℝ) (hθ' : θ ∈ J) :
      (f t θ-M t)^2 ≤ (d-c)*(k*G₁ t) := by
    have hD (q : ℝ) (hq : q ∈ J) : HasDerivAt (f t) (deriv (f t) q) q :=
      (((hθD t ht').contDiffAt (hV.mem_nhds (hv hq))).differentiableAt (by simp)).hasDerivAt
    have hDC : ContinuousOn (deriv (f t)) J :=
      ((hθD t ht').deriv_of_isOpen hV (by norm_num : (0:ℕ∞ω)+1 ≤ 1)).continuousOn.mono hv
    refine (intervalMean_osc_sq hcd hD hDC hθ').trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hcd.le ((hDC.pow 2).intervalIntegrable_of_Icc hcd.le)
      (((hGsl t ht').const_mul k).intervalIntegrable_of_Icc hcd.le) (hθ t ht')
  let B (t : ℝ) := 2*(d-c)*(k*G₁ t) + 2*(b-a)*((d-c)⁻¹*W)
  have hB (t : ℝ) (ht' : t ∈ I) (θ : ℝ) (hθ' : θ ∈ J) :
      (f t θ-m)^2 ≤ B t := by
    dsimp [B]
    nlinarith [hfbθ t ht' θ hθ', hMb t ht', sq_nonneg (f t θ-M t-(M t-m))]
  let Q (t : ℝ) := ∫ θ in c..d, (f t θ-m)^2
  have hQ (t : ℝ) (ht' : t ∈ I) : Q t ≤ (d-c)*B t := by
    have hC := (((hθD t ht').continuousOn.mono hv).sub (continuousOn_const (c := m))).pow 2
    exact (intervalIntegral.integral_mono_on hcd.le (hC.intervalIntegrable_of_Icc hcd.le)
      intervalIntegrable_const (hB t ht')).trans_eq (by rw [intervalIntegral.integral_const,smul_eq_mul])
  have hQc : ContinuousOn Q I := intervalIntegral_continuousOn hcd.le
    (((hf.continuousOn.mono (prod_mono hu hv)).sub continuousOn_const).pow 2)
  have hBc : ContinuousOn B I :=
    ((hG₁.const_mul k).const_mul (2*(d-c))).add (continuousOn_const (c := 2*(b-a)*((d-c)⁻¹*W)))
  have HH := intervalIntegral.integral_mono_on (μ := volume) hab.le (hQc.intervalIntegrable_of_Icc hab.le)
    ((hBc.const_mul _).intervalIntegrable_of_Icc hab.le) hQ
  change (∫ t in a..b, Q t) ≤ (2*(b-a)^2+2*(d-c)^2*k)*W
  refine HH.trans_eq ?_
  rw [intervalIntegral.integral_const_mul]
  have hBint : (∫ t in a..b, B t) =
      2*(d-c)*(k*W) + (b-a)*(2*(b-a)*((d-c)⁻¹*W)) := by
    change (∫ t in a..b, 2*(d-c)*(k*G₁ t)+2*(b-a)*((d-c)⁻¹*W)) = _
    have hi : IntervalIntegrable (fun t ↦ 2*(d-c)*(k*G₁ t)) volume a b :=
      ((hG₁.const_mul k).const_mul (2*(d-c))).intervalIntegrable_of_Icc hab.le
    rw [intervalIntegral.integral_add hi intervalIntegrable_const,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  rw [hBint]
  field_simp [hd.ne']
  ring

end GPFilament.Exterior
