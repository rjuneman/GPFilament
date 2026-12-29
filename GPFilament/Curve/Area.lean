/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.AreaKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Conservation of the vector area for the refined motion law -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

namespace Area

open _root_.GPFilament.Field

private theorem swap_intervals {a b d e : ℝ} (hab : a ≤ b) (hde : d ≤ e)
    {f : ℝ → ℝ → ℝ³} (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ Icc d e)) :
    (∫ x in a..b, ∫ y in d..e, f x y) = ∫ y in d..e, ∫ x in a..b, f x y := by
  simp only [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hde]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem continuousOn_base_slice {f : ℝ → ℝ → ℝ³} {S U : Set ℝ}
    (hf : ContinuousOn (uncurry f) (S ×ˢ U)) {r : ℝ} (hr : r ∈ U) :
    ContinuousOn (fun s ↦ f s r) S := by
  have hm : MapsTo (fun s : ℝ ↦ (s,r)) S (S ×ˢ U) := fun _ h ↦ ⟨h,hr⟩
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn hm

private theorem continuousOn_offset_slice {f : ℝ → ℝ → ℝ³} {S U : Set ℝ}
    (hf : ContinuousOn (uncurry f) (S ×ˢ U)) {s : ℝ} (hs : s ∈ S) :
    ContinuousOn (f s) U := by
  have hm : MapsTo (fun r : ℝ ↦ (s,r)) U (S ×ˢ U) := fun _ h ↦ ⟨hs,h⟩
  exact hf.comp (continuous_const.prodMk continuous_id).continuousOn hm

private theorem smooth_offset_slice {f : ℝ → ℝ → ℝ³} {S U : Set ℝ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (S ×ˢ U)) {s : ℝ} (hs : s ∈ S) :
    ContDiffOn ℝ ∞ (f s) U := by
  have hm : MapsTo (fun r : ℝ ↦ (s,r)) U (S ×ˢ U) := fun _ h ↦ ⟨hs,h⟩
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn hm

private theorem shift_integral {L : ℝ} {f : ℝ → ℝ³} (hf : Periodic f L) (r : ℝ) :
    (∫ s in (0:ℝ)..L, f (s+r)) = ∫ s in (0:ℝ)..L, f s := by
  rw [intervalIntegral.integral_comp_add_right,add_comm L r]
  simpa only [zero_add] using hf.intervalIntegral_add_eq r 0

private theorem crossed_fp_periodic {L T : ℝ} {γ : ℝ → ℝ → ℝ³}
    (hf : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (r : ℝ) :
    Periodic (fun s ↦ cross (finitePartIntegrand γ s t r) (deriv (γ · t) s)) L := by
  have hp := hf.embedded.periodic t ht
  have hd := periodic_deriv hp
  have hq := periodic_deriv hd
  intro s
  change cross (finitePartIntegrand γ (s+L) t r) (deriv (γ · t) (s+L)) = _
  unfold finitePartIntegrand unitTangent curvature
  have hγ (x : ℝ) : γ (x+L) t = γ x t := hp x
  rw [show s + L + r = s + r + L by ring,hγ s,hγ (s+r),hd s,hd (s+r),hq s]

private theorem crossed_fp_sub {L T : ℝ} {γ : ℝ → ℝ → ℝ³}
    (hf : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s r : ℝ) :
    cross (finitePartIntegrand γ s t r) (deriv (γ · t) s) =
      rawCrossed (γ · t) s r - ((2 * |r|)⁻¹ * (speed γ t)⁻¹) • deriv (deriv (γ · t)) s := by
  unfold finitePartIntegrand rawCrossed
  simp only [← Field.cross_apply, map_sub, sub_apply, map_smul, smul_apply,local_cross hf ht,smul_smul]

private theorem upper_offset_integral {L : ℝ} {c : ℝ → ℝ³} (hL : 0 < L)
    (hc : ContDiff ℝ ∞ c) (hp : Periodic c L) :
    (∫ s in (0:ℝ)..L, offsetBoundary c s (L/2)) = 0 := by
  let r := L/2
  have hr : 0 < r := half_pos hL
  let B (s : ℝ) := offsetBoundary c s r
  have hd := periodic_deriv hp
  have hneg (s : ℝ) : B (s+r) = -B s := by
    have H : s+r+r = s+L := by dsimp [r]; ring
    simp only [B,offsetBoundary_of_pos hc _ hr,H,hp s,hd s]
    rw [← norm_neg (c (s+r)-c s),neg_sub,← neg_sub (deriv c s),smul_neg]
  have hper : Periodic B L := by
    intro s
    rw [show s+L = s+r+r by dsimp [r]; ring,hneg,hneg,neg_neg]
  have H := shift_integral hper r
  simp only [hneg,intervalIntegral.integral_neg] at H
  let I := ∫ s in (0:ℝ)..L, B s
  change -I = I at H
  have H' : (2:ℝ) • I = 0 := by
    calc
      _ = I - (-I) := by module
      _ = 0 := by rw [H,sub_self]
  exact (smul_eq_zero.mp H').resolve_left (by norm_num)

set_option maxHeartbeats 1500000 in
private theorem integrated_paired {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (hf : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ s in (0:ℝ)..L, ∫ r in (0:ℝ)..L/2,
      areaDensity (γ · t) s r - areaDensity (γ · t) s (-r)) = 0 := by
  let c := (γ · t)
  let b := L/2
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 b
  let A (s r : ℝ) := areaDensity c s r - areaDensity c s (-r)
  let B := offsetBoundary c
  let B' (s r : ℝ) := derivWithin (B s) (Icc 0 b) r
  have hb : 0 < b := half_pos hL
  have hc : ContDiff ℝ ∞ c := contDiff_slice hf.embedded.smooth ht
  have hp : Periodic c L := hf.embedded.periodic t ht
  have hd := periodic_deriv hp
  have hA₀ : ContinuousOn (uncurry (areaDensity c)) (univ ×ˢ Icc (-b) b) :=
    areaDensity_continuous hL hf.embedded ht
  have hA : ContinuousOn (uncurry A) S := (pairedDensity_smooth hL hf.embedded ht).continuousOn
  have hdom : S ⊆ {p : ℝ × ℝ | dividedDiff c p.1 p.2 ≠ 0} :=
    fun p hx ↦ chord_diff_ne_zero hL hf.embedded ht p.1 p.2 (by
      rw [abs_of_nonneg hx.2.1]; exact hx.2.2)
  have hB : ContDiffOn ℝ ∞ (uncurry B) S := (offsetBoundary_smooth hc).mono hdom
  have hB' : ContinuousOn (uncurry B') S := (contDiffOn_derivWithin hb hB).continuousOn
  have hA_swap := swap_intervals hL.le hb.le (hA.mono fun _ hx ↦ ⟨mem_univ _,hx.2⟩)
  have hB_swap := swap_intervals hL.le hb.le (hB'.mono fun _ hx ↦ ⟨mem_univ _,hx.2⟩)
  change (∫ s in (0:ℝ)..L, ∫ r in (0:ℝ)..b, A s r) = 0
  rw [hA_swap]
  have he : (∫ r in (0:ℝ)..b, ∫ s in (0:ℝ)..L, A s r) =
      ∫ r in (0:ℝ)..b, ∫ s in (0:ℝ)..L, B' s r := by
    apply intervalIntegral.integral_congr_uIoo
    intro r hr
    rw [uIoo_of_le hb.le] at hr
    have hn (s : ℝ) : c s-c (s+r) ≠ 0 :=
      chord_ne_zero hL hf.embedded ht s r hr.1.ne' (by rw [abs_of_pos hr.1]; exact hr.2.le)
    let G (s : ℝ) := cross (finitePartIntegrand γ s t (-r)) (deriv c s)
    let κ := (2*r)⁻¹ * (speed γ t)⁻¹
    let Q := deriv (deriv c)
    have hG : (∫ s in (0:ℝ)..L, G (s+r)) = ∫ s in (0:ℝ)..L, G s :=
      shift_integral (crossed_fp_periodic hf ht (-r)) r
    have hG' (s : ℝ) : G s = -areaDensity c s (-r) := by
      change cross (finitePartIntegrand γ s t (-r)) (deriv c s) = _
      rw [crossed_finitePartIntegrand hL hf ht s (-r) (neg_ne_zero.mpr hr.1.ne')
        (by rw [abs_neg,abs_of_pos hr.1]; exact hr.2.le),abs_neg,abs_of_pos hr.1,
        mul_neg,inv_mul_cancel₀ hr.1.ne',neg_one_smul]
    have hpos (s : ℝ) : cross (finitePartIntegrand γ s t r) (deriv c s) = areaDensity c s r := by
      rw [crossed_finitePartIntegrand hL hf ht s r hr.1.ne'
        (by rw [abs_of_pos hr.1]; exact hr.2.le),abs_of_pos hr.1,inv_mul_cancel₀ hr.1.ne',one_smul]
    have hcA (h : ℝ) (hh : h ∈ Icc (-b) b) : Continuous (fun s ↦ areaDensity c s h) :=
      continuousOn_univ.mp (continuousOn_base_slice hA₀ hh)
    have hi₁ := (hcA r ⟨by linarith [hr.1],hr.2.le⟩).intervalIntegrable (μ := volume) 0 L
    have hi₂ : IntervalIntegrable G volume 0 L := by
      have H : G = fun s ↦ -areaDensity c s (-r) := funext hG'
      rw [H]
      exact ((hcA (-r) ⟨neg_le_neg hr.2.le,by linarith [hr.1]⟩).neg).intervalIntegrable _ _
    have hi₃ : IntervalIntegrable (fun s ↦ G (s+r)) volume 0 L := by
      have H : Continuous G := by
        rw [show G = fun s ↦ -areaDensity c s (-r) from funext hG']
        exact (hcA (-r) ⟨neg_le_neg hr.2.le,by linarith [hr.1]⟩).neg
      have hshift : Continuous (fun s : ℝ ↦ s+r) := continuous_id.add continuous_const
      exact (H.comp hshift).intervalIntegrable _ _
    have hAeq : (∫ s in (0:ℝ)..L, A s r) =
        ∫ s in (0:ℝ)..L, areaDensity c s r + G (s+r) := by
      simp only [A,sub_eq_add_neg,← hG']
      rw [intervalIntegral.integral_add hi₁ hi₂,intervalIntegral.integral_add hi₁ hi₃,hG]
    have hSpace : ContDiff ℝ ∞ (fun s ↦ spaceBoundary c s r) := by
      have hs : ContDiff ℝ ∞ (fun s : ℝ ↦ s+r) := contDiff_id.add contDiff_const
      have H : ContDiff ℝ ∞ (fun s ↦ c s-c (s+r)) := hc.sub (hc.comp hs)
      have K := (H.norm ℝ hn).inv (fun s ↦ norm_ne_zero_iff.mpr (hn s))
      exact K.smul ((smooth_deriv hc).comp hs)
    have hSpacep : Periodic (fun s ↦ spaceBoundary c s r) L := by
      intro s
      change spaceBoundary c (s+L) r = spaceBoundary c s r
      unfold spaceBoundary
      rw [show s+L+r = s+r+L by ring,hp s,hp (s+r),hd (s+r)]
    have hQ : Continuous Q := (smooth_deriv (smooth_deriv hc)).continuous
    have hZ : (∫ s in (0:ℝ)..L, κ • Q s) = 0 := by
      rw [intervalIntegral.integral_smul,integral_deriv_periodic (smooth_deriv hc) hd,smul_zero]
    have hZshift : (∫ s in (0:ℝ)..L, κ • Q (s+r)) = 0 := by
      rw [shift_integral (show Periodic (fun s ↦ κ • Q s) L from fun s ↦
        congrArg (κ • ·) (periodic_deriv hd s)) r,hZ]
    have hBslice : ContinuousOn (fun s ↦ B' s r) (Icc 0 L) :=
      (continuousOn_base_slice hB' ⟨hr.1.le,hr.2.le⟩).mono (subset_univ _)
    have H (s : ℝ) : areaDensity c s r + G (s+r) =
        (deriv (fun s ↦ spaceBoundary c s r) s + B' s r) - κ • Q s - κ • Q (s+r) := by
      rw [← hpos s,crossed_fp_sub hf ht s r,abs_of_pos hr.1]
      change _ - κ • Q s + cross (finitePartIntegrand γ (s+r) t (-r)) (deriv c (s+r)) = _
      rw [crossed_fp_sub hf ht (s+r) (-r),abs_neg,abs_of_pos hr.1]
      have hD (s : ℝ) : DifferentiableAt ℝ (B s) r :=
        ((hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (show MapsTo (fun h : ℝ ↦ (s,h)) (Icc 0 b) S from fun _ hh ↦ ⟨mem_univ _,hh⟩)).differentiableOn
          (by simp) r ⟨hr.1.le,hr.2.le⟩).differentiableAt (Icc_mem_nhds hr.1 hr.2)
      unfold B'
      rw [(hD s).derivWithin (uniqueDiffOn_Icc hb r ⟨hr.1.le,hr.2.le⟩),← paired_raw_eq hc s hr.1 (hn s)]
      abel
    change (∫ s in (0:ℝ)..L, A s r) = ∫ s in (0:ℝ)..L, B' s r
    rw [hAeq]
    simp only [H]
    have hSpaceI : IntervalIntegrable (fun s ↦ deriv (fun s ↦ spaceBoundary c s r) s) volume 0 L :=
      (smooth_deriv hSpace).continuous.intervalIntegrable _ _
    have hI := hSpaceI.add (hBslice.intervalIntegrable_of_Icc hL.le)
    have hJ : IntervalIntegrable (fun s ↦ κ • Q s) volume 0 L :=
      (hQ.const_smul κ).intervalIntegrable _ _
    have hK : IntervalIntegrable (fun s ↦ κ • Q (s+r)) volume 0 L :=
      ((hQ.const_smul κ).comp (show Continuous (fun s : ℝ ↦ s+r) from
        continuous_id.add continuous_const)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hI.sub hJ) hK,intervalIntegral.integral_sub hI hJ,
      intervalIntegral.integral_add hSpaceI (hBslice.intervalIntegrable_of_Icc hL.le),
      integral_deriv_periodic hSpace hSpacep,hZ,hZshift,zero_add,sub_zero,sub_zero]
  rw [he,← hB_swap]
  have hFTC (s : ℝ) : (∫ r in (0:ℝ)..b, B' s r) = B s b - B s 0 := by
    have hbs : ContDiffOn ℝ ∞ (B s) (Icc 0 b) :=
      smooth_offset_slice hB (mem_univ s)
    have hc' : ContinuousOn (B' s) (Icc 0 b) :=
      continuousOn_offset_slice hB' (mem_univ s)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hbs.continuousOn _ (hc'.intervalIntegrable_of_Icc hb.le)
    intro r hr
    have hd' := hbs.differentiableOn (by simp) r ⟨hr.1.le,hr.2.le⟩
    exact hd'.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  simp only [hFTC]
  have hBs (r : ℝ) (hr : r ∈ Icc 0 b) : Continuous (fun s ↦ B s r) :=
    continuousOn_univ.mp (continuousOn_base_slice hB.continuousOn hr)
  have h0 : (∫ s in (0:ℝ)..L, B s 0) = 0 := by
    have hspeed (s : ℝ) : ‖deriv c s‖ = speed γ t := hf.norm_deriv t ht s
    simp only [B,offsetBoundary,diff_zero,hspeed,intervalIntegral.integral_neg,intervalIntegral.integral_smul,
      integral_deriv_periodic (smooth_deriv hc) hd,smul_zero,neg_zero]
  rw [intervalIntegral.integral_sub ((hBs b ⟨hb.le,le_rfl⟩).intervalIntegrable _ _)
    ((hBs 0 ⟨le_rfl,hb.le⟩).intervalIntegrable _ _),h0,upper_offset_integral hL hc hp,sub_zero]

private theorem integral_of_signed {b : ℝ} (hb : 0 < b) {J D : ℝ → ℝ³}
    (hi : IntervalIntegrable J volume (-b) b) (hc : ContinuousOn D (Icc (-b) b))
    (hpos : EqOn J D (Ioo 0 b)) (hneg : ∀ r ∈ Ioo 0 b, J (-r) = -D (-r)) :
    (∫ r in -b..b, J r) = ∫ r in (0:ℝ)..b, D r - D (-r) := by
  have h₁ := hi.mono_set' (c := 0) (d := b) (by
    rw [uIoc_of_le hb.le,uIoc_of_le (by linarith : -b ≤ b)]
    exact Ioc_subset_Ioc_left (neg_nonpos.mpr hb.le))
  have h₂ := hi.mono_set' (c := -b) (d := 0) (by
    rw [uIoc_of_le (neg_nonpos.mpr hb.le),uIoc_of_le (by linarith : -b ≤ b)]
    exact Ioc_subset_Ioc_right hb.le)
  have i₁ : IntervalIntegrable D volume 0 b :=
    (hc.mono (Icc_subset_Icc_left (neg_nonpos.mpr hb.le))).intervalIntegrable_of_Icc hb.le
  have i₂ : IntervalIntegrable (fun r ↦ D (-r)) volume 0 b :=
    (hc.comp continuous_neg.continuousOn
      (show MapsTo (fun r : ℝ ↦ -r) (Icc 0 b) (Icc (-b) b) from fun _ hr ↦
        ⟨neg_le_neg hr.2,(neg_nonpos.mpr hr.1).trans hb.le⟩)).intervalIntegrable_of_Icc hb.le
  have H₁ : (∫ r in (0:ℝ)..b, J r) = ∫ r in (0:ℝ)..b, D r :=
    intervalIntegral.integral_congr_uIoo (by rwa [uIoo_of_le hb.le])
  have H₂ : (∫ r in (0:ℝ)..b, J (-r)) = ∫ r in (0:ℝ)..b, -D (-r) :=
    intervalIntegral.integral_congr_uIoo (by rwa [uIoo_of_le hb.le])
  have HR : (∫ r in (0:ℝ)..b, J (-r)) = ∫ r in -b..(0:ℝ), J r := by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals h₂ h₁,← HR,H₂,H₁,
    intervalIntegral.integral_neg,intervalIntegral.integral_sub i₁ i₂,sub_eq_add_neg,add_comm]

end Area

open _root_.GPFilament.Field Area

set_option maxHeartbeats 1000000 in
private theorem finitePart_cross_density {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (hγ : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    cross (finitePart L γ s t) (deriv (γ · t) s) =
      ∫ r in (0:ℝ)..L/2, areaDensity (γ · t) s r - areaDensity (γ · t) s (-r) := by
  let c := (γ · t)
  let b := L/2
  have hb : 0 < b := half_pos hL
  have hc : ContinuousOn (uncurry (areaDensity c)) (univ ×ˢ Icc (-b) b) :=
    areaDensity_continuous hL hγ.embedded ht
  let J (r : ℝ) := cross (finitePartIntegrand γ s t r) (deriv c s)
  let D (r : ℝ) := areaDensity c s r
  let C : ℝ³ →L[ℝ] ℝ³ := cross.flip (deriv c s)
  have hF := (finitePartIntegrand_eq hL hγ ht s).2
  have hJ : IntervalIntegrable J volume (-b) b := ⟨C.integrable_comp hF.1,C.integrable_comp hF.2⟩
  have hcn : ContinuousOn D (Icc (-b) b) :=
    continuousOn_offset_slice hc (mem_univ s)
  change C (∫ r in -b..b, finitePartIntegrand γ s t r) =
    ∫ r in (0:ℝ)..b, D r - D (-r)
  rw [← C.intervalIntegral_comp_comm hF]
  change (∫ r in -b..b, J r) = _
  apply integral_of_signed hb hJ hcn
  · intro r hr
    change cross (finitePartIntegrand γ s t r) (deriv c s) = D r
    rw [crossed_finitePartIntegrand hL hγ ht s r hr.1.ne' (by rw [abs_of_pos hr.1]; exact hr.2.le),
      abs_of_pos hr.1,inv_mul_cancel₀ hr.1.ne',one_smul]
  · intro r hr
    change cross (finitePartIntegrand γ s t (-r)) (deriv c s) = -D (-r)
    rw [crossed_finitePartIntegrand hL hγ ht s (-r) (neg_ne_zero.mpr hr.1.ne')
      (by rw [abs_neg,abs_of_pos hr.1]; exact hr.2.le),abs_neg,abs_of_pos hr.1,
      mul_neg,inv_mul_cancel₀ hr.1.ne',neg_one_smul]

/-- The finite-part field does not change the vector area of a loop of constant speed. -/
theorem integral_finitePart_cross {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (hγ : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..L, finitePart L γ s t ×ₑ deriv (γ · t) s = 0 := by
  change (∫ s in (0:ℝ)..L, cross (finitePart L γ s t) (deriv (γ · t) s)) = 0
  simp only [finitePart_cross_density hL hγ ht]
  exact Area.integrated_paired hL hγ ht

/-- The corrected velocity of any loop of constant speed does not change the vector area. -/
theorem integral_correctedVelocity_cross {L T : ℝ} (hL : 0 < L) (δ ε : ℝ) (w : ℝ → ℝ)
    {γ : ℝ → ℝ → ℝ³} (hγ : IsConstantSpeedFamily L T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..L, correctedVelocity L δ ε w γ s t ×ₑ deriv (γ · t) s = 0 := by
  let c := (γ · t)
  let Q := deriv (deriv c)
  let A (s : ℝ) := (speed γ t)⁻¹ • Q s
  let N (s : ℝ) := cross (finitePart L γ s t) (deriv c s)
  let κ := Real.log (L * speed γ t) + coreConstant w (δ / ε)
  let η := |Real.log ε|⁻¹
  have he (s : ℝ) : cross (correctedVelocity L δ ε w γ s t) (deriv c s) =
      (1+η*κ) • A s + η • N s := by
    have H : cross (unitTangent γ s t) (deriv c s) = 0 := by
      change cross ((speed γ t)⁻¹ • deriv c s) (deriv c s) = 0
      rw [map_smul,smul_apply,cross_self,smul_zero]
    have Hl : cross (cross (unitTangent γ s t) (curvature γ s t)) (deriv c s) = A s :=
      local_cross hγ ht s
    unfold correctedVelocity
    simp only [← Field.cross_apply,map_add,add_apply,map_sub,sub_apply,map_smul,smul_apply,
      Hl,H,smul_zero,sub_zero]
    change A s + η • (κ • A s + N s) = _
    module
  change (∫ s in (0:ℝ)..L, cross (correctedVelocity L δ ε w γ s t) (deriv c s)) = 0
  simp only [he]
  have hc := contDiff_slice hγ.embedded.smooth ht
  have hQ : Continuous Q := (smooth_deriv (smooth_deriv hc)).continuous
  have hA : Continuous A := hQ.const_smul (speed γ t)⁻¹
  have ha : IntervalIntegrable A volume 0 L := hA.intervalIntegrable _ _
  have hn : IntervalIntegrable N volume 0 L := by
    let b := L/2
    have hb : 0 < b := half_pos hL
    let F (s r : ℝ) := areaDensity c s r - areaDensity c s (-r)
    have hF : ContDiffOn ℝ ∞ (uncurry F) (((univ : Set ℝ) ∩ univ) ×ˢ Icc 0 b) := by
      rw [inter_univ]
      exact pairedDensity_smooth hL hγ.embedded ht
    have hN := PhaseKernel.interval_integral_contDiffOn convex_univ isOpen_univ
      (by rw [inter_univ]; exact uniqueDiffOn_univ) hb hF
    rw [inter_univ] at hN
    have hEq : N = fun s ↦ ∫ r in (0:ℝ)..b, F s r := funext (finitePart_cross_density hL hγ ht)
    rw [hEq]
    exact (contDiffOn_univ.mp hN).continuous.intervalIntegrable _ _
  have h₁ : IntervalIntegrable (fun s ↦ (1+η*κ) • A s) volume 0 L := ha.smul (1+η*κ)
  have h₂ : IntervalIntegrable (fun s ↦ η • N s) volume 0 L := hn.smul η
  have hN₀ : (∫ s in (0:ℝ)..L, N s) = 0 := integral_finitePart_cross hL hγ ht
  have hA₀ : (∫ s in (0:ℝ)..L, A s) = 0 := by
    change (∫ s in (0:ℝ)..L, (speed γ t)⁻¹ • deriv (deriv c) s) = 0
    rw [intervalIntegral.integral_smul,integral_deriv_periodic (smooth_deriv hc)
      (periodic_deriv (hγ.embedded.periodic t ht)),smul_zero]
  rw [intervalIntegral.integral_add h₁ h₂]
  have hi₁ : (∫ s in (0:ℝ)..L, (1+η*κ) • A s) = 0 := by
    rw [intervalIntegral.integral_smul (f := A),hA₀,smul_zero]
  have hi₂ : (∫ s in (0:ℝ)..L, η • N s) = 0 := by
    rw [intervalIntegral.integral_smul (f := N),hN₀,smul_zero]
  rw [hi₁,hi₂,add_zero]

/-- C14: the vector area of a solution of the refined law is constant. -/
theorem vector_area_constant {L T δ ε : ℝ} (hL : 0 < L) (hT : 0 < T)
    {w : ℝ → ℝ} {γ₀ γ : ℝ → ℝ → ℝ³} {a : ℝ → ℝ → ℝ}
    (h : SolvesRefinedLaw L T δ ε w γ₀ γ a) :
    ∀ t ∈ Icc 0 T, vectorArea L (γ · t) = vectorArea L (γ · 0) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun t ↦ vectorArea L (γ · t)) 0 (Icc 0 T) t := by
    have H := hasDerivWithinAt_vectorArea hT h.constant_speed.embedded.smooth h.constant_speed.embedded.periodic ht
    convert H using 1
    symm
    calc
      _ = ∫ s in (0:ℝ)..L, correctedVelocity L δ ε w γ s t ×ₑ deriv (γ · t) s := by
        apply intervalIntegral.integral_congr
        intro s _
        change cross (derivWithin (γ s) (Icc 0 T) t) (deriv (γ · t) s) =
          cross (correctedVelocity L δ ε w γ s t) (deriv (γ · t) s)
        rw [h.velocity t ht]
        simp only [map_add,add_apply,map_smul,smul_apply,unitTangent,cross_self,
          smul_zero,zero_add]
      _ = 0 := integral_correctedVelocity_cross hL δ ε w h.constant_speed ht
  apply eq_of_derivWithin_eq (fun t ht ↦ (hd t ht).differentiableWithinAt) (differentiableOn_const (vectorArea L (γ · 0)))
  · intro t ht
    rw [(hd t (Ico_subset_Icc_self ht)).derivWithin (uniqueDiffOn_Icc hT _ (Ico_subset_Icc_self ht)),
      derivWithin_fun_const]
  · rfl

end GPFilament

end
