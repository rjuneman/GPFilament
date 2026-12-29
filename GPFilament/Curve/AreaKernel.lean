/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.AreaBasic
import all GPFilament.Curve.FinitePart
import all GPFilament.Curve.FinitePartIdentities

/-! # The regularized kernel and its symmetrized divergence -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.Area

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open _root_.GPFilament.Field

theorem chord_diff_ne_zero {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (h : IsEmbeddedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s r : ℝ) (hr : |r| ≤ L/2) :
    dividedDiff (γ · t) s r ≠ 0 :=
  diff_ne_zero hL h ht s hr

theorem chord_ne_zero {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (h : IsEmbeddedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s r : ℝ)
    (h₀ : r ≠ 0) (hr : |r| ≤ L/2) : γ s t - γ (s+r) t ≠ 0 :=
  sub_ne_zero.mpr (shift_nonzero hL h ht s h₀ hr).symm

/-- The continuous coefficient of the sign in the desingularized finite-part integrand. -/
def areaDensity (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  cross (∫ r in (0:ℝ)..1, offsetSource ((
    dividedDiff c s (r*h), dividedDiffDeriv c s (r*h),
    Field.average (deriv (deriv (deriv c))) 2 s (r*h)) : ℝ³ × ℝ³ × ℝ³)) (deriv c s)

theorem areaDensity_smooth {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (hf : IsEmbeddedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ ∞ (uncurry (areaDensity (γ · t))) (univ ×ˢ Icc (-(L/2)) (L/2)) := by
  let c : ℝ → ℝ³ := (γ · t)
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc (-(L/2)) (L/2)
  let A (p : (ℝ × ℝ) × ℝ) := (p.1.1,p.2*p.1.2)
  have hc := contDiff_slice hf.smooth ht
  have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ curveData c p.1 p.2) :=
    (diff_smooth hc).prodMk ((diffDeriv_smooth hc).prodMk
      (average_smooth (smooth_deriv (smooth_deriv (smooth_deriv hc))) 2))
  have ha : ContDiff ℝ ∞ A := contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
  have hmap : MapsTo ((fun q : ℝ × ℝ ↦ curveData c q.1 q.2) ∘ A)
      ((S ∩ univ) ×ˢ Icc 0 1) jetDomain := by
    intro p hp
    change dividedDiff c p.1.1 (p.2*p.1.2) ≠ 0
    apply chord_diff_ne_zero hL hf ht
    rw [abs_mul,abs_of_nonneg hp.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.2.2).trans (abs_le.mpr hp.1.1.2)
  have hs : Convex ℝ S := convex_univ.prod (convex_Icc _ _)
  have hsu : UniqueDiffOn ℝ (S ∩ univ) := by
    rw [inter_univ]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith))
  have H := PhaseKernel.interval_integral_contDiffOn hs isOpen_univ hsu (by norm_num : (0:ℝ) < 1)
    (F := fun p r ↦ offsetSource (curveData c p.1 (r*p.2)))
    (offsetSource_smooth.comp (hd.comp ha).contDiffOn hmap)
  rw [inter_univ] at H
  exact ((cross.contDiff.comp_contDiffOn H).clm_apply
    (((smooth_deriv hc).comp contDiff_fst).contDiffOn))

theorem areaDensity_continuous {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (hf : IsEmbeddedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (uncurry (areaDensity (γ · t))) (univ ×ˢ Icc (-(L/2)) (L/2)) :=
  (areaDensity_smooth hL hf ht).continuousOn

set_option maxHeartbeats 800000 in
theorem pairedDensity_smooth {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (hf : IsEmbeddedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦
      areaDensity (γ · t) p.1 p.2 - areaDensity (γ · t) p.1 (-p.2)) (univ ×ˢ Icc 0 (L/2)) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 (L/2)
  let U : Set (ℝ × ℝ) := univ ×ˢ Icc (-(L/2)) (L/2)
  let A (p : ℝ × ℝ) := (p.1,-p.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk contDiff_snd.neg
  have hmap : MapsTo A S U := fun _ h ↦
    ⟨h.1,neg_le_neg h.2.2,(neg_nonpos.mpr h.2.1).trans (half_pos hL).le⟩
  have hS : S ⊆ U := fun _ hx ↦ ⟨hx.1,Icc_subset_Icc_left (neg_nonpos.mpr (half_pos hL).le) hx.2⟩
  let F := uncurry (areaDensity (γ · t))
  have H : ContDiffOn ℝ ∞ F U := areaDensity_smooth hL hf ht
  have K : ContDiffOn ℝ ∞ (F ∘ A) S := H.comp hA.contDiffOn hmap
  exact (H.mono hS).sub K

theorem crossed_finitePartIntegrand {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³}
    (hf : IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s h : ℝ)
    (h₀ : h ≠ 0) (hh : |h| ≤ L/2) :
    cross (finitePartIntegrand γ s t h) (deriv (γ · t) s) =
      (|h|⁻¹*h) • areaDensity (γ · t) s h := by
  let c := (γ · t)
  have hc := contDiff_slice hf.embedded.smooth ht
  have hn (r : ℝ) (hr : r ∈ Icc (-(L/2)) (L/2)) : dividedDiff c s r ≠ 0 :=
    chord_diff_ne_zero hL hf.embedded ht s r (abs_le.mpr hr)
  have hs : ContinuousOn (fun r ↦ offsetSource (curveData c s r)) (Icc (-(L/2)) (L/2)) := by
    apply offsetSource_smooth.continuousOn.comp _ (fun r hr ↦ hn r hr)
    exact (((diff_smooth hc).prodMk ((diffDeriv_smooth hc).prodMk
      (average_smooth (smooth_deriv (smooth_deriv (smooth_deriv hc))) 2))).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
  have hd := scale_sub_eq hL (f := fieldNumerator c s)
    (f' := fun r ↦ offsetSource (curveData c s r))
    (fun r hr ↦ deriv_curveNumerator hc s r (hn r hr)) hs ⟨h,abs_le.mp hh⟩
  rw [(finitePartIntegrand_eq hL hf ht s).1 h h₀ hh,← hd,smul_smul,map_smul,smul_apply]
  rfl

theorem local_cross {L T : ℝ} {γ : ℝ → ℝ → ℝ³} (hf : IsConstantSpeedFamily L T γ)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    cross (cross (unitTangent γ s t) (curvature γ s t)) (deriv (γ · t) s) =
      (speed γ t)⁻¹ • deriv (deriv (γ · t)) s := by
  let c := (γ · t)
  let lam := speed γ t
  have hp : 0 < lam := norm_pos_iff.mpr (hf.embedded.deriv_ne_zero t ht 0)
  have hc := smooth_deriv (contDiff_slice hf.embedded.smooth ht)
  have d := (((hc.differentiable (by simp)) s).hasDerivAt).norm_sq
  have H : (fun x ↦ ‖deriv c x‖^2) = fun _ ↦ lam^2 := funext fun x ↦
    congrArg (·^2) (hf.norm_deriv t ht x)
  rw [H] at d
  have he := d.deriv
  rw [deriv_const] at he
  have horth : ⟪deriv (deriv c) s,deriv c s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    linarith only [he]
  change cross (cross (lam⁻¹ • deriv c s) ((lam^2)⁻¹ • deriv (deriv c) s)) (deriv c s) = _
  simp only [map_smul,smul_apply,smul_smul,cross_cross,real_inner_self_eq_norm_sq,
    horth,zero_smul,sub_zero]
  congr 1
  change _ = lam⁻¹
  rw [show ‖deriv c s‖ = lam from hf.norm_deriv t ht s]
  field_simp [hp.ne']

def rawCrossed (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  (‖c s-c (s+h)‖^3)⁻¹ • cross (cross (deriv c (s+h)) (c s-c (s+h))) (deriv c s)

def spaceBoundary (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  ‖c s-c (s+h)‖⁻¹ • deriv c (s+h)

/-- The offset boundary potential extends smoothly through offset zero using divided differences. -/
def offsetBoundary (c : ℝ → ℝ³) (s h : ℝ) : ℝ³ :=
  -(‖dividedDiff c s h‖⁻¹ • dividedDiff (deriv c) s h)

theorem offsetBoundary_smooth {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) :
    ContDiffOn ℝ ∞ (uncurry (offsetBoundary c))
      {p : ℝ × ℝ | dividedDiff c p.1 p.2 ≠ 0} := by
  have hn := (diff_smooth hc).contDiffOn.norm ℝ
    (show ∀ p : ℝ × ℝ, p ∈ {p | dividedDiff c p.1 p.2 ≠ 0} → dividedDiff c p.1 p.2 ≠ 0 from fun _ hp ↦ hp)
  exact ((hn.inv (fun p hp ↦ norm_ne_zero_iff.mpr hp)).smul
    (diff_smooth (smooth_deriv hc)).contDiffOn).neg

theorem offsetBoundary_of_pos {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    offsetBoundary c s h = ‖c s-c (s+h)‖⁻¹ • (deriv c s-deriv c (s+h)) := by
  have hR : c s - c (s+h) = -(h • dividedDiff c s h) := by
    rw [dividedDiff_eq hc]; abel
  have hv : deriv c s - deriv c (s+h) = -(h • dividedDiff (deriv c) s h) := by
    rw [dividedDiff_eq (smooth_deriv hc)]; abel
  rw [offsetBoundary,hR,hv,norm_neg,norm_smul,Real.norm_of_nonneg hh.le,mul_inv,smul_neg,smul_smul]
  congr 1
  rw [mul_comm h⁻¹, mul_assoc,inv_mul_cancel₀ hh.ne',mul_one]

private theorem hasDerivAt_inv_norm {f : ℝ → ℝ³} {y : ℝ³} {x : ℝ}
    (hf : HasDerivAt f y x) (h : f x ≠ 0) :
    HasDerivAt (fun x ↦ ‖f x‖⁻¹) (-⟪f x,y⟫_ℝ * (‖f x‖^3)⁻¹) x := by
  have hn := norm_ne_zero_iff.mpr h
  have H := (hf.norm_sq.sqrt (pow_ne_zero _ hn)).inv (by rwa [Real.sqrt_sq (norm_nonneg _)])
  simp only [Real.sqrt_sq (norm_nonneg _)] at H
  convert H using 1
  field_simp [hn]

/-- In shifted coordinates the symmetrized raw kernel is a divergence in base and offset. -/
theorem paired_raw_eq {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s : ℝ)
    {h : ℝ} (hh : 0 < h) (hn : c s-c (s+h) ≠ 0) :
    rawCrossed c s h + rawCrossed c (s+h) (-h) =
      deriv (fun s ↦ spaceBoundary c s h) s + deriv (offsetBoundary c s) h := by
  let T := deriv c
  let X := c s-c (s+h)
  have hc₁ (x : ℝ) := ((hc.differentiable (by simp)) x).hasDerivAt
  have hc₂ (x : ℝ) := (((smooth_deriv hc).differentiable (by simp)) x).hasDerivAt
  have d₁ : HasDerivAt (fun s ↦ c s-c (s+h)) (T s-T (s+h)) s :=
    (hc₁ s).sub (HasDerivAt.comp_add_const s h (hc₁ (s+h)))
  have d₂ : HasDerivAt (fun h ↦ c s-c (s+h)) (-T (s+h)) h := by
    have H := (hasDerivAt_const h (c s)).sub (HasDerivAt.comp_const_add s h (hc₁ (s+h)))
    rw [zero_sub] at H
    exact H
  have e₁ := (hasDerivAt_inv_norm d₁ hn).smul (HasDerivAt.comp_add_const s h (hc₂ (s+h)))
  have e₂ := (hasDerivAt_inv_norm d₂ hn).smul
    (show HasDerivAt (fun h ↦ T s - T (s+h)) (-deriv T (s+h)) h by
      have H := (hasDerivAt_const h (T s)).sub (HasDerivAt.comp_const_add s h (hc₂ (s+h)))
      rw [zero_sub] at H
      exact H)
  have he₂ := e₂.congr_of_eventuallyEq (mem_of_superset (Ioi_mem_nhds hh)
    (fun r hr ↦ offsetBoundary_of_pos hc s hr))
  rw [show deriv (fun s ↦ spaceBoundary c s h) s = _ from e₁.deriv,he₂.deriv]
  unfold rawCrossed
  rw [add_neg_cancel_right,show c (s+h)-c s = -X by simp [X,neg_sub],norm_neg,
    cross_cross,cross_cross]
  simp only [inner_sub_right,inner_neg_left,inner_neg_right,smul_neg,smul_sub,smul_smul]
  rw [real_inner_comm (deriv c s) (deriv c (s+h))]
  module

end GPFilament.Area

end
