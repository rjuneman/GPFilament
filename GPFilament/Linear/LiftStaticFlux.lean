/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticPeriods
public import GPFilament.Linear.LiftStaticLongSource
public import GPFilament.Linear.LiftStaticLongDifference
public import GPFilament.Linear.LiftStaticReducedOperator
import GPFilament.Linear.MovingCalculus

/-! # Pointwise cancellation of the longitudinal flux -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem along_add {X : Q → Q} {f g : Q → ℝ} {p : Q}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    along X (fun p ↦ f p + g p) p = along X f p + along X g p :=
  congrArg (fun A : Q →L[ℝ] ℝ ↦ A (X p)) (fderiv_fun_add hf hg)

theorem along_real_mul {X : Q → Q} {f g : Q → ℝ} {p : Q}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    along X (fun p ↦ f p * g p) p = f p * along X g p + along X f p * g p :=
  congrArg (fun A : Q →L[ℝ] ℝ ↦ A (X p)) (hf.hasFDerivAt.mul' hg.hasFDerivAt).fderiv

theorem along_const {X : Q → Q} {p : Q} (v : ℝ) :
    along X (fun _ ↦ v) p = 0 := by unfold along; simp

theorem inner_mul_left_div_right {v f u : ℂ} (hv : v ≠ 0) :
    ⟪v * f,u⟫_ℝ = ‖v‖ ^ 2 * ⟪f,u / v⟫_ℝ := by
  have he : v * (u / v) = u := by field_simp
  calc
    _ = ⟪v * f,v * (u / v)⟫_ℝ := by rw [he]
    _ = _ := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im]
      ring

/-- The two longitudinal fluxes with the quotient extended smoothly through the core. -/
def longitudinalFlux (B : FilamentData) (t m : ℝ) (f u : Q → ℂ) (p : Q) : ℝ :=
  let T := smoothTangentDirection B t
  let V (p : Q) := B.V (B.point t p.1 p.2) t
  let q (p : Q) := f p * smoothReciprocal m (V p)
  let g (p : Q) := u p * smoothReciprocal m (V p)
  let r := ‖p.2‖
  (1 - B.cut r) * ⟪along T f p,u p⟫_ℝ +
    (B.cut r * ‖V p‖ ^ 2) * ⟪along T q p,g p⟫_ℝ

theorem longitudinalFlux_smooth {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) {f u : Q → ℂ} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (longitudinalFlux B t m f u) := by
  let V (p : Q) := B.V (B.point t p.1 p.2) t
  have hV : ContDiff ℝ ∞ V := (Regional.slice_smooth H).comp (Regional.point_smooth H)
  have hq := hf.mul ((smoothReciprocal_smooth hm).comp hV)
  have hg := hu.mul ((smoothReciprocal_smooth hm).comp hV)
  have hT := smoothTangentDirection_smooth H
  have hc : ContDiff ℝ ∞ (fun p : Q ↦ B.cut ‖p.2‖) := (cut_radial_smooth B).comp contDiff_snd
  have hA {f : Q → ℂ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (along (smoothTangentDirection B t) f) :=
    contDiff_iff_contDiffAt.mpr fun p ↦ along_smooth (x := p) hT.contDiffAt hf.contDiffAt
  exact ((contDiff_const.sub hc).mul ((hA hf).inner ℝ hu)).add
    ((hc.mul ((contDiff_norm_sq ℝ).comp hV)).mul ((hA hq).inner ℝ hg))

theorem longitudinalFlux_identity {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) {f u : Q → ℂ} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    {p : Q} (hp : ‖p.2‖ < Regional.radius B)
    (hV₀ : B.cut ‖p.2‖ ≠ 0 → m < ‖B.V (B.point t p.1 p.2) t‖) :
    let T := tangentDirection B t
    let V (p : Q) := B.V (B.point t p.1 p.2) t
    let q (p : Q) := f p / V p
    let g (p : Q) := u p / V p
    let j := Regional.lam B t * tubeMetric B t p
    j * ((1 - B.cut ‖p.2‖) * ⟪along T f p,along T u p⟫_ℝ +
      B.cut ‖p.2‖ * (‖V p‖ ^ 2 * ⟪along T q p,along T g p⟫_ℝ)) =
      j * ⟪-along T (along T f) p - (B.cut ‖p.2‖ : ℂ) * longitudinalCorrection T V f p,u p⟫_ℝ +
      along (horizontal (B.e₁ · t) (B.e₂ · t)) (longitudinalFlux B t m f u) p := by
  intro T V q g j
  let b (p : Q) := B.cut ‖p.2‖
  let h (p : Q) := 1 - b p
  let W (p : Q) := ‖V p‖ ^ 2
  let q₀ (p : Q) := f p * smoothReciprocal m (V p)
  let g₀ (p : Q) := u p * smoothReciprocal m (V p)
  have hVs : ContDiff ℝ ∞ V := (Regional.slice_smooth H).comp (Regional.point_smooth H)
  have hW : ContDiff ℝ ∞ W := (contDiff_norm_sq ℝ).comp hVs
  have hbs : ContDiff ℝ ∞ b := (cut_radial_smooth B).comp contDiff_snd
  have hhs : ContDiff ℝ ∞ h := contDiff_const.sub hbs
  have hq₀ : ContDiff ℝ ∞ q₀ := hf.mul ((smoothReciprocal_smooth hm).comp hVs)
  have hg₀ : ContDiff ℝ ∞ g₀ := hu.mul ((smoothReciprocal_smooth hm).comp hVs)
  have hT : ContDiffAt ℝ ∞ T p :=
    ((smoothTangentDirection_smooth H).contDiffAt).congr_of_eventuallyEq (tangentDirection_eq_nhds H hp).symm
  have hfT := along_smooth hT hf.contDiffAt
  have hq₀T := along_smooth hT hq₀.contDiffAt
  have huT := along_smooth hT hu.contDiffAt
  have hb : along T b p = 0 := along_tangentDirection_cut
  have hh : along T h p = 0 := by
    exact (along_sub (differentiableAt_const (1 : ℝ)) (hbs.differentiable (by simp) p)).trans
      (by rw [along_const,hb,sub_self])
  let F₀ (p : Q) := ⟪h p • along T f p,u p⟫_ℝ
  let F₁ (p : Q) := ⟪(b p * W p) • along T q₀ p,g₀ p⟫_ℝ
  have he : longitudinalFlux B t m f u =ᶠ[𝓝 p] fun x ↦ F₀ x + F₁ x := by
    filter_upwards [tangentDirection_eq_nhds H hp] with x hx
    unfold longitudinalFlux F₀ F₁ h b W q₀ g₀
    rw [real_inner_smul_left,real_inner_smul_left]
    have he (v : Q → ℂ) : along (smoothTangentDirection B t) v x = along T v x :=
      congrArg (fderiv ℝ v x) hx
    dsimp only
    rw [he,he]
  have hF₀ : DifferentiableAt ℝ F₀ p :=
    ((hhs.contDiffAt.smul hfT).inner ℝ hu.contDiffAt).differentiableAt (by simp)
  have hF₁ : DifferentiableAt ℝ F₁ p :=
    (((hbs.mul hW).contDiffAt.smul hq₀T).inner ℝ hg₀.contDiffAt).differentiableAt (by simp)
  have heF : along (horizontal (B.e₁ · t) (B.e₂ · t)) (longitudinalFlux B t m f u) p =
      along (horizontal (B.e₁ · t) (B.e₂ · t)) F₀ p +
        along (horizontal (B.e₁ · t) (B.e₂ · t)) F₁ p := by
    exact (congrArg (fun D : Q →L[ℝ] ℝ ↦ D (horizontal (B.e₁ · t) (B.e₂ · t) p)) he.fderiv_eq).trans
      (along_add hF₀ hF₁)
  have he₀ := long_flux_identity H hp.le (f := f) (g := u) (m := h)
    (hfT.differentiableAt (by simp)) (hu.differentiable (by simp) p) (hhs.differentiable (by simp) p)
  have he₁ := long_flux_identity H hp.le (f := q₀) (g := g₀) (m := fun p ↦ b p * W p)
    (hq₀T.differentiableAt (by simp)) (hg₀.differentiable (by simp) p)
    ((hbs.mul hW).differentiable (by simp) p)
  have hconst₀ : along T (fun x ↦ h x • along T f x) p = h p • along T (along T f) p := by
    rw [along_smul (hhs.differentiable (by simp) p) (hfT.differentiableAt (by simp)),hh,zero_smul,add_zero]
  change j * (h p * ⟪along T f p,along T u p⟫_ℝ) =
    -(j * ⟪along T (fun q ↦ h q • along T f q) p,u p⟫_ℝ) + _ at he₀
  change j * (b p * W p * ⟪along T q₀ p,along T g₀ p⟫_ℝ) =
    -(j * ⟪along T (fun q ↦ (b q * W q) • along T q₀ q) p,g₀ p⟫_ℝ) + _ at he₁
  rw [hconst₀,real_inner_smul_left] at he₀
  rw [heF,← sub_eq_iff_eq_add'.2 he₀,← sub_eq_iff_eq_add'.2 he₁]
  by_cases hb₀ : b p = 0
  · have hh' : h p = 1 := by unfold h; rw [hb₀,sub_zero]
    have hmul : along T (fun p ↦ b p * W p) p = 0 := by
      rw [along_real_mul (hbs.differentiable (by simp) p) (hW.differentiable (by simp) p),
        hb,hb₀,zero_mul,zero_mul,add_zero]
    have htq : along T (fun p ↦ (b p * W p) • along T q₀ p) p = 0 := by
      rw [along_smul ((hbs.mul hW).differentiable (by simp) p) (hq₀T.differentiableAt (by simp)),
        hmul,hb₀,zero_mul]
      simp only [zero_smul,add_zero]
    change j * (h p * ⟪along T f p,along T u p⟫_ℝ + b p * _) =
      j * ⟪-along T (along T f) p - (b p : ℂ) * longitudinalCorrection T V f p,u p⟫_ℝ + _
    rw [htq,hb₀,hh']
    simp only [one_mul,zero_mul,add_zero,Complex.ofReal_zero,sub_zero,inner_zero_left,inner_neg_left]
    ring
  · have hVp : m < ‖V p‖ := hV₀ hb₀
    have hn : V p ≠ 0 := norm_ne_zero_iff.mp (hm.trans hVp).ne'
    have hEqv : ∀ᶠ x in 𝓝 p, smoothReciprocal m (V x) = (V x)⁻¹ := by
      filter_upwards [hVs.continuous.norm.continuousAt.eventually (lt_mem_nhds hVp)] with x hx
      exact smoothReciprocal_eq hm hx.le
    have hEqf : q₀ =ᶠ[𝓝 p] q := by
      filter_upwards [hEqv] with x hx
      unfold q₀ q
      rw [hx,div_eq_mul_inv]
    have hEqu : g₀ =ᶠ[𝓝 p] g := by
      filter_upwards [hEqv] with x hx
      unfold g₀ g
      rw [hx,div_eq_mul_inv]
    have hq' := hq₀.contDiffAt.congr_of_eventuallyEq hEqf.symm
    have hqT := along_smooth hT hq'
    have heqf : along T q₀ =ᶠ[𝓝 p] along T q :=
      (eventually_eventually_nhds.mpr hEqf).mono fun x hx ↦
        congrArg (fun D : Q →L[ℝ] ℂ ↦ D (T x)) (EventuallyEq.fderiv_eq (𝕜 := ℝ) hx)
    have hequ : along T g₀ p = along T g p :=
      congrArg (fun D : Q →L[ℝ] ℂ ↦ D (T p)) hEqu.fderiv_eq
    have heqf' : along T q₀ p = along T q p := heqf.eq_of_nhds
    have hder : along T (fun p ↦ (b p * W p) • along T q₀ p) p =
        b p • (W p • along T (along T q) p + (along T W p) • along T q p) := by
      rw [along_smul ((hbs.mul hW).differentiable (by simp) p) (hq₀T.differentiableAt (by simp)),
        along_real_mul (hbs.differentiable (by simp) p) (hW.differentiable (by simp) p),hb,zero_mul,add_zero,
        heqf',show along T (along T q₀) p = along T (along T q) p from
          congrArg (fun D : Q →L[ℝ] ℂ ↦ D (T p)) heqf.fderiv_eq]
      module
    rw [hder,heqf',hequ,hEqu.eq_of_nhds]
    have hD₁ : ⟪W p • along T (along T q) p + (along T W p) • along T q p,g p⟫_ℝ =
        ⟪V p * (along T (along T q) p + 2 * ((along T V p / V p).re : ℂ) * along T q p),u p⟫_ℝ := by
      rw [inner_mul_left_div_right hn,inner_add_left,real_inner_smul_left,real_inner_smul_left]
      have hW' : along T W p = 2 * W p * (along T V p / V p).re :=
        along_norm_sq_of_ne (hVs.differentiable (by simp) p) hn
      rw [hW',inner_add_left]
      have hp₁ : ⟪2 * ((along T V p / V p).re : ℂ) * along T q p,g p⟫_ℝ =
          (2 * (along T V p / V p).re) * ⟪along T q p,g p⟫_ℝ := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,← Complex.ofReal_mul,
          ← Complex.real_smul,real_inner_smul_left]
      rw [hp₁]
      change _ = _ 
      dsimp only [W]
      ring
    rw [real_inner_smul_left,hD₁]
    have hc := longitudinalCorrection_eq hT hVs.contDiffAt hf.contDiffAt hn
    dsimp only at hc
    have hc' : V p * (along T (along T q) p + 2 * ((along T V p / V p).re : ℂ) * along T q p) =
        longitudinalCorrection T V f p + along T (along T f) p :=
      (eq_add_of_sub_eq (show V p * _ - along T (along T f) p = longitudinalCorrection T V f p
        from (by linear_combination -hc)))
    rw [hc',inner_add_left,inner_sub_left,inner_neg_left]
    have hh' : h p = 1 - b p := rfl
    change j * (h p * _ + b p * _) =
      j * (-⟪along T (along T f) p,u p⟫_ℝ - ⟪(b p : ℂ) * longitudinalCorrection T V f p,u p⟫_ℝ) + _
    rw [← Complex.real_smul,real_inner_smul_left,hh']
    ring

end GPFilament.LiftStatic

end
