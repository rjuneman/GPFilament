/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticAxialAnchor
public import GPFilament.Linear.LiftEnergyExteriorJets
public import GPFilament.Linear.LiftStaticMixedJets
import GPFilament.Linear.LiftEnergyRepresentations
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry

/-! # The pure and mixed derivatives of the exterior tube field -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The complex exponent multiplying the stationary vortex in the exterior chart. -/
def exteriorExponent (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ) (t : ℝ) (p : Q) : ℂ :=
  μ p.1 p.2 t + Complex.I * (B.Θ p.1 p.2 t : ℂ)

theorem exterior_field_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hr : B.r₁ / 2 < ‖p.2‖) (hR : ‖p.2‖ < 8 * B.d / B.ε) :
    B.V (B.point t p.1 p.2) t =
      GLSolvability.vortex w p.2 * Complex.exp (exteriorExponent B μ t p) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he := H.tubeField t ht p.1 p.2 (mem_ball_zero_iff.mpr hR)
  rw [he.1,he.2 hr,exteriorExponent,Complex.exp_add]
  ring

theorem exteriorExponent_smooth {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hr : B.r₁ / 2 < ‖p.2‖) (hR : ‖p.2‖ < 8 * B.d / B.ε) :
    ContDiffAt ℝ ∞ (exteriorExponent B μ t) p := by
  let D : Set Q := univ ×ˢ {y | B.r₁ / 2 < ‖y‖ ∧ ‖y‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := isOpen_univ.prod ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const))
  have hp : p ∈ D := ⟨mem_univ _,hr,hR⟩
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hμ : ContDiffOn ℝ ∞ (fun q : Q ↦ μ q.1 q.2 t) D :=
    H.tubeSmooth.2.2.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq ↦ ⟨hq,ht⟩)
  have hΘ : ContDiffOn ℝ ∞ (fun q : Q ↦ B.Θ q.1 q.2 t) D :=
    H.tubeSmooth.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq ↦ ⟨⟨mem_univ _,mem_ball_zero_iff.mpr hq.2.2⟩,ht⟩)
  have hΘc : ContDiffOn ℝ ∞ (fun q : Q ↦ (B.Θ q.1 q.2 t : ℂ)) D :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hΘ
  exact (hμ.add (contDiffOn_const.mul hΘc)).contDiffAt (hD.mem_nhds hp)

theorem exterior_axial_derivatives {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {s : ℝ} {y : ℝ²} (hr : B.r₁ / 2 < ‖y‖) (hR : ‖y‖ < 8 * B.d / B.ε) :
    let V (u : ℝ) := B.V (B.point t u y) t
    let F (u : ℝ) := exteriorExponent B μ t (u,y)
    deriv V s = V s * deriv F s ∧
      iteratedDeriv 2 V s = V s * (iteratedDeriv 2 F s + deriv F s ^ 2) := by
  intro V F
  have he : V = fun u ↦ GLSolvability.vortex w y * Complex.exp (F u) :=
    funext fun u ↦ exterior_field_eq (p := (u,y)) H hr hR
  have hF : ContDiffAt ℝ ∞ F s :=
    (exteriorExponent_smooth (p := (s,y)) H hr hR).comp s (contDiffAt_id.prodMk contDiffAt_const)
  have h₁ : ∀ᶠ u in 𝓝 s, HasDerivAt (fun v ↦ Complex.exp (F v))
      (Complex.exp (F u) * deriv F u) u := by
    filter_upwards [(hF.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by norm_num)] with u hu
    have hu' := (hu.differentiableAt (by norm_num)).hasDerivAt
    have hd := ((Complex.hasDerivAt_exp (F u)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt u hu'
    change HasDerivAt (fun v ↦ Complex.exp (F v)) (deriv F u * Complex.exp (F u)) u at hd
    simpa only [mul_comm] using hd
  refine ⟨?_,?_⟩
  · rw [he]
    rw [((h₁.self_of_nhds).const_mul _).deriv]
    ring
  · have h₂ : deriv V =ᶠ[𝓝 s] fun u ↦ GLSolvability.vortex w y *
        deriv (fun v ↦ Complex.exp (F v)) u := by
      filter_upwards [h₁] with u hu
      rw [he,(hu.const_mul _).deriv,hu.deriv]
    simp only [iteratedDeriv_succ,iteratedDeriv_zero]
    rw [h₂.deriv_eq]
    have hce : ContDiff ℝ ∞ (Complex.exp : ℂ → ℂ) :=
      (show ContDiff ℂ ∞ (Complex.exp : ℂ → ℂ) from Complex.contDiff_exp).restrict_scalars ℝ
    have hExp : ContDiffAt ℝ ∞ (fun v ↦ Complex.exp (F v)) s :=
      hce.contDiffAt.comp s hF
    have hD : DifferentiableAt ℝ (deriv fun v ↦ Complex.exp (F v)) s :=
      ((hExp.fderiv_right (m := 1) (by simp)).clm_apply (g := fun _ ↦ (1 : ℝ))
        contDiffAt_const).differentiableAt (by norm_num)
    rw [hD.hasDerivAt.const_mul _ |>.deriv]
    have h := exp_section_second hF
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at h
    rw [h,he]
    ring

theorem exterior_normal_factor {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) {s : ℝ} {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) (i : Fin 2) :
    fderiv ℝ (fun z ↦ B.V (B.point t s z) t) y (en i) =
      B.V (B.point t s y) t * liftExteriorFactor w B μ t i s y := by
  have hR : ‖y‖ < 8 * B.d / B.ε := by
    rw [LiftGeometry.radius_eq]
    linarith [mem_ball_zero_iff.mp hy, LiftGeometry.radius_pos H.toIsMovingTube]
  have hr₁ := H.scales.2.2.2.2.2.1
  have hr' : B.r₁ / 2 < ‖y‖ := by linarith
  have he : (fun z ↦ B.V (B.point t s z) t) =ᶠ[𝓝 y] fun z ↦
      GLSolvability.vortex w z * Complex.exp (exteriorExponent B μ t (s,z)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr',
      (isOpen_lt continuous_norm continuous_const).mem_nhds hR] with z hz hz'
    exact exterior_field_eq (p := (s,z)) H hz hz'
  have hF : ContDiffAt ℝ ∞ (fun z ↦ exteriorExponent B μ t (s,z)) y :=
    (exteriorExponent_smooth (p := (s,y)) H hr' hR).comp y (contDiff_prodMk_right _).contDiffAt
  have hΘ : DifferentiableAt ℝ (fun z ↦ B.Θ s z t) y := by
    have Hs := H.toIsRateBackground.toIsStaticBackground
    have h := Hs.smooth.1.comp (contDiff_prodMk_right s).contDiffOn
      (show MapsTo (Prod.mk s : ℝ² → Q) (ball 0 (Regional.radius B))
        (univ ×ˢ ball 0 (Regional.radius B)) from fun _ hz ↦ ⟨mem_univ _,hz⟩)
    exact (h.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hR))).differentiableAt (by simp)
  have hμ : DifferentiableAt ℝ (fun z ↦ μ s z t) y :=
    (tube_slice_contDiffAt H.scales.2.2.2.2.2.2.2.2
      s ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
      (show y ∈ {z : ℝ² | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε} from ⟨hr',hR⟩)
      H.tubeSmooth.2.2).differentiableAt (by simp)
  rw [he.fderiv_eq,he.eq_of_nhds]
  have hE := ((Complex.hasDerivAt_exp (exteriorExponent B μ t (s,y))).hasFDerivAt.restrictScalars ℝ)
    |>.comp y (hF.differentiableAt (by simp)).hasFDerivAt
  have hP := ((hw.toGL.contDiff_vortex.differentiable (by simp) y).hasFDerivAt.mul hE).fderiv
  change fderiv ℝ (fun z ↦ GLSolvability.vortex w z * Complex.exp (exteriorExponent B μ t (s,z))) y = _ at hP
  rw [hP]
  have hF' := (hμ.hasFDerivAt.add
    ((Complex.ofRealCLM.hasFDerivAt.comp y hΘ.hasFDerivAt).const_mul Complex.I)).fderiv
  change fderiv ℝ (fun z ↦ exteriorExponent B μ t (s,z)) y = _ at hF'
  unfold liftExteriorFactor liftVortexLog
  have hW : GLSolvability.vortex w y ≠ 0 :=
    norm_ne_zero_iff.mp ((hw.pos zero_lt_one).trans_le (lift_vortex_lower hw (hr₁.trans hr))).ne'
  have heP : fderiv ℝ (fun z ↦ GLSolvability.vortex w z * Complex.exp (exteriorExponent B μ t (s,z))) y (en i) =
      GLSolvability.vortex w y * (fderiv ℝ (fun z ↦ exteriorExponent B μ t (s,z)) y (en i) *
        Complex.exp (exteriorExponent B μ t (s,y))) +
          Complex.exp (exteriorExponent B μ t (s,y)) * fderiv ℝ (GLSolvability.vortex w) y (en i) := by
    rw [hP]
    rfl
  change _ = _
  rw [← congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (en i)) hP,heP,hF']
  simp only [ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,FunLike.coe_add,Pi.add_apply,
    FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  field_simp [hW]
  ring

end GPFilament.LiftStatic

end
