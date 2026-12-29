/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfilePolar
public import GPFilament.Inner.LeadingProfileCorrection
import GLSolvability.Proof.Setup.Pairing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

def curvRadial (r : ℝ) : ℝ := -(1/2:ℝ) * radialCutoff r * r * Real.log r

def curvPrimitive (w : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(w r)^2 * (deriv curvRadial r + curvRadial r / r + Real.log r)

theorem radialCutoff_smooth : ContDiff ℝ ∞ radialCutoff :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)

theorem curvRadial_smooth : ContDiffOn ℝ ∞ curvRadial (Ioi 0) :=
  (((contDiffOn_const.mul radialCutoff_smooth.contDiffOn).mul contDiffOn_id).mul
    (Real.contDiffOn_log.mono (fun _ h ↦ ne_of_gt h)))

theorem curvRadial_outer {r : ℝ} (hr : 2 ≤ r) :
    curvRadial r = -(1/2:ℝ) * r * Real.log r := by
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hr 2
  have h : radialCutoff r = 1 := Real.smoothTransition.one_of_one_le (by change 1 ≤ (r^2 - 1)/3; linarith)
  simp [curvRadial,h]

theorem curvRadial_deriv_outer {r : ℝ} (hr : 2 ≤ r) :
    deriv curvRadial r = -(1/2:ℝ) * (Real.log r + 1) := by
  have hpos : 0 < r := by linarith
  have h : HasDerivAt (fun x : ℝ ↦ -(1/2:ℝ) * x * Real.log x)
      (-(1/2:ℝ) * (1 * Real.log r + r * r⁻¹)) r := by
    convert (((hasDerivAt_id r).mul (Real.hasDerivAt_log hpos.ne')).const_mul (-(1/2):ℝ)) using 1 <;> try rfl
    funext x
    simp only [Pi.mul_apply, id_eq]
    ring
  have he : curvRadial =ᶠ[𝓝[Ici (2:ℝ)] r] fun r ↦ -(1/2:ℝ) * r * Real.log r :=
    Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[Ici (2:ℝ)] r, s ∈ Ici (2:ℝ))
      (fun s hs ↦ curvRadial_outer hs)
  have hu := uniqueDiffOn_Ici (2:ℝ) r hr
  have hd := ((curvRadial_smooth.contDiffAt (Ioi_mem_nhds hpos)).differentiableAt (by simp)).hasDerivAt
  have H := hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem he.symm hr
  have h' := (H.derivWithin hu).symm.trans ((h.hasDerivWithinAt.derivWithin hu))
  convert h' using 1
  field_simp

theorem primitive_outer (w : ℝ → ℝ) {r : ℝ} (hr : 2 ≤ r) :
    curvPrimitive w r = w r ^ 2 / 2 := by
  rw [curvPrimitive,curvRadial_deriv_outer hr,curvRadial_outer hr]
  field_simp [show r ≠ 0 by linarith]
  ring

private theorem angular_er (a : ℝ²) (j : Fin 2) :
    (∫ θ in -π..π, angularMode a θ * er θ j) = π * a j := by
  fin_cases j
  · exact projection_cos_average _ _
  · exact projection_sin_average _ _

private theorem angular_et (a : ℝ²) (j : Fin 2) :
    (∫ θ in -π..π, angularMode a θ * rotPlane (er θ) j) = π * rotPlane a j := by
  fin_cases j
  · change (∫ θ in -π..π, angularMode a θ * (-Real.sin θ)) = π * (-a 1)
    simp_rw [mul_neg]
    rw [intervalIntegral.integral_neg, show (∫ θ in -π..π, angularMode a θ * Real.sin θ) =
      π * a 1 from projection_sin_average _ _]
  · exact projection_cos_average _ _

private theorem angular'_er (a : ℝ²) (j : Fin 2) :
    (∫ θ in -π..π, angularMode' a θ * er θ j) = -π * rotPlane a j := by
  rw [show angularMode' a = angularMode (-rotPlane a) by
    funext θ; simp [angularMode', angularMode, rotPlane]; ring, angular_er]
  simp

private theorem angle_pair {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    {r : ℝ} (hr : 0 < r) (θ : ℝ) (j : Fin 2) :
    let y := EuclideanSpace.polar r θ
    r * ⟪h y, translation w j y⟫_ℝ =
      w r^2 * ((GLSolvability.psi w h y).re * rotPlane (er θ) j) -
        (r * w r * deriv w r) * ((GLSolvability.psi w h y).im * er θ j) := by
  dsimp only
  fin_cases j
  · change r * ⟪h _, translation w 0 _⟫_ℝ = _
    rw [show ⟪h (EuclideanSpace.polar r θ),translation w 0 (EuclideanSpace.polar r θ)⟫_ℝ = _
        from hw.toGL.inner_fderiv_vortex_single_zero_polar h hr θ]
    change _ = w r ^ 2 * (_ * (-Real.sin θ)) - (r * w r * deriv w r) * (_ * Real.cos θ)
    field_simp [hr.ne',(hw.pos hr).ne']
  · change r * ⟪h _, translation w 1 _⟫_ℝ = _
    rw [show ⟪h (EuclideanSpace.polar r θ),translation w 1 (EuclideanSpace.polar r θ)⟫_ℝ = _
        from hw.toGL.inner_fderiv_vortex_single_one_polar h hr θ]
    change _ = w r ^ 2 * (_ * Real.cos θ) - (r * w r * deriv w r) * (_ * Real.sin θ)
    field_simp [hr.ne',(hw.pos hr).ne']

private theorem angle_mode_operator {w F : ℝ → ℝ} (hw : IsVortexProfile w)
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (a : ℝ²) (j : Fin 2) {r : ℝ} (hr : 0 < r) :
    (∫ θ in -π..π, r * ⟪GLSolvability.linearizedOp w (phaseMode w F a) (EuclideanSpace.polar r θ),
        translation w j (EuclideanSpace.polar r θ)⟫_ℝ) =
      π * rotPlane a j *
        (w r^2 * (deriv (deriv F) r + (r⁻¹ + 2 * deriv w r / w r) * deriv F r - (r^2)⁻¹ * F r) +
          2 * w r * deriv w r * F r / r) := by
  let A := deriv (deriv F) r + (r⁻¹ + 2 * deriv w r / w r) * deriv F r - (r^2)⁻¹ * F r
  let B := 2 * (r^2)⁻¹ * F r
  have he (θ : ℝ) :
      GLSolvability.psi w (GLSolvability.linearizedOp w (phaseMode w F a)) (EuclideanSpace.polar r θ) =
        (A * angularMode a θ : ℝ) + Complex.I * ((B * angularMode' a θ : ℝ) : ℂ) := by
    rw [GLSolvability.psi, phaseMode_operator hw hF a hr θ]
    have hn : EuclideanSpace.polar r θ ≠ 0 := norm_ne_zero_iff.mp
      ((EuclideanSpace.norm_polar_of_pos hr θ).trans_ne hr.ne')
    have Hv : (Complex.I * vortex w (EuclideanSpace.polar r θ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hn)
    change (Complex.I * vortex w _) * ((A * angularMode a θ : ℝ) +
      Complex.I * ((B * angularMode' a θ : ℝ) : ℂ)) /
      (Complex.I * vortex w _) = _
    rw [mul_comm (Complex.I * vortex w _),mul_div_cancel_right₀ _ Hv]
  have hrew (θ : ℝ) : r * ⟪GLSolvability.linearizedOp w (phaseMode w F a) (EuclideanSpace.polar r θ),
        translation w j (EuclideanSpace.polar r θ)⟫_ℝ =
      (w r^2*A) * (angularMode a θ * rotPlane (er θ) j) -
        (r*w r*deriv w r*B) * (angularMode' a θ * er θ j) := by
    rw [angle_pair hw hr θ j, he]
    simp [Complex.mul_re,Complex.mul_im]
    ring
  have hE : Continuous (er : ℝ → ℝ²) := by unfold er; fun_prop
  have hJ := rot_smooth.continuous.comp hE
  have hA : Continuous (angularMode a) := by unfold angularMode; fun_prop
  have hB : Continuous (angularMode' a) := by unfold angularMode'; fun_prop
  have h₁ : IntervalIntegrable (fun θ ↦ w r ^ 2 * A * (angularMode a θ * rotPlane (er θ) j)) volume (-π) π :=
    (continuous_const.mul (hA.mul ((EuclideanSpace.proj j).continuous.comp hJ))).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun θ ↦ r * w r * deriv w r * B * (angularMode' a θ * er θ j)) volume (-π) π :=
    (continuous_const.mul (hB.mul ((EuclideanSpace.proj j).continuous.comp hE))).intervalIntegrable _ _
  simp_rw [hrew]
  rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    angular_et, angular'_er]
  dsimp only [A,B]
  field_simp [hr.ne']
  ring

theorem curv_mode_eq (w : ℝ → ℝ) (k : ℝ²) :
    (fun y ↦ Complex.I * (leadingPhase k 0 y : ℂ) * vortex w y) =
      phaseMode w curvRadial (rotPlane k) := by
  funext y
  by_cases hy : y = 0
  · simp [hy,phaseMode,radialPhase,vortex]
  · have hn := norm_ne_zero_iff.mpr hy
    simp [phaseMode,radialPhase,curvRadial,radialCutoff,leadingPhase,phaseCutoff]
    field_simp [show (‖y‖ : ℂ) ≠ 0 by exact_mod_cast hn]

private theorem angular_translation {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (k : ℝ²) (j : Fin 2) :
    (∫ θ in -π..π, r * ⟪fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) k,
      translation w j (EuclideanSpace.polar r θ)⟫_ℝ) =
    π * k j * (r * deriv w r^2 + w r^2/r) := by
  have he (θ : ℝ) : r * ⟪fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) k,
      translation w j (EuclideanSpace.polar r θ)⟫_ℝ =
      (w r^2/r) * (angularMode k θ * 0 + angularMode (rotPlane k) θ * rotPlane (er θ) j) * (-1) +
        (r*deriv w r^2) * (angularMode k θ * er θ j) := by
    let y := EuclideanSpace.polar r θ
    have hk : k = k 0 • EuclideanSpace.single 0 1 + k 1 • EuclideanSpace.single 1 1 := by
      ext l
      fin_cases l <;> simp
    have hd : fderiv ℝ (vortex w) y k =
        k 0 • translation w 0 y + k 1 • translation w 1 y := by
      calc
        _ = fderiv ℝ (vortex w) y (k 0 • EuclideanSpace.single 0 1 + k 1 • EuclideanSpace.single 1 1) := congrArg _ hk
        _ = _ := by simp only [map_add, map_smul, translation]
    change r * ⟪fderiv ℝ (vortex w) y k,translation w j y⟫_ℝ = _
    rw [hd, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    change r * (k 0 * ⟪translation w 0 y,translation w j y⟫_ℝ +
      k 1 * ⟪translation w 1 y,translation w j y⟫_ℝ) = _
    rw [translations_polar hw hr, translations_polar hw hr]
    fin_cases j <;> simp [rotPlane,er,angularMode] <;> field_simp [hr.ne'] <;> ring
  have hE : Continuous (er : ℝ → ℝ²) := by unfold er; fun_prop
  have hJ := rot_smooth.continuous.comp hE
  have hA (a : ℝ²) : Continuous (angularMode a) := by unfold angularMode; fun_prop
  have h₁ : IntervalIntegrable (fun θ ↦ -(w r^2/r) *
      (angularMode (rotPlane k) θ * rotPlane (er θ) j)) volume (-π) π :=
    (continuous_const.mul ((hA _).mul ((EuclideanSpace.proj j).continuous.comp hJ))).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun θ ↦ (r*deriv w r^2) *
      (angularMode k θ * er θ j)) volume (-π) π :=
    (continuous_const.mul ((hA _).mul ((EuclideanSpace.proj j).continuous.comp hE))).intervalIntegrable _ _
  simp_rw [he, mul_zero, zero_add, show ∀ a b : ℝ, a * b * (-1) = -a * b from fun a b ↦ by ring]
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, angular_et, angular_er, projection_rot_rot]
  simp
  ring

private theorem radial_primitive_deriv {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (curvPrimitive w)
      (-(w r)^2 * (deriv (deriv curvRadial) r + (r⁻¹ + 2 * deriv w r / w r) * deriv curvRadial r -
          (r^2)⁻¹ * curvRadial r) -
        2*w r*deriv w r*curvRadial r/r - 2*w r*deriv w r*Real.log r - w r^2/r) r := by
  have hw' := ((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hf := ((curvRadial_smooth.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hff := (((curvRadial_smooth.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt
    (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have H := ((hw'.pow 2).neg.mul ((hff.add (hf.div (hasDerivAt_id r) hr.ne')).add (Real.hasDerivAt_log hr.ne')))
  convert H using 1
  all_goals first | rfl | (dsimp [curvPrimitive]; field_simp [hr.ne',(hw.pos hr).ne']; ring)

set_option maxHeartbeats 600000 in
theorem angle_curvature_source {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k : ℝ²) (j : Fin 2)
    {r : ℝ} (hr : 0 < r) :
    (∫ θ in -π..π, r * ⟪leadingSource w R k 0 (EuclideanSpace.polar r θ),
      translation w j (EuclideanSpace.polar r θ)⟫_ℝ) =
      π * k j * (deriv (curvPrimitive w) r + 2 * coreConstant w R * (w r * deriv w r) -
        coreIntegrand w r) := by
  let c := coreConstant w R
  let y (θ : ℝ) := EuclideanSpace.polar r θ
  have hc : Continuous y := EuclideanSpace.continuous_polar_angle r
  let A (θ : ℝ) := r * ⟪GLSolvability.linearizedOp w (phaseMode w curvRadial (rotPlane k)) (y θ),
    translation w j (y θ)⟫_ℝ
  let B (θ : ℝ) := r * ⟪Complex.I * fderiv ℝ (vortex w) (y θ) (c • rotPlane k),translation w j (y θ)⟫_ℝ
  let D (θ : ℝ) := r * ⟪fderiv ℝ (vortex w) (y θ) k,translation w j (y θ)⟫_ℝ
  have hop : ContDiff ℝ ∞ (phaseMode w curvRadial (rotPlane k)) := by
    rw [← curv_mode_eq]
    exact field_smooth hw k 0
  have hA : IntervalIntegrable A volume (-π) π :=
    (continuous_const.mul (((op_smooth hw hop).continuous.comp hc).inner
      ((translation_smooth hw j).continuous.comp hc))).intervalIntegrable _ _
  have hB : IntervalIntegrable B volume (-π) π := by
    apply Continuous.intervalIntegrable
    unfold B
    have hder := (hw.contDiff_vortex.continuous_fderiv (by simp)).comp hc
    exact continuous_const.mul ((continuous_const.mul (hder.clm_apply continuous_const)).inner
      ((translation_smooth hw j).continuous.comp hc))
  have hD : IntervalIntegrable D volume (-π) π := by
    apply Continuous.intervalIntegrable
    unfold D
    have hder := (hw.contDiff_vortex.continuous_fderiv (by simp)).comp hc
    exact continuous_const.mul ((hder.clm_apply continuous_const).inner
      ((translation_smooth hw j).continuous.comp hc))
  have he (θ : ℝ) : r * ⟪leadingSource w R k 0 (y θ),translation w j (y θ)⟫_ℝ =
      A θ - B θ - D θ := by
    simp [A,B,D,c,leadingSource,curv_mode_eq,inner_sub_left,mul_sub]
  have hBe (θ : ℝ) : B θ = -(w r * deriv w r * c * k j) := by
    change r * ⟪Complex.I * fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (c • rotPlane k),
      fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single j 1)⟫_ℝ = _
    rw [drift_translation_pairing_polar hw hr θ, show (!₂[-(c • rotPlane k) 1,(c • rotPlane k) 0] : ℝ²) =
      rotPlane (c • rotPlane k) from rfl, projection_rot_smul, projection_rot_rot]
    simp only [PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul]
    field_simp [hr.ne']
  change (∫ θ in -π..π, r * ⟪leadingSource w R k 0 (y θ),translation w j (y θ)⟫_ℝ) = _
  simp_rw [he]
  rw [intervalIntegral.integral_sub (hA.sub hB) hD,intervalIntegral.integral_sub hA hB,
    show (∫ θ in -π..π, A θ) = _ from angle_mode_operator hw curvRadial_smooth (rotPlane k) j hr,
    show (∫ θ in -π..π, D θ) = _ from angular_translation hw hr k j]
  simp_rw [hBe]
  rw [intervalIntegral.integral_const, (radial_primitive_deriv hw hr).deriv, projection_rot_rot]
  simp only [PiLp.neg_apply,smul_eq_mul,coreIntegrand]
  dsimp [c]
  ring

private theorem primitive_zero_limit {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    Tendsto (curvPrimitive w) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let e : ℝ² := EuclideanSpace.single 0 1
  let g (r : ℝ) := (vortex w (r • e)).re
  have hg : ContDiff ℝ ∞ g :=
    Complex.reCLM.contDiff.comp (hw.contDiff_vortex.comp (contDiff_id.smul contDiff_const))
  have hg0 : g 0 = 0 := by simp [g,vortex]
  have hgr (r : ℝ) (hr : 0 < r) : g r = w r := by
    have H : r • e = EuclideanSpace.polar r 0 := by
      ext i
      fin_cases i <;> simp [e,EuclideanSpace.polar]
    simp [g,H,GLSolvability.vortex_polar w hr,vortex_eq]
  have hlow : Tendsto (fun r ↦ w r / r) (𝓝[>] (0:ℝ)) (𝓝 (deriv g 0)) := by
    refine ((hg.differentiable (by simp) 0).hasDerivAt.tendsto_slope_zero_right).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [zero_add, hg0, sub_zero, smul_eq_mul, hgr x hx]
    ring
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ) < 2)
  have hc : ∀ᶠ r in 𝓝[>] (0:ℝ), curvRadial r = 0 ∧ deriv curvRadial r = 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with r hr
    have hZ : curvRadial =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      have hcut : radialCutoff s = 0 := by
        apply Real.smoothTransition.zero_of_nonpos
        change (s^2-1)/3 ≤ 0
        nlinarith [mul_nonneg hs.1.le (sub_nonneg.mpr hs.2.le)]
      simp [curvRadial,hcut]
    exact ⟨hZ.self_of_nhds, by rw [hZ.deriv_eq,deriv_const]⟩
  have H := (hlow.pow 2).mul hlog
  rw [mul_zero] at H
  have H' := H.neg
  rw [neg_zero] at H'
  refine H'.congr' ?_
  filter_upwards [hc,self_mem_nhdsWithin] with r hr hpos
  rw [curvPrimitive,hr.1,hr.2,zero_div,zero_add,zero_add,Real.rpow_two]
  field_simp [show r ≠ 0 from (show 0 < r from hpos).ne']

private theorem ball_polar_integrable {R : ℝ} {f : ℝ² → ℝ} (hf : IntegrableOn f (Metric.ball 0 R))
    (hR : 0 ≤ R) :
    IntervalIntegrable (fun r ↦ ∫ θ in -π..π, r * f (EuclideanSpace.polar r θ)) volume 0 R := by
  let A := Ioo (0:ℝ) R
  let B := Ioo (-π) π
  let F (p : ℝ × ℝ) := p.1 * f (EuclideanSpace.polar p.1 p.2)
  have hi := (EuclideanSpace.integrableOn_comp_polar_iff ((Metric.ball 0 R).indicator f)).mpr
    (hf.integrable_indicator Metric.isOpen_ball.measurableSet)
  have hsub : A ×ˢ B ⊆ Ioi 0 ×ˢ B := prod_mono_left Ioo_subset_Ioi_self
  have hF : IntegrableOn F (A ×ˢ B) := by
    refine (hi.mono_set hsub).congr_fun (fun p hp ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
    have H : EuclideanSpace.polar p.1 p.2 ∈ Metric.ball 0 R := by
      rw [Metric.mem_ball,dist_zero_right,EuclideanSpace.norm_polar,abs_of_pos hp.1.1]
      exact hp.1.2
    change p.1 * (Metric.ball (0:ℝ²) R).indicator f (EuclideanSpace.polar p.1 p.2) = _
    rw [indicator_of_mem H]
  rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict] at hF
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR,integrableOn_congr_set_ae Ioo_ae_eq_Ioc.symm]
  have hI : IntegrableOn (fun r ↦ ∫ θ in B, F (r,θ)) A := hF.integral_prod_left
  apply hI.congr_fun _ measurableSet_Ioo
  intro r _
  change (∫ θ in B, F (r,θ)) = ∫ θ in -π..π, F (r,θ)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo]

theorem curvature_moment_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ}
    (hR : 2 ≤ R) (k : ℝ²) (j : Fin 2) :
    ∫ y in Metric.ball 0 R, ⟪leadingSource w R k 0 y,translation w j y⟫_ℝ = 0 := by
  have hR' : 0 < R := by linarith
  let f (y : ℝ²) := ⟪leadingSource w R k 0 y,translation w j y⟫_ℝ
  have hS : ContDiff ℝ ∞ (leadingSource w R k 0) :=
    source_slice_smooth hw R _ _
  have hf : IntegrableOn f (Metric.ball 0 R) :=
    ((hS.continuous.inner (translation_smooth hw j).continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:ℝ²) R)).mono_set Metric.ball_subset_closedBall
  rw [projection_integral_ball_polar hR'.le hf]
  have he (r : ℝ) (hr : r ∈ Ioc (0:ℝ) R) :
     (∫ θ in -π..π, r * f (EuclideanSpace.polar r θ)) =
       π * k j * (deriv (curvPrimitive w) r + 2 * coreConstant w R * (w r * deriv w r) -
        coreIntegrand w r) := angle_curvature_source hw R k j hr.1
  have hI := ball_polar_integrable hf hR'.le
  have hterm : IntervalIntegrable (fun r ↦ π * k j *
      (deriv (curvPrimitive w) r + 2 * coreConstant w R * (w r * deriv w r) -
        coreIntegrand w r)) volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR'.le] at hI ⊢
    exact hI.congr_fun he measurableSet_Ioc
  conv_lhs =>
    rw [intervalIntegral.integral_of_le hR'.le, setIntegral_congr_fun measurableSet_Ioc he,
      ← intervalIntegral.integral_of_le hR'.le]
  by_cases hk : k j = 0
  · simp [hk]
  have hk' : π * k j ≠ 0 := mul_ne_zero Real.pi_ne_zero hk
  have hUn : IntervalIntegrable (fun r ↦ deriv (curvPrimitive w) r +
      2 * coreConstant w R * (w r * deriv w r) - coreIntegrand w r) volume 0 R := by
    have H := hterm.const_mul (π * k j)⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hk', one_mul] at H
    convert H using 1
    funext r
    ring
  obtain ⟨hq,hl⟩ := projection_core_integrable hw hR'
  have hcore : IntervalIntegrable (coreIntegrand w) volume 0 R := by
    have H := hq.sub (hl.const_mul 2)
    convert H using 1
    funext r
    unfold coreIntegrand
    ring
  have hmass := (projection_radial_mass_integrable hw hR'.le).const_mul (2 * coreConstant w R)
  have hp : IntervalIntegrable (deriv (curvPrimitive w)) volume 0 R := by
    convert (hUn.add hcore).sub hmass using 1
    funext r
    ring
  have hc : ContinuousAt (curvPrimitive w) R := by
    have hF := curvRadial_smooth.contDiffAt (Ioi_mem_nhds hR')
    have hd := (curvRadial_smooth.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt (Ioi_mem_nhds hR')
    exact ((((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hR')).continuousAt.pow 2).neg).mul
      ((hd.continuousAt.add (hF.continuousAt.div continuousAt_id hR'.ne')).add (Real.continuousAt_log hR'.ne')))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR'
    (fun r hr ↦ (radial_primitive_deriv hw hr.1).congr_deriv ((radial_primitive_deriv hw hr.1).deriv.symm))
    hp (primitive_zero_limit hw) hc.continuousWithinAt
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (hp.add hmass) hcore,
    intervalIntegral.integral_add hp hmass,intervalIntegral.integral_const_mul,hFTC,
    primitive_outer w hR,projection_radial_mass hw hR'.le,coreConstant]
  field_simp [(hw.pos hR').ne']
  ring

theorem leading_disc_moment_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ}
    (hR : 2 ≤ R) (k b : ℝ²) : translationMoment w R (leadingSource w R k b) = 0 := by
  have H (j : Fin 2) : ∫ y in Metric.ball 0 R, ⟪leadingSource w R k b y,translation w j y⟫_ℝ = 0 := by
    simp_rw [fun y : ℝ² ↦ source_split hw R k b y, inner_add_left]
    have hi₀ := (op_compact_orthogonal hw (core_slice_smooth hw b) (core_compact w b) j)
    have hi₁ : IntegrableOn (fun y ↦ ⟪leadingSource w R k 0 y,translation w j y⟫_ℝ) (Metric.ball 0 R) := by
      have HS : ContDiff ℝ ∞ (leadingSource w R k 0) :=
        source_slice_smooth hw R _ _
      exact ((HS.continuous.inner (translation_smooth hw j).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall (0:ℝ²) R)).mono_set Metric.ball_subset_closedBall
    change Integrable (fun y ↦ ⟪GLSolvability.linearizedOp w (corePhase w b) y,translation w j y⟫_ℝ) ∧ _ at hi₀
    rw [integral_add hi₀.1.integrableOn hi₁,curvature_moment_zero hw hR]
    rw [← integral_indicator Metric.isOpen_ball.measurableSet]
    have hE : (Metric.ball (0:ℝ²) R).indicator
        (fun y ↦ ⟪GLSolvability.linearizedOp w (corePhase w b) y,translation w j y⟫_ℝ) =
        fun y ↦ ⟪GLSolvability.linearizedOp w (corePhase w b) y,translation w j y⟫_ℝ := by
      funext y
      by_cases hy : y ∈ Metric.ball (0:ℝ²) R
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        have hR' : R ≤ ‖y‖ := le_of_not_gt (fun h ↦ hy (by simpa [Metric.mem_ball,dist_zero_right] using h))
        have hzero : GLSolvability.linearizedOp w (corePhase w b) y = 0 := by
          have hC := (op_smooth hw (core_slice_smooth hw b)).continuous
          have hz : ∀ z : ℝ², 2 < ‖z‖ → GLSolvability.linearizedOp w (corePhase w b) z = 0 := by
            intro z hz
            have he : corePhase w b =ᶠ[𝓝 z] 0 := by
              filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
              exact core_zero b hx.le
            have he' : GLSolvability.linearizedOp w (corePhase w b) z =
                GLSolvability.linearizedOp w (fun _ ↦ 0) z := op_congr he
            rw [he']
            simp [GLSolvability.linearizedOp,laplacian_const]
          have hy0 : 0 < ‖y‖ := by linarith
          have hlim : Tendsto (fun t : ℝ ↦ t • y) (𝓝[>] 1) (𝓝 y) := by
            have HC : Continuous (fun t : ℝ ↦ t • y) := continuous_id.smul continuous_const
            have H := (HC.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Ioi 1)
            change Tendsto _ _ (𝓝 ((1:ℝ) • y)) at H
            simpa only [one_smul] using H
          have HH := (hC.continuousAt (x := y)).tendsto.comp hlim
          apply tendsto_nhds_unique HH
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : 1 < t := ht
          symm
          apply hz
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
          nlinarith [mul_pos (sub_pos.mpr ht') hy0]
        simp [hzero]
    rw [hE, add_zero]
    exact hi₀.2
  ext j
  fin_cases j <;> exact H _

end LeadingProfile
end GPFilament
