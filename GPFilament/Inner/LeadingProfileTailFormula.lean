/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTail
public import GPFilament.Inner.LeadingProfileMoments

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem phaseMode_scaled_operator {w F : ℝ → ℝ} (hw : IsVortexProfile w)
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (a : ℝ²) (z : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let y := EuclideanSpace.polar r θ
    GLSolvability.linearizedOp w (fun x ↦ z * phaseMode w F a x) y = Complex.I * vortex w y *
      (z * ((((deriv (deriv F) r + (r⁻¹ + 2 * deriv w r / w r) * deriv F r - (r^2)⁻¹ * F r) *
        angularMode a θ : ℝ) : ℂ) +
        Complex.I * ((2 * (r^2)⁻¹ * F r * angularMode' a θ : ℝ) : ℂ)) -
        2 * Complex.I * (w r : ℂ)^2 * ((z.im * F r * angularMode a θ : ℝ) : ℂ)) := by
  let y := EuclideanSpace.polar r θ
  have hy : y ≠ 0 := norm_ne_zero_iff.mp ((EuclideanSpace.norm_polar_of_pos hr θ).trans_ne hr.ne')
  let ψ (y : ℝ²) := z * (radialPhase F a y : ℂ)
  have hψ : ContDiffAt ℝ ∞ ψ y := contDiffAt_const.mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y (radialPhase_smoothAt hF a hy))
  have hR : (fun r ↦ ψ (EuclideanSpace.polar r θ)) =ᶠ[𝓝 r] fun r ↦ z * ((F r : ℂ) * (angularMode a θ : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simp [ψ,radialPhase_polar F a ht]
  have hR' : (deriv fun r ↦ ψ (EuclideanSpace.polar r θ)) =ᶠ[𝓝 r]
      fun r ↦ z * (((deriv F r : ℝ) : ℂ) * (angularMode a θ : ℂ)) := by
    filter_upwards [hR.deriv, Ioi_mem_nhds hr] with t ht ht'
    rw [ht]
    exact (((hF.contDiffAt (Ioi_mem_nhds ht')).differentiableAt (by simp)).hasDerivAt.ofReal_comp.mul_const _).const_mul z |>.deriv
  have hRd := ((hF.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)
  have hθ : (fun θ ↦ ψ (EuclideanSpace.polar r θ)) = fun θ ↦ z * ((F r : ℂ) * (angularMode a θ : ℂ)) := by
    funext θ
    simp [ψ,radialPhase_polar F a hr]
  have hθ' : (deriv fun θ ↦ ψ (EuclideanSpace.polar r θ)) = fun θ ↦ z * ((F r : ℂ) * (angularMode' a θ : ℂ)) := by
    rw [hθ]
    funext θ
    exact (((angularD a θ).ofReal_comp.const_mul _).const_mul z).deriv
  have he : (fun x ↦ z * phaseMode w F a x) =
      fun x ↦ Complex.I * GLSolvability.vortex w x * ψ x := by
    funext x
    simp only [phaseMode, vortex_eq, ψ]
    ring
  rw [he]
  change _ = Complex.I * GLSolvability.vortex w y * _
  rw [GLSolvability.linearizedOp_iW_mul hw.toGL hy (hψ.of_le (by simp))]
  change _ * GLSolvability.reducedOp _ _ (fun y ↦ ψ y) (EuclideanSpace.polar r θ) = _
  rw [GLSolvability.reducedOp_polar _ _ hr (hψ.of_le (by simp)), hR'.deriv_eq,
    (hRd.hasDerivAt.ofReal_comp.mul_const _).const_mul z |>.deriv, hR'.self_of_nhds, hθ',
    (((angularDD a θ).ofReal_comp.const_mul _).const_mul z).deriv]
  simp [ψ, radialPhase_polar F a hr, Complex.mul_im]
  ring_nf
  simp

theorem derivative_vortex_polar {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) (a : ℝ²) : let y := EuclideanSpace.polar r θ
    fderiv ℝ (vortex w) y a = Complex.I * vortex w y *
      ((angularMode' a θ / r : ℝ) - Complex.I * ((deriv w r / w r * angularMode a θ : ℝ) : ℂ)) := by
  dsimp only
  let y := EuclideanSpace.polar r θ
  have ha : a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 := by
    ext j
    fin_cases j <;> simp
  have hD : fderiv ℝ (vortex w) y a = a 0 • translation w 0 y + a 1 • translation w 1 y := by
    calc
      _ = fderiv ℝ (vortex w) y (a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1) :=
        congrArg _ ha
      _ = _ := by simp only [map_add, map_smul, translation]
  change fderiv ℝ (vortex w) y a = _
  rw [hD]
  have h0 := hw.toGL.fderiv_vortex_single_zero hr θ
  have h1 := hw.toGL.fderiv_vortex_single_one hr θ
  change translation w 0 y = _ at h0
  change translation w 1 y = _ at h1
  rw [h0,h1]
  simp only [Complex.real_smul, angularMode, angularMode', vortex_eq, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
  ring

theorem angular_rotation (k : ℝ²) (θ : ℝ) :
    angularMode' (rotPlane k) θ = angularMode k θ ∧ angularMode' k θ = -angularMode (rotPlane k) θ := by
  simp [angularMode', angularMode, rotPlane]
  ring

private theorem tailPhase_deriv {r : ℝ} (hr : 0 < r) :
    deriv tailPhase r = ((Real.log r)^2 - 2*Real.log r)/(2*r^2) := by
  have H := (((Real.hasDerivAt_log hr.ne').pow 2).neg.div
    ((hasDerivAt_id r).const_mul 2) (mul_ne_zero (by norm_num) hr.ne'))
  convert H.deriv using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, Pi.neg_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
                           field_simp [hr.ne']
                           ring)

private theorem tailAmplitude_deriv {r : ℝ} (hr : 0 < r) :
    deriv tailAmplitude r = (Real.log r - 1)/(2*r^2) := by
  have H := ((Real.hasDerivAt_log hr.ne').neg.div
    ((hasDerivAt_id r).const_mul 2) (mul_ne_zero (by norm_num) hr.ne'))
  convert H.deriv using 1
  all_goals first | rfl | (simp only [Pi.neg_apply, id_eq]
                           field_simp [hr.ne']
                           ring)

private theorem tailPhase_deriv₂ {r : ℝ} (hr : 0 < r) :
    deriv (deriv tailPhase) r = (-(Real.log r)^2+3*Real.log r-1)/r^3 := by
  have he : deriv tailPhase =ᶠ[𝓝 r] fun r ↦ ((Real.log r)^2 - 2*Real.log r)/(2*r^2) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using tailPhase_deriv hx
  rw [he.deriv_eq]
  have h := Real.hasDerivAt_log hr.ne'
  have H := (((h.pow 2).sub (h.const_mul 2)).div
    (((hasDerivAt_id r).pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne')))
  convert H.deriv using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, Pi.sub_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
                           field_simp [hr.ne']
                           ring)

private theorem tailAmplitude_deriv₂ {r : ℝ} (hr : 0 < r) :
    deriv (deriv tailAmplitude) r = (3-2*Real.log r)/(2*r^3) := by
  have he : deriv tailAmplitude =ᶠ[𝓝 r] fun r ↦ (Real.log r - 1)/(2*r^2) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using tailAmplitude_deriv hx
  rw [he.deriv_eq]
  have H := (((Real.hasDerivAt_log hr.ne').sub_const 1).div
    (((hasDerivAt_id r).pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne')))
  convert H.deriv using 1
  all_goals first | rfl | (simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
                           field_simp [hr.ne']
                           ring)

private theorem curvRadial_deriv₂ {r : ℝ} (hr : 2 < r) :
    deriv (deriv curvRadial) r = -1/(2*r) := by
  have he : deriv curvRadial =ᶠ[𝓝 r] fun r ↦ -(1/2:ℝ)*(Real.log r+1) := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using curvRadial_deriv_outer hx.le
  rw [he.deriv_eq]
  have H := (((Real.hasDerivAt_log (by linarith : r ≠ 0)).add_const 1).const_mul (-(1/2):ℝ))
  rw [H.deriv]
  ring

private theorem phaseMode_smoothAt {w F : ℝ → ℝ} (hw : IsVortexProfile w)
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (a : ℝ²) {y : ℝ²} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (phaseMode w F a) y :=
  (contDiffAt_const.mul hw.contDiff_vortex.contDiffAt).mul
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y (radialPhase_smoothAt hF a hy))

theorem tail_operator_polar {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℝ²) {r : ℝ} (hr : 2 < r)
    (θ : ℝ) : let y := EuclideanSpace.polar r θ
    GLSolvability.linearizedOp w (tailField w k) y =
      Complex.I * vortex w y *
        (((Real.log r-1)/r^3 + (deriv w r / w r)*(Real.log r^2 - 2*Real.log r)/r^2) *
          (angularMode (rotPlane k) θ : ℝ) +
          Complex.I * (((1 - Real.log r^2)/r^3 +
            (deriv w r / w r)*(Real.log r - 1)/r^2 + w r^2 * Real.log r/r) * angularMode k θ : ℝ)) := by
  dsimp only
  let y := EuclideanSpace.polar r θ
  have hp : 0 < r := by linarith
  have hn : ‖y‖ = r := EuclideanSpace.norm_polar_of_pos hp θ
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hp.ne')
  let u := phaseMode w tailPhase (rotPlane k)
  let v (x : ℝ²) := Complex.I * phaseMode w tailAmplitude k x
  have he : tailField w k =ᶠ[𝓝 y] u + v := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show 2 < ‖y‖ by rwa [hn])]
      with x hx
    simp [tailField, cutoff_one hx.le, u, v]
  have hu := phaseMode_smoothAt hw tailPhase_smooth (rotPlane k) hy
  have hv : ContDiffAt ℝ ∞ v y := contDiffAt_const.mul (phaseMode_smoothAt hw tailAmplitude_smooth k hy)
  change GLSolvability.linearizedOp w (tailField w k) y = _
  rw [op_congr he]
  have hadd : GLSolvability.linearizedOp w (u+v) y =
      GLSolvability.linearizedOp w u y + GLSolvability.linearizedOp w v y := by
    have H : Δ (u + v) y = Δ u y + Δ v y :=
      (hu.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).laplacian_add (hv.of_le (by simp))
    simp only [GLSolvability.linearizedOp, H, Pi.add_apply,inner_add_right, Complex.ofReal_add]
    ring
  rw [hadd]
  change GLSolvability.linearizedOp w (phaseMode w tailPhase (rotPlane k)) (EuclideanSpace.polar r θ) +
    GLSolvability.linearizedOp w (fun x ↦ Complex.I * phaseMode w tailAmplitude k x) (EuclideanSpace.polar r θ) = _
  rw [phaseMode_operator hw tailPhase_smooth _ hp θ, phaseMode_scaled_operator hw tailAmplitude_smooth k Complex.I hp θ,
    tailPhase_deriv hp, tailPhase_deriv₂ hp, tailAmplitude_deriv hp, tailAmplitude_deriv₂ hp,
    (angular_rotation k θ).1, (angular_rotation k θ).2]
  simp only [tailPhase, tailAmplitude, Complex.I_im, one_mul]
  push_cast
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hp.ne']
  ring_nf
  rw [Complex.I_sq]
  ring

theorem leading_source_polar {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k : ℝ²)
    {r : ℝ} (hr : 2 < r) (θ : ℝ) : let y := EuclideanSpace.polar r θ
    leadingSource w R k 0 y = Complex.I * vortex w y *
      (((-(deriv w r / w r)*(Real.log r + 1 + coreConstant w R)) * angularMode (rotPlane k) θ : ℝ) +
        Complex.I * (((-(Real.log r + coreConstant w R)/r + deriv w r / w r) * angularMode k θ : ℝ) : ℂ)) := by
  dsimp only
  have hp : 0 < r := by linarith
  have hc : angularMode' (coreConstant w R • rotPlane k) θ = coreConstant w R * angularMode k θ := by
    rw [← (angular_rotation k θ).1]
    simp only [angularMode',PiLp.smul_apply,smul_eq_mul]
    ring
  have hc' : angularMode (coreConstant w R • rotPlane k) θ = coreConstant w R * angularMode (rotPlane k) θ := by
    simp only [angularMode,PiLp.smul_apply,smul_eq_mul]
    ring
  unfold leadingSource
  rw [curv_mode_eq, zero_add, phaseMode_operator hw curvRadial_smooth _ hp θ,
    derivative_vortex_polar hw hp θ, derivative_vortex_polar hw hp θ,
    curvRadial_outer hr.le, curvRadial_deriv_outer hr.le, curvRadial_deriv₂ hr,
    (angular_rotation k θ).1, (angular_rotation k θ).2,hc,hc']
  push_cast
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hp.ne']
  ring_nf
  rw [Complex.I_sq]
  ring

theorem remainder_polar {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k : ℝ²)
    {r : ℝ} (hr : 2 < r) (θ : ℝ) : let y := EuclideanSpace.polar r θ
    GLSolvability.psi w (tailRemainder w R k) y =
      (remainderPhase w (coreConstant w R) r * angularMode (rotPlane k) θ : ℝ) +
      Complex.I * ((remainderAmplitude w (coreConstant w R) r * angularMode k θ : ℝ) : ℂ) := by
  dsimp only
  have hp : 0 < r := by linarith
  have hn : EuclideanSpace.polar r θ ≠ 0 := norm_ne_zero_iff.mp
    ((EuclideanSpace.norm_polar_of_pos hp θ).trans_ne hp.ne')
  have Hv : (Complex.I * GLSolvability.vortex w (EuclideanSpace.polar r θ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hn)
  unfold GLSolvability.psi tailRemainder
  rw [tail_operator_polar hw k hr θ, leading_source_polar hw R k hr θ]
  simp only [vortex_eq, ← mul_add, mul_div_cancel_left₀ _ Hv]
  unfold remainderPhase remainderAmplitude
  push_cast
  field_simp [show (r:ℂ) ≠ 0 by exact_mod_cast hp.ne']
  ring

end LeadingProfile
end GPFilament
