/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.MatchingProjection
public import GPFilament.Planar.InverseLow
import GLSolvability.Preliminaries.MeasureTheory.Integral.EuclideanPolar
import GLSolvability.Proof.ModeZero.Kernel
import all GLSolvability.Proof.Fourier.LowModes
import all GPFilament.Planar.InverseNormal

/-! # Elimination of the homogeneous phase mean by normalization -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function Asymptotics
open scoped ContDiff InnerProductSpace Real Topology Interval

namespace GPFilament.Matching

open EuclideanSpace GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem modeZero_phaseMean (w : ℝ → ℝ) (u : ℝ² → ℂ) (r : ℝ) :
    modeZeroCoeff (psi w u) r 0 = phaseMean w u r := by
  let f (t : ℝ) := (psi w u (polar r t)).re
  have hp : Function.Periodic f (2*π) := fun t ↦ congrArg Complex.re (periodic_polar (psi w u) r t)
  change (2*π)⁻¹ * (∫ t in -π..π, f t) = (2*π)⁻¹ * (∫ t in (0:ℝ)..2*π, f t)
  congr 1
  simpa only [show (-π) + 2*π = π by ring,zero_add] using hp.intervalIntegral_add_eq (-π) 0

private theorem phaseMoment_eq_const {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {u : ℝ² → ℂ} (hu : Continuous u) {c : ℝ}
    (hc : ∀ r > 0, modeZeroCoeff (psi w u) r 0 = c) :
    phaseMoment w u = c * phaseMoment w (phaseField w) := by
  let F (z : ℝ²) : ℝ := ⟪u z, phaseField w z⟫_ℝ
  let G (z : ℝ²) : ℝ := ⟪phaseField w z, phaseField w z⟫_ℝ
  let B := ball (0:ℝ²) 2
  have hFi : Integrable (B.indicator F) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_phasePair hw hu)
  have hGi : Integrable (B.indicator G) :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_phasePair hw (continuous_phaseField hw))
  change (∫ x in B, F x) = c * (∫ x in B, G x)
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball,
    integral_eq_integral_polar_iterated hFi,integral_eq_integral_polar_iterated hGi,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr₀ : 0 < r := hr
  have hbn (t : ℝ) : polar r t ∈ B ↔ r < 2 := by
    change polar r t ∈ ball (0:ℝ²) 2 ↔ _
    rw [mem_ball_zero_iff,EuclideanSpace.norm_polar_of_pos hr₀]
  change (∫ t in Ioo (-π) π, r • B.indicator F (polar r t)) =
    c * (∫ t in Ioo (-π) π, r • B.indicator G (polar r t))
  by_cases hb : r < 2
  · have hF (t : ℝ) : r • B.indicator F (polar r t) =
        (r*w r^2) * (psi w u (polar r t)).re := by
      rw [indicator_of_mem ((hbn t).mpr hb)]
      let y := polar r t
      have hy : y ≠ 0 := norm_pos_iff.mp (by rw [show ‖y‖ = r from EuclideanSpace.norm_polar_of_pos hr₀ t]; exact hr₀)
      have hn : phaseField w y ≠ 0 := mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy)
      have he : u y = phaseField w y * psi w u y := (mul_div_cancel₀ _ hn).symm
      have hW : ‖phaseField w y‖ = w r := by
        unfold phaseField
        rw [norm_mul,Complex.norm_I,one_mul,hw.toGL.norm_vortex_eq hy,EuclideanSpace.norm_polar_of_pos hr₀]
      change r * ⟪u y,phaseField w y⟫_ℝ = _
      rw [he]
      have hI : ⟪phaseField w y * psi w u y, phaseField w y⟫_ℝ =
          ‖phaseField w y‖^2 * (psi w u y).re := by
        rw [Complex.sq_norm]
        simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
        ring
      rw [hI,hW]
      ring
    have hG (t : ℝ) : r • B.indicator G (polar r t) = r*w r^2 := by
      rw [indicator_of_mem ((hbn t).mpr hb)]
      change r * ⟪phaseField w (polar r t),phaseField w (polar r t)⟫_ℝ = _
      have hy : polar r t ≠ 0 :=
        norm_pos_iff.mp (by rw [EuclideanSpace.norm_polar_of_pos hr₀]; exact hr₀)
      rw [real_inner_self_eq_norm_sq,phaseField,norm_mul,Complex.norm_I,one_mul,
        hw.toGL.norm_vortex_eq hy,EuclideanSpace.norm_polar_of_pos hr₀]
    simp_rw [hF,hG,integral_const_mul,integral_const]
    have hvol : (volume (Ioo (-π) π)).toReal = 2*π := by
      rw [Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      ring
    rw [measureReal_restrict_apply_univ]
    change _ = c * (r * (volume (Ioo (-π) π)).toReal • w r ^ 2)
    rw [hvol,smul_eq_mul]
    have hi : (∫ t in Ioo (-π) π, (psi w u (polar r t)).re) =
        ∫ t in -π..π, (psi w u (polar r t)).re := by
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [hi]
    have H := hc r hr₀
    change (2*π)⁻¹ * (∫ t in -π..π, (psi w u (polar r t)).re) = c at H
    have hπ : (2*π:ℝ) ≠ 0 := by positivity
    replace H := (inv_mul_eq_iff_eq_mul₀ hπ).mp H
    rw [H]
    ring
  · have hF (t : ℝ) : B.indicator F (polar r t) = 0 := indicator_of_notMem (fun h ↦ hb ((hbn t).mp h)) _
    have hG (t : ℝ) : B.indicator G (polar r t) = 0 := indicator_of_notMem (fun h ↦ hb ((hbn t).mp h)) _
    simp [hF,hG]

theorem normalized_modeZero_phase_zero {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (h : planarSource) (hmean : ∀ r > 0, phaseMean w h r = 0) :
    ∀ r > 0, modeZeroCoeff (psi w (normalizedLowInverse hw h)) r 0 = 0 := by
  let u := normalizedLowInverse hw h
  let a := modeZeroCoeff (psi w u)
  let a' := modeZeroCoeff (radialDeriv (psi w u))
  have hu := normalizedLowInverse_spec hw h
  have hm : IsRegularMode w 0 1 (modeZeroCoeff (psi w h)) a a' := by
    simpa only [planarModeCoeff,ite_true] using isRegularMode_planarModeCoeff hw hu.1 hu.2.1 hu.2.2.1 0 .one
  have hph (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t ↦ a t 0) (a' s 0) s ∧
      HasDerivAt (fun t ↦ a' t 0) (-(s⁻¹ + 2*(deriv w s/w s))*a' s 0) s := by
    obtain ⟨H,H'⟩ := hm.solution s hs
    let L : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0
    refine ⟨L.hasFDerivAt.comp_hasDerivAt s H, (L.hasFDerivAt.comp_hasDerivAt s H').congr_deriv ?_⟩
    have hz : modeZeroCoeff (psi w h) s 0 = 0 := (modeZero_phaseMean w h s).trans (hmean s hs)
    simp [L,modeCoupling_apply,hz]
    ring
  have hproj : (fun r ↦ a r 0) =O[𝓝[>] 0] a := isBigO_of_le _ fun r ↦ by
    rw [Real.norm_eq_abs]
    exact EuclideanSpace.abs_apply_le_norm _ _
  obtain ⟨c,hc⟩ := hw.toGL.exists_const_of_modeZero_phase (z' := fun t ↦ a' t 0)
    (fun s hs ↦ by simpa only [neg_mul] using hph s hs) (hproj.trans hm.origin)
  have hnorm := phaseMoment_eq_const hw hu.1.continuous (fun r hr ↦ hc (show r ∈ Ioi 0 from hr))
  rw [hu.2.2.2.2] at hnorm
  have hc₀ : c = 0 := (mul_eq_zero.mp hnorm.symm).resolve_right (phaseMoment_phaseField_pos hw).ne'
  exact fun r hr ↦ (hc (show r ∈ Ioi 0 from hr)).trans hc₀

end GPFilament.Matching

end
