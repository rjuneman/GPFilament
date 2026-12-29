/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramAlgebra
import GPFilament.Linear.DiscGeometry

/-! # The unweighted vortex contribution to the Gram entry -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The planar symplectic density integrated on a disc is the boundary amplitude squared times π. -/
theorem lift_vortex_pairing_integral {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {R : ℝ} (hR : 0 ≤ R) :
    (∫ y in ball (0 : ℝ²) R,
      ⟪Complex.I * fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 0 1),
        fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ) =
      Real.pi * w R ^ 2 := by
  let e (j : Fin 2) := EuclideanSpace.single j (1 : ℝ)
  let W := GLSolvability.vortex w
  let d (y : ℝ²) : ℝ := ⟪Complex.I * fderiv ℝ W y (e 0), fderiv ℝ W y (e 1)⟫_ℝ
  have hdW := hw.toGL.contDiff_vortex.continuous_fderiv (by simp)
  have hc : Continuous d := (continuous_const.mul (hdW.clm_apply continuous_const)).inner
    (hdW.clm_apply continuous_const)
  have hi : IntegrableOn d (ball 0 R) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  change (∫ y in ball (0 : ℝ²) R, d y) = _
  rw [DiscCoercivity.integral_ball hR hi]
  let a (r : ℝ) : ℝ := (W (r • e 0)).re
  have ha : ContDiff ℝ ∞ a :=
    Complex.reCLM.contDiff.comp (hw.toGL.contDiff_vortex.comp (contDiff_id.smul contDiff_const))
  have haw (r : ℝ) (hr : 0 ≤ r) : a r = w r := by
    rcases eq_or_lt_of_le hr with rfl | hr₀
    · simp [a, W, GLSolvability.vortex, hw.apply_zero]
    · have hnorm : ‖r • e 0‖ = r := by simp [e, norm_smul, Real.norm_of_nonneg hr]
      have hne : r • e 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact hr₀.ne')
      unfold a W GLSolvability.vortex
      simp only [hne, ite_false, hnorm]
      have hx : (r • e 0) 0 = r := by simp [e, EuclideanSpace.single]
      have hy : (r • e 0) 1 = 0 := by simp [e, EuclideanSpace.single]
      rw [hx, hy]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_mul, ← Complex.ofReal_div,
        Complex.ofReal_re]
      rw [mul_div_assoc, div_self hr₀.ne', mul_one]
  let F (r : ℝ) := Real.pi * a r ^ 2
  have hF : ContDiff ℝ 1 F := (contDiff_const.mul (ha.pow 2)).of_le (by simp)
  have hder (r : ℝ) : HasDerivAt F (2 * Real.pi * a r * deriv a r) r := by
    convert (((ha.differentiable (by simp) r).hasDerivAt.pow 2).const_mul Real.pi) using 1
    ring
  have hint :
      (∫ r in (0 : ℝ)..R, r * ∫ t in (0 : ℝ)..2 * Real.pi, d (EuclideanSpace.polar r t)) =
        ∫ r in (0 : ℝ)..R, deriv F r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hR] at hr
    have hz : a 0 = 0 := (haw 0 le_rfl).trans hw.apply_zero
    by_cases hr₀ : r = 0
    · subst r
      simp only [zero_mul, (hder 0).deriv, hz, mul_zero]
    have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr₀)
    have hda : deriv a r = deriv w r := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Ioi_mem_nhds hrp] with u hu using haw u hu.le
    have hd (t : ℝ) : d (EuclideanSpace.polar r t) = w r * deriv w r / r := by
      have hn := EuclideanSpace.norm_polar_of_pos hrp t
      have hy := norm_ne_zero_iff.mp (hn.trans_ne hr₀)
      simpa only [d, W, e, hn] using lift_vortex_pairing hw hy
    simp_rw [hd]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, (hder r).deriv, haw r hr.1, hda]
    field_simp [hr₀]
  rw [hint, intervalIntegral.integral_deriv_eq_sub
    (fun r _ ↦ hF.differentiable (by simp) r) (hF.continuous_deriv_one.intervalIntegrable _ _)]
  simp [F, haw R hR, haw 0 le_rfl, hw.apply_zero]

end GPFilament.LiftSize

end
