/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscIntegration
public import GLSolvability.Proof.Setup.Pairing

/-! # The translation measurements in the first two real angular blocks -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Real Set
open scoped InnerProductSpace ContDiff

namespace GPFilament.DiscCoercivity

open EuclideanSpace
open GLSolvability (psi modeCoeff modeCoeff_eq_angularMode ModeType angularMode)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem psi_polar_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) (z : ℝ² → ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    psi w z (polar r t) = (w r : ℂ)⁻¹ * slice z (r,t) := by
  have hw₀ : (w r : ℂ) ≠ 0 := by exact_mod_cast (hw.pos hr).ne'
  have he := gauge_phase (w := w) hr t
  change gauge t * (Complex.I * GLSolvability.vortex w (polar r t)) = (w r : ℂ) at he
  have hne : Complex.I * GLSolvability.vortex w (polar r t) ≠ 0 := fun h ↦ hw₀ (by simpa [h] using he.symm)
  unfold psi
  rw [div_eq_iff hne]
  change _ = (w r : ℂ)⁻¹ * (gauge t * z (polar r t)) * _
  calc
    _ = (w r : ℂ)⁻¹ * (w r : ℂ) * z (polar r t) := by rw [inv_mul_cancel₀ hw₀,one_mul]
    _ = _ := by rw [← he]; ring

theorem translation_angles {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : Continuous z)
    {r : ℝ} (hr : 0 < r) :
    (∫ t in -Real.pi..Real.pi, (psi w z (polar r t)).re * Real.cos t) =
        Real.pi * (alpha (slice z) 0 0 r / w r) ∧
      (∫ t in -Real.pi..Real.pi, (psi w z (polar r t)).im * Real.sin t) =
        Real.pi * (-beta (slice z) 0 0 r / w r) ∧
      (∫ t in -Real.pi..Real.pi, (psi w z (polar r t)).re * Real.sin t) =
        Real.pi * (alpha (slice z) 0 1 r / w r) ∧
      (∫ t in -Real.pi..Real.pi, (psi w z (polar r t)).im * Real.cos t) =
        Real.pi * (beta (slice z) 0 1 r / w r) := by
  have hq : ContinuousOn (psi w z) (sphere 0 r) := by
    intro x hx
    have hx₀ : x ≠ 0 := by
      rintro rfl
      have := mem_sphere_zero_iff_norm.mp hx
      simp at this
      linarith
    exact (hz.continuousAt.div (continuousAt_const.mul hw.toGL.contDiff_vortex.continuous.continuousAt)
      (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hx₀))).continuousWithinAt
  obtain ⟨h₁,h₂⟩ := modeCoeff_eq_angularMode hr hq (le_refl 1)
  have hm (n : ℤ) : angularMode (psi w z) n r = (w r : ℂ)⁻¹ * radialCoeff (slice z) n r := by
    change coeff (fun t ↦ psi w z (polar r t)) n = _
    simp_rw [psi_polar_eq hw z hr,coeff_const_mul,radialCoeff]
  simp only [hm] at h₁ h₂
  have ha := congrArg (fun v : ℝ² ↦ v 0) h₁
  have hb := congrArg (fun v : ℝ² ↦ v 1) h₁
  have hc := congrArg (fun v : ℝ² ↦ v 0) h₂
  have hd := congrArg (fun v : ℝ² ↦ v 1) h₂
  simp only [modeCoeff,Nat.cast_one,one_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,← Complex.ofReal_inv,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,add_zero] at ha hb hc hd
  constructor
  · simp only [alpha,Nat.cast_zero,zero_add,ite_true,Complex.add_re]
    field_simp [Real.pi_pos.ne',(hw.pos hr).ne'] at ha ⊢
    linarith
  constructor
  · simp only [beta,Nat.cast_zero,zero_add,ite_true,Complex.sub_re]
    field_simp [Real.pi_pos.ne',(hw.pos hr).ne'] at hb ⊢
    linarith
  constructor
  · simp only [alpha,Nat.cast_zero,zero_add,(by decide : (1 : Fin 2) ≠ 0),ite_false,Complex.sub_im]
    field_simp [Real.pi_pos.ne',(hw.pos hr).ne'] at hc ⊢
    linarith
  · simp only [beta,Nat.cast_zero,zero_add,(by decide : (1 : Fin 2) ≠ 0),ite_false,Complex.add_im]
    field_simp [Real.pi_pos.ne',(hw.pos hr).ne'] at hd ⊢
    linarith

theorem translation_moments {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    {z : ℝ² → ℂ} (hz : Continuous z) {R : ℝ} (hR : 0 ≤ R) :
    cutoffMoment w χ R z 0 = -Real.pi * blockMoment w χ (alpha (slice z) 0 1) (beta (slice z) 0 1) R ∧
      cutoffMoment w χ R z 1 = Real.pi * blockMoment w χ (alpha (slice z) 0 0) (beta (slice z) 0 0) R := by
  have hcont (j : Fin 2) : Continuous (fun y : ℝ² ↦ χ ‖y‖ * ⟪fderiv ℝ (vortex w) y (single j 1),z y⟫_ℝ) :=
    (hχ.comp continuous_norm).mul (((hw.contDiff_vortex.continuous_fderiv (by simp)).clm_apply continuous_const).inner hz)
  have hpolar (j : Fin 2) : cutoffMoment w χ R z j =
      ∫ r in (0 : ℝ)..R, r * χ r * ∫ t in -Real.pi..Real.pi, ⟪fderiv ℝ (vortex w) (polar r t) (single j 1),z (polar r t)⟫_ℝ := by
    unfold cutoffMoment
    rw [integral_ball hR (continuous_integrable_ball (hcont j) R)]
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro r hr
    simp only [norm_polar_of_pos hr.1,intervalIntegral.integral_const_mul,mul_assoc]
    have hp : Periodic (fun t ↦ ⟪fderiv ℝ (vortex w) (polar r t) (single j 1),z (polar r t)⟫_ℝ) (2 * Real.pi) := by
      intro t
      simp [polar,Real.sin_add_two_pi,Real.cos_add_two_pi]
    have he := hp.intervalIntegral_add_eq (-Real.pi) 0
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,zero_add] at he
    rw [he]
  have hθ (r : ℝ) (hr : 0 < r) : Continuous (fun t ↦ psi w z (polar r t)) := by
    simp_rw [psi_polar_eq hw z hr]
    exact continuous_const.mul (gauge_smooth.continuous.mul (hz.comp (continuous_polar.comp (continuous_const.prodMk continuous_id))))
  constructor
  · rw [hpolar,blockMoment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro r hr
    obtain ⟨_,_,ha,hb⟩ := translation_angles hw hz hr.1
    have he (t : ℝ) : ⟪fderiv ℝ (vortex w) (polar r t) (single 0 1),z (polar r t)⟫_ℝ =
        -(w r ^ 2 / r) * ((psi w z (polar r t)).re * Real.sin t) -
          (w r * deriv w r) * ((psi w z (polar r t)).im * Real.cos t) := by
      rw [real_inner_comm,vortex_eq,hw.toGL.inner_fderiv_vortex_single_zero_polar z hr.1]
      field_simp [hr.1.ne',(hw.pos hr.1).ne']
    have hi : IntervalIntegrable (fun t ↦ (psi w z (polar r t)).re * Real.sin t) volume (-π) π :=
      ((Complex.continuous_re.comp (hθ r hr.1)).mul Real.continuous_sin).intervalIntegrable _ _
    have hj : IntervalIntegrable (fun t ↦ (psi w z (polar r t)).im * Real.cos t) volume (-π) π :=
      ((Complex.continuous_im.comp (hθ r hr.1)).mul Real.continuous_cos).intervalIntegrable _ _
    simp_rw [he]
    rw [intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,ha,hb]
    field_simp [hr.1.ne',(hw.pos hr.1).ne']
    ring
  · rw [hpolar,blockMoment,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro r hr
    obtain ⟨ha,hb,_,_⟩ := translation_angles hw hz hr.1
    have he (t : ℝ) : ⟪fderiv ℝ (vortex w) (polar r t) (single 1 1),z (polar r t)⟫_ℝ =
        (w r ^ 2 / r) * ((psi w z (polar r t)).re * Real.cos t) -
          (w r * deriv w r) * ((psi w z (polar r t)).im * Real.sin t) := by
      rw [real_inner_comm,vortex_eq,hw.toGL.inner_fderiv_vortex_single_one_polar z hr.1]
      field_simp [hr.1.ne',(hw.pos hr.1).ne']
    have hi : IntervalIntegrable (fun t ↦ (psi w z (polar r t)).re * Real.cos t) volume (-π) π :=
      ((Complex.continuous_re.comp (hθ r hr.1)).mul Real.continuous_cos).intervalIntegrable _ _
    have hj : IntervalIntegrable (fun t ↦ (psi w z (polar r t)).im * Real.sin t) volume (-π) π :=
      ((Complex.continuous_im.comp (hθ r hr.1)).mul Real.continuous_sin).intervalIntegrable _ _
    simp_rw [he]
    rw [intervalIntegral.integral_sub (hi.const_mul _) (hj.const_mul _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,ha,hb]
    field_simp [hr.1.ne',(hw.pos hr.1).ne']
    ring

end GPFilament.DiscCoercivity
