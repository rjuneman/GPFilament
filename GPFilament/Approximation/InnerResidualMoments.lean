/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldSymbol
public import GPFilament.Inner.LeadingProfileMomentBound
public import GPFilament.Approximation.TubeOperatorExpansion

/-! # The cut-off translation moments in the inner residual -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff

namespace GPFilament.InnerField

open LeadingProfile PhaseKernel WaveResidual SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {w : ℝ → ℝ}

theorem dualCoefficients_curvature (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R)
    (k b : ℝ²) (j : Fin 2) :
    dualCoefficients w R (leadingSource w R k b) j =
      k j * dualCoefficients w R (leadingSource w R (EuclideanSpace.single j 1) 0) j := by
  let e : ℝ² := EuclideanSpace.single j 1
  simp only [coefficients_apply,weighted_source_split hw hR,weighted_tail_identity hw hR]
  have hj : e j = 1 := by simp [e,EuclideanSpace.single]
  change _ = _ * (_ * ∫ r in (7/8*R)..R, (matchingCutoff R (EuclideanSpace.polar r 0)-1) *
    (Real.pi * e j * (((1+2*coreConstant w R+2*Real.log r)*(w r*deriv w r)) - deriv w r^2*r)))
  rw [hj]
  have he (r : ℝ) :
      (matchingCutoff R (EuclideanSpace.polar r 0)-1) *
        (Real.pi*k j*(((1+2*coreConstant w R+2*Real.log r)*(w r*deriv w r))-deriv w r^2*r)) =
        k j * ((matchingCutoff R (EuclideanSpace.polar r 0)-1) *
        (Real.pi*1*(((1+2*coreConstant w R+2*Real.log r)*(w r*deriv w r))-deriv w r^2*r))) := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  ring

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem dual_moment_core_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∃ p : ℕ, ∀ {S : Set Q} {R₁ G ε A : ℝ} {k b : Q → ℝ²},
      UniqueDiffOn ℝ S → 20 ≤ R₁ → 1 ≤ G → Real.log R₁ ≤ G → 0 < ε →
      1 ≤ G*ε*R₁ → 0 ≤ A → JetBound n S k A →
      IsSymbol n (B*A*G^p*ε^3) 0 S (ball 0 5)
        (fun v y ↦ (ε : ℂ) * dualCutoff y *
          fderiv ℝ (vortex w) y (dualCoefficients w R₁ (leadingSource w R₁ (k v) (b v)))) := by
  let F (i : Fin 2) (y : ℝ²) : ℂ := (dualCutoff y : ℂ) *
    fderiv ℝ (vortex w) y (EuclideanSpace.single i 1)
  have hF (i : Fin 2) : ContDiff ℝ ∞ (F i) :=
    (Complex.ofRealCLM.contDiff.comp dual_smooth).mul
      ((hw.toGL.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const)
  choose J hJ hEnv using fun i ↦
    compact_normal_envelope (Q := Q) n 0 (hF i) (by norm_num : (0:ℝ) ≤ 2)
      (fun y hy ↦ by change F i y = 0; simp [F,dual_zero hy])
  obtain ⟨C,p,hCoef⟩ := (leading_moments hw).2
  let C' := max 0 C
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let B := ‖L‖*(2:ℝ)^n*C'*(2:ℝ)^p*(J 0+J 1)
  have hC' : 0 ≤ C' := le_max_left _ _
  refine ⟨B,by unfold B; positivity [hJ 0,hJ 1],p+2,?_⟩
  intro S R₁ G ε A k b hS hR hG hlog hε hAnn hA hk
  let D := ball (0:ℝ²) 5
  let c (i : Fin 2) := dualCoefficients w R₁ (leadingSource w R₁ (EuclideanSpace.single i 1) 0) i
  have hc (i : Fin 2) : |c i| ≤ C'*(2*G)^p * (G*ε)^2 := by
    have H := hCoef R₁ (by linarith) (EuclideanSpace.single i 1) 0
    rw [EuclideanSpace.orthonormal_single.1 i,mul_one] at H
    have H' := (PiLp.norm_apply_le (dualCoefficients w R₁
      (leadingSource w R₁ (EuclideanSpace.single i 1) 0)) i).trans H
    have hR₀ : 0 < R₁ := by linarith
    have hInv : R₁⁻¹ ≤ G*ε := (inv_le_iff_one_le_mul₀ hR₀).mpr hAnn
    have hLog₀ : 0 ≤ 1+Real.log R₁ := by
      linarith [Real.log_nonneg (show 1 ≤ R₁ by linarith)]
    have hlog' : 1+Real.log R₁ ≤ 2*G := by linarith
    calc
      _ ≤ C*(1+Real.log R₁)^p/R₁^2 := H'
      _ = C*(1+Real.log R₁)^p * (R₁⁻¹)^2 := by rw [div_eq_mul_inv,inv_pow]
      _ ≤ _ := by
        have hInv₀ : 0 ≤ R₁⁻¹ := inv_nonneg.mpr hR₀.le
        gcongr
        exact le_max_right _ _
  let M (i : Fin 2) : ℝ² →L[ℝ] ℝ := (ε*c i) • EuclideanSpace.proj i
  have hM (i : Fin 2) : ‖M i‖ ≤ ε*(C'*(2*G)^p*(G*ε)^2) := by
    have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      simpa using PiLp.norm_apply_le x i
    rw [show M i = (ε*c i) • EuclideanSpace.proj i from rfl,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hε]
    exact (mul_le_of_le_one_right (by positivity) hproj).trans (mul_le_mul_of_nonneg_left (hc i) hε.le)
  have H := Envelope.sum (Finset.univ : Finset (Fin 2)) hS isOpen_ball (fun i _ ↦
    Envelope.bilinear hS isOpen_ball L
      (parameter_envelope (D := D) hS isOpen_ball ((hk.clm (M i) hS).mono (mul_le_mul_of_nonneg_right (hM i) hA)))
      (hEnv i hS (isOpen_ball (x := (0:ℝ²)) (ε := 5))))
  refine Envelope.toSymbol ((H.congr (by
    intro z hz
    change ∑ i : Fin 2, ((ε*c i)*k z.1 i) • F i z.2 =
      (ε : ℂ) * dualCutoff z.2 * fderiv ℝ (vortex w) z.2 (dualCoefficients w R₁ (leadingSource w R₁ (k z.1) (b z.1)))
    rw [TubeOperator.fderiv_coordinates,Finset.mul_sum]
    simp only [F,Complex.real_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [dualCoefficients_curvature hw (by linarith)]
    push_cast
    ring)).mono (by
    intro y hy
    simp only [Real.rpow_zero,mul_one]
    rw [Fin.sum_univ_two,mul_pow,mul_pow,pow_add]
    unfold B
    ring_nf
    rfl))

end GPFilament.InnerField
