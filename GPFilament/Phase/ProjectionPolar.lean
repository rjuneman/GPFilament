/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Profile
import GLSolvability.Proof.Setup.PartialVortex

@[expose] public noncomputable section

open scoped InnerProductSpace Real Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem inner_mul_mul (c a b : ℂ) : ⟪c*a,c*b⟫_ℝ = ‖c‖^2 * ⟪a,b⟫_ℝ := by
  rw [Complex.inner,Complex.inner,map_mul]
  have e : c * b * ((starRingEnd ℂ) c * (starRingEnd ℂ) a) =
      (c * (starRingEnd ℂ) c) * (b * (starRingEnd ℂ) a) := by ring
  rw [e,Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]

private theorem inner_complex_eq (a b : ℂ) : ⟪a,b⟫_ℝ = a.re*b.re + a.im*b.im := by
  rw [Complex.inner]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- At each positive radius the vortex derivative pairs the imaginary drift
with the two translation directions through the planar rotation. -/
theorem drift_translation_pairing_polar {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) (a : ℝ²) (j : Fin 2) :
    ⟪Complex.I * fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) a,
      fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single j 1)⟫_ℝ =
      (w r * deriv w r / r) * (!₂[-a 1,a 0] : ℝ²) j := by
  let y := EuclideanSpace.polar r θ
  let V := Complex.I * vortex w y
  let σ₀ : ℂ := ((-(Real.sin θ/r) : ℝ) : ℂ) -
    Complex.I * ((deriv w r / w r * Real.cos θ : ℝ) : ℂ)
  let σ₁ : ℂ := ((Real.cos θ/r : ℝ) : ℂ) -
    Complex.I * ((deriv w r / w r * Real.sin θ : ℝ) : ℂ)
  let A := fderiv ℝ (vortex w) y
  have H := (profile_bridge w).mp hw
  have h₀ : A (EuclideanSpace.single 0 1) = V*σ₀ :=
    H.fderiv_vortex_single_zero hr θ
  have h₁ : A (EuclideanSpace.single 1 1) = V*σ₁ :=
    H.fderiv_vortex_single_one hr θ
  have ha : a = a 0 • EuclideanSpace.single 0 1 + a 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  have he : Complex.I * A a = V * (Complex.I * ((a 0 : ℂ)*σ₀ + (a 1 : ℂ)*σ₁)) := by
    conv_lhs => rw [ha]
    rw [map_add,map_smul,map_smul,h₀,h₁,Complex.real_smul,Complex.real_smul]
    ring
  have hy : ‖y‖ = r := (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne hr.ne')
  have hV : ‖V‖ = w r := by
    rw [show V = Complex.I * GLSolvability.vortex w y from rfl,norm_mul,Complex.norm_I,one_mul,
      H.norm_vortex_eq hy₀,hy]
  have hw₀ := (H.pos hr).ne'
  have htrig := Real.sin_sq_add_cos_sq θ
  change ⟪Complex.I * A a,A (EuclideanSpace.single j 1)⟫_ℝ = _
  rw [he]
  fin_cases j
  · change ⟪V * (Complex.I * ((a 0 : ℂ)*σ₀ + (a 1 : ℂ)*σ₁)),
      A (EuclideanSpace.single 0 1)⟫_ℝ = (w r * deriv w r / r) * (-a 1)
    rw [h₀,inner_mul_mul,hV,inner_complex_eq]
    simp only [σ₀,σ₁,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    field_simp
    linear_combination -(a 1 * w r * r * deriv w r) * htrig
  · change ⟪V * (Complex.I * ((a 0 : ℂ)*σ₀ + (a 1 : ℂ)*σ₁)),
      A (EuclideanSpace.single 1 1)⟫_ℝ = (w r * deriv w r / r) * a 0
    rw [h₁,inner_mul_mul,hV,inner_complex_eq]
    simp only [σ₀,σ₁,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    field_simp
    linear_combination (a 0 * w r * r * deriv w r) * htrig

/-- Pair the radial curvature term with the two translations on a positive
polar ray. -/
theorem curvature_translation_pairing_polar {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {r : ℝ} (hr : 0 < r) (θ d : ℝ) (j : Fin 2) :
    ⟪-(d : ℂ) * Complex.exp (θ * Complex.I),
      fderiv ℝ (vortex w) (EuclideanSpace.polar r θ) (EuclideanSpace.single j 1)⟫_ℝ =
      -d * deriv w r * (!₂[Real.cos θ,Real.sin θ] : ℝ²) j := by
  let y := EuclideanSpace.polar r θ
  let E := Complex.exp (θ * Complex.I)
  let A := fderiv ℝ (vortex w) y
  have H := (profile_bridge w).mp hw
  have hw₀ := (H.pos hr).ne'
  have he : ‖E‖ = 1 := by simp [E,Complex.norm_exp,Complex.mul_re]
  have hW : vortex w y = (w r : ℂ)*E := GLSolvability.vortex_polar w hr θ
  have h₀ := H.fderiv_vortex_single_zero hr θ
  have h₁ := H.fderiv_vortex_single_one hr θ
  change ⟪-(d : ℂ)*E,A (EuclideanSpace.single j 1)⟫_ℝ = _
  fin_cases j
  · change ⟪-(d : ℂ)*E,A (EuclideanSpace.single 0 1)⟫_ℝ = -d * deriv w r * Real.cos θ
    change A (EuclideanSpace.single 0 1) = _ at h₀
    rw [← vortex_eq] at h₀
    rw [show EuclideanSpace.polar r θ = y from rfl,hW] at h₀
    rw [h₀]
    have hc (z : ℂ) : Complex.I * ((w r : ℂ)*E) * z = E * (Complex.I * (w r : ℂ) * z) := by ring
    rw [hc,mul_comm (-(d:ℂ)) E,inner_mul_mul,he,one_pow,one_mul,inner_complex_eq]
    simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.sub_re,Complex.sub_im]
    field_simp
    ring
  · change ⟪-(d : ℂ)*E,A (EuclideanSpace.single 1 1)⟫_ℝ = -d * deriv w r * Real.sin θ
    change A (EuclideanSpace.single 1 1) = _ at h₁
    rw [← vortex_eq] at h₁
    rw [show EuclideanSpace.polar r θ = y from rfl,hW] at h₁
    rw [h₁]
    have hc (z : ℂ) : Complex.I * ((w r : ℂ)*E) * z = E * (Complex.I * (w r : ℂ) * z) := by ring
    rw [hc,mul_comm (-(d:ℂ)) E,inner_mul_mul,he,one_pow,one_mul,inner_complex_eq]
    simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.sub_re,Complex.sub_im]
    field_simp
    ring

end GPFilament
