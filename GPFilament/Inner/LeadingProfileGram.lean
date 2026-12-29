/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileLinear
public import GLSolvability.Proof.Setup.PartialVortex

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

def translation (w : ℝ → ℝ) (i : Fin 2) (y : ℝ²) : ℂ :=
  fderiv ℝ (vortex w) y (EuclideanSpace.single i 1)

theorem translation_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (i : Fin 2) :
    ContDiff ℝ ∞ (translation w i) :=
  (hw.contDiff_vortex.fderiv_right (by simp)).clm_apply contDiff_const

theorem integral_polar {f : ℝ² → ℝ} (hf : Integrable f) :
    (∫ y, f y) = ∫ r in Ioi (0:ℝ), ∫ θ in -π..π, r * f (EuclideanSpace.polar r θ) := by
  let F (p : ℝ × ℝ) := p.1 * f (EuclideanSpace.polar p.1 p.2)
  have HI : IntegrableOn F (Ioi (0:ℝ) ×ˢ Ioo (-π) π) :=
    (EuclideanSpace.integrableOn_comp_polar_iff f).mpr hf
  rw [← EuclideanSpace.integral_comp_polar f]
  change ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, F p = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict, integral_prod F]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    change (∫ θ in Ioo (-π) π, F (r,θ)) = ∫ θ in -π..π, r * f (EuclideanSpace.polar r θ)
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
  · rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict] at HI
    exact HI

def gram (w : ℝ → ℝ) (i j : Fin 2) (y : ℝ²) : ℝ :=
  dualCutoff y * ⟪translation w i y,translation w j y⟫_ℝ

theorem gram_continuous {w : ℝ → ℝ} (hw : IsVortexProfile w) (i j : Fin 2) :
    Continuous (gram w i j) :=
  dual_smooth.continuous.mul ((translation_smooth hw i).continuous.inner (translation_smooth hw j).continuous)

theorem gram_compact (w : ℝ → ℝ) (i j : Fin 2) : HasCompactSupport (gram w i j) := by
  apply dual_support.mono
  intro y hy
  exact fun h ↦ hy (by simp [gram,h])

theorem gram_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) (i j : Fin 2) :
    Integrable (gram w i j) :=
  (gram_continuous hw i j).integrable_of_hasCompactSupport (gram_compact w i j)

theorem gram_diag (w : ℝ → ℝ) (j : Fin 2) (y : ℝ²) :
    gram w j j y = dualCutoff y * ‖translation w j y‖^2 := by rw [gram, real_inner_self_eq_norm_sq]

theorem gram_mass_pos {w : ℝ → ℝ} (hw : IsVortexProfile w) : 0 < dualMass w := by
  change 0 < ∫ y, dualCutoff y * ‖translation w 0 y‖^2
  simp_rw [← gram_diag]
  let y := EuclideanSpace.polar (1/2) (π/2)
  apply (gram_continuous hw 0 0).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := y) (gram_compact w 0 0)
  · intro y
    rw [gram_diag]
    exact mul_nonneg (dual_nonneg y) (sq_nonneg _)
  · intro he
    have hy : ‖y‖ = 1/2 := EuclideanSpace.norm_polar_of_pos (by norm_num) _
    have hc : dualCutoff y = 1 := by rw [dualCutoff, cutoff_zero (by rw [hy]; norm_num), sub_zero]
    have h := he
    rw [gram_diag, hc, one_mul] at h
    have hz : translation w 0 y = 0 := by
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (by exact h))
    have hD := hw.toGL.fderiv_vortex_single_zero (by norm_num : 0 < (1/2:ℝ)) (π/2)
    change translation w 0 y = _ at hD
    rw [hz, Real.sin_pi_div_two, Real.cos_pi_div_two] at hD
    have hW := GLSolvability.vortex_polar w (by norm_num : 0 < (1/2:ℝ)) (π/2)
    change vortex w y = _ at hW
    change 0 = Complex.I * vortex w y * _ at hD
    rw [hW] at hD
    have hne : (w (1/2) : ℂ) ≠ 0 := by exact_mod_cast (hw.pos (by norm_num : 0 < (1/2:ℝ))).ne'
    have hprod := mul_ne_zero (mul_ne_zero Complex.I_ne_zero
      (mul_ne_zero hne (Complex.exp_ne_zero ((π/2 : ℝ) * Complex.I)))) (by norm_num : (-2:ℂ) ≠ 0)
    apply hprod
    simpa using hD.symm

private theorem mul_inner (c a b : ℂ) : ⟪c*a,c*b⟫_ℝ = ‖c‖^2 * (a.re*b.re+a.im*b.im) := by
  rw [Complex.inner, map_mul]
  have H : c*b*(starRingEnd ℂ c * starRingEnd ℂ a) =
      (c*starRingEnd ℂ c)*(b*starRingEnd ℂ a) := by ring
  rw [H,Complex.mul_conj,Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem translations_polar {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) (i j : Fin 2) :
    let a := (w r / r)^2
    let b := deriv w r ^ 2
    let er : ℝ² := !₂[Real.cos θ,Real.sin θ]
    let et := rotPlane er
    ⟪translation w i (EuclideanSpace.polar r θ),translation w j (EuclideanSpace.polar r θ)⟫_ℝ =
      a * et i * et j + b * er i * er j := by
  let y := EuclideanSpace.polar r θ
  have hn := EuclideanSpace.norm_polar_of_pos hr θ
  have h0 := hw.toGL.fderiv_vortex_single_zero hr θ
  have h1 := hw.toGL.fderiv_vortex_single_one hr θ
  change translation w 0 y = _ at h0
  change translation w 1 y = _ at h1
  have hq : ‖Complex.I * GLSolvability.vortex w (EuclideanSpace.polar r θ)‖ = w r := by
    change ‖Complex.I * vortex w y‖ = w r
    rw [norm_mul,Complex.norm_I,one_mul,hw.norm_vortex,hn]
  dsimp only
  change ⟪translation w i y,translation w j y⟫_ℝ = _
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, h0, h1, mul_inner, hq, rotPlane,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,zero_mul,one_mul,sub_zero,zero_add,PiLp.toLp_apply,
      Matrix.cons_val_zero,Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    field_simp [(hw.pos hr).ne', hr.ne'] <;> ring

theorem gram_angle {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) (i j : Fin 2) :
    let a := (w r / r)^2
    let b := deriv w r ^ 2
    let er : ℝ² := !₂[Real.cos θ,Real.sin θ]
    let et := rotPlane er
    gram w i j (EuclideanSpace.polar r θ) =
      (1 - Real.smoothTransition ((r^2-1)/3)) * (a * et i * et j + b * er i * er j) := by
  rw [gram, translations_polar hw hr, dualCutoff, phaseCutoff, EuclideanSpace.norm_polar_of_pos hr]

private theorem angle_gram {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) (i j : Fin 2) :
    (∫ θ in -π..π, r * gram w i j (EuclideanSpace.polar r θ)) =
      if i = j then r * (1 - Real.smoothTransition ((r^2-1)/3)) * (π * ((w r / r)^2 + deriv w r ^ 2)) else 0 := by
  let E (θ : ℝ) : ℝ² := !₂[Real.cos θ,Real.sin θ]
  let J (θ : ℝ) := rotPlane (E θ)
  have he : Continuous E := by unfold E; fun_prop
  have hj : Continuous J := rot_smooth.continuous.comp he
  have hav (X : ℝ → ℝ²) (hx : X = E ∨ X = J) :
      (∫ θ in -π..π, X θ i * X θ j) = if i = j then π else 0 := by
    have hcos := projection_cos_average 1 0
    have hsin := projection_sin_average 0 1
    have hz := projection_cos_average 0 1
    rcases hx with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
      simp [E,J,rotPlane,mul_comm (Real.sin _)] at hcos hsin hz ⊢ <;> assumption
  have hF (X : ℝ → ℝ²) (hx : Continuous X) (c : ℝ) :
      IntervalIntegrable (fun θ ↦ c * (X θ i * X θ j)) volume (-π) π :=
    (continuous_const.mul (((EuclideanSpace.proj i).continuous.comp hx).mul
      ((EuclideanSpace.proj j).continuous.comp hx))).intervalIntegrable _ _
  conv_lhs =>
    congr
    ext θ
    rw [gram_angle hw hr]
    change r * ((1 - Real.smoothTransition ((r^2-1)/3)) *
      ((w r / r)^2 * J θ i * J θ j + deriv w r ^ 2 * E θ i * E θ j))
    rw [← mul_assoc, mul_assoc ((w r / r)^2), mul_assoc (deriv w r ^ 2)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hF J hj _) (hF E he _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hav J (Or.inr rfl), hav E (Or.inl rfl)]
  split <;> ring

theorem gram_integral {w : ℝ → ℝ} (hw : IsVortexProfile w) (i j : Fin 2) :
    (∫ y, gram w i j y) = if i = j then dualMass w else 0 := by
  have hd : dualMass w = ∫ y, gram w 0 0 y := by simp [dualMass,gram_diag,translation]
  rw [integral_polar (gram_integrable hw i j), hd, integral_polar (gram_integrable hw 0 0)]
  by_cases h : i = j
  · simp only [h, ↓reduceIte]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have H := angle_gram hw hr j j
    have H' := angle_gram hw hr 0 0
    simp at H H'
    simpa [intervalIntegral.integral_const_mul] using H.trans H'.symm
  · simp only [h, ↓reduceIte]
    trans ∫ r in Ioi (0:ℝ), (0:ℝ)
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simpa only [h, ↓reduceIte] using angle_gram hw hr i j
    · simp

end LeadingProfile
end GPFilament
