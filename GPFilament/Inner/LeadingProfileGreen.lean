/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileOrthogonal
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.GreenIdentity

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

theorem lap_smooth {f : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  have H : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 f) := hf.iteratedFDeriv_right (by simp)
  apply ContDiff.sum
  intro i _
  let A : (ℝ² [×2]→L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousMultilinearMap.apply ℝ _ _
    ![(stdOrthonormalBasis ℝ ℝ²) i,(stdOrthonormalBasis ℝ ℝ²) i]
  exact A.contDiff.comp H

theorem op_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {f : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (GLSolvability.linearizedOp w f) := by
  have H := hw.contDiff_vortex
  exact ((lap_smooth hf).add ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (H.norm_sq ℝ))).mul hf)).sub
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (H.inner ℝ hf))).mul H)

theorem op_congr {w : ℝ → ℝ} {f g : ℝ² → ℂ} {y : ℝ²} (h : f =ᶠ[𝓝 y] g) :
    GLSolvability.linearizedOp w f y = GLSolvability.linearizedOp w g y := by
  unfold GLSolvability.linearizedOp
  rw [h.self_of_nhds]
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, (h.iteratedFDeriv ℝ 2).self_of_nhds]

theorem op_support {w : ℝ → ℝ} {f : ℝ² → ℂ} :
    support (GLSolvability.linearizedOp w f) ⊆ tsupport f := by
  intro y hy
  by_contra hn
  have he : f =ᶠ[𝓝 y] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show y ∈ (tsupport f)ᶜ from hn)] with x hx
    exact notMem_support.mp (fun h ↦ hx (subset_tsupport _ h))
  apply hy
  rw [op_congr he]
  change GLSolvability.linearizedOp w (fun _ ↦ 0) y = 0
  simp [GLSolvability.linearizedOp,laplacian_const]

theorem op_compact {w : ℝ → ℝ} {f : ℝ² → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (GLSolvability.linearizedOp w f) :=
  HasCompactSupport.of_support_subset_isCompact hf op_support

theorem op_translation_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) (j : Fin 2) (y : ℝ²) :
    GLSolvability.linearizedOp w (translation w j) y = 0 := by
  fin_cases j
  · have H := linearizedOp_kernelField_eq_zero hw 0 0 1 y
    have he : kernelField w 0 ((0:ℝ) • EuclideanSpace.single 1 1 - (1:ℝ) • EuclideanSpace.single 0 1) =
        (-1:ℝ) • translation w 0 := by
      funext y
      simp [kernelField, translation, vortex_eq]
    rw [he,GLSolvability.linearizedOp_smul ((translation_smooth hw 0).contDiffAt.of_le (by simp))] at H
    simpa using H
  · have H := linearizedOp_kernelField_eq_zero hw 0 1 0 y
    have he : kernelField w 0 ((1:ℝ) • EuclideanSpace.single 1 1 - (0:ℝ) • EuclideanSpace.single 0 1) =
        translation w 1 := by
      funext y
      simp [kernelField, translation, vortex_eq]
    rwa [he] at H

private theorem inner_eq (u v : ℂ) : ⟪u,v⟫_ℝ = u.re * v.re + u.im * v.im := by
  rw [Complex.inner]
  simp [Complex.mul_re]
  ring

theorem op_compact_orthogonal {w : ℝ → ℝ} (hw : IsVortexProfile w) {f : ℝ² → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    GLSolvability.SatisfiesOrthogonality w (GLSolvability.linearizedOp w f) := by
  intro j
  let Z := translation w j
  have hZ := translation_smooth hw j
  have hΔ := lap_smooth hf
  have hΔZ := lap_smooth hZ
  let P (y : ℝ²) : ℝ :=
    (1 - ‖vortex w y‖^2) * ⟪f y,Z y⟫_ℝ -
      2 * ⟪vortex w y,f y⟫_ℝ * ⟪vortex w y,Z y⟫_ℝ
  have hPi : Integrable P := by
    have hc := hw.contDiff_vortex.continuous
    have hP : Continuous P := ((continuous_const.sub (hc.norm.pow 2)).mul
      (hf.continuous.inner hZ.continuous)).sub
      ((continuous_const.mul (hc.inner hf.continuous)).mul (hc.inner hZ.continuous))
    exact hP.integrable_of_hasCompactSupport (hfc.mono (fun y hy hz ↦ hy (by simp [P,hz])))
  have hop (y : ℝ²) :
      ⟪GLSolvability.linearizedOp w f y,Z y⟫_ℝ = ⟪Δ f y,Z y⟫_ℝ + P y := by
    unfold GLSolvability.linearizedOp P
    simp [Complex.mul_re,Complex.mul_im,vortex_eq]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hop' (y : ℝ²) :
      ⟪f y, GLSolvability.linearizedOp w Z y⟫_ℝ = ⟪f y, Δ Z y⟫_ℝ + P y := by
    unfold GLSolvability.linearizedOp P
    simp [Complex.mul_re,Complex.mul_im,vortex_eq]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hΔc : HasCompactSupport (Δ f) := by
    apply HasCompactSupport.of_support_subset_isCompact hfc
    intro y hy
    by_contra hn
    have he : f =ᶠ[𝓝 y] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show y ∈ (tsupport f)ᶜ from hn)] with x hx
      exact notMem_support.mp (fun h ↦ hx (subset_tsupport _ h))
    exact hy (by simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, (he.iteratedFDeriv ℝ 2).self_of_nhds])
  have hi : Integrable (fun y ↦ ⟪Δ f y,Z y⟫_ℝ) :=
    (hΔ.continuous.inner hZ.continuous).integrable_of_hasCompactSupport
      (hΔc.mono (fun y hy hz ↦ hy (by simp [hz])))
  have hi' : Integrable (fun y ↦ ⟪f y,Δ Z y⟫_ℝ) :=
    (hf.continuous.inner hΔZ.continuous).integrable_of_hasCompactSupport
      (hfc.mono (fun y hy hz ↦ hy (by simp [hz])))
  have green (A : ℂ →L[ℝ] ℝ) :
      (∫ y, A (Δ f y) * A (Z y)) = ∫ y, A (f y) * A (Δ Z y) := by
    have H := integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume) (U := (univ : Set ℝ²))
      isOpen_univ (u := A ∘ Z) (η := A ∘ f)
      (fun x _ ↦ (A.contDiff.comp hZ).contDiffAt.of_le (by simp))
      ((A.contDiff.comp hf).of_le (by simp))
      (hfc.mono (fun y hy hz ↦ hy (by simp [hz]))) (subset_univ _)
    have h₁ (y : ℝ²) := (hf.contDiffAt (x := y) |>.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).laplacian_CLM_comp_left (l := A)
    have h₂ (y : ℝ²) : Δ (A ∘ Z) y = A (Δ Z y) :=
      (hZ.contDiffAt (x := y) |>.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).laplacian_CLM_comp_left
    simp only [h₁,h₂,comp_apply] at H
    simpa only [mul_comm] using H
  have hgreen : (∫ y, ⟪Δ f y,Z y⟫_ℝ) = ∫ y, ⟪f y,Δ Z y⟫_ℝ := by
    have hI {g h : ℝ² → ℂ} (hg : Continuous g) (hh : Continuous h) (hg₀ : HasCompactSupport g)
        (A : ℂ →L[ℝ] ℝ) : Integrable (fun y ↦ A (g y) * A (h y)) :=
      ((A.continuous.comp hg).mul (A.continuous.comp hh)).integrable_of_hasCompactSupport
        (hg₀.mono (fun y hy hz ↦ hy (by simp [hz])))
    simp_rw [inner_eq]
    change (∫ y, Complex.reCLM (Δ f y) * Complex.reCLM (Z y) +
      Complex.imCLM (Δ f y) * Complex.imCLM (Z y)) =
      ∫ y, Complex.reCLM (f y) * Complex.reCLM (Δ Z y) +
        Complex.imCLM (f y) * Complex.imCLM (Δ Z y)
    rw [integral_add (hI hΔ.continuous hZ.continuous hΔc Complex.reCLM)
      (hI hΔ.continuous hZ.continuous hΔc Complex.imCLM),
      integral_add (hI hf.continuous hΔZ.continuous hfc Complex.reCLM)
      (hI hf.continuous hΔZ.continuous hfc Complex.imCLM)]
    exact congrArg₂ (· + ·) (green Complex.reCLM) (green Complex.imCLM)
  change Integrable (fun y ↦ ⟪GLSolvability.linearizedOp w f y,Z y⟫_ℝ) ∧
    (∫ y, ⟪GLSolvability.linearizedOp w f y,Z y⟫_ℝ) = 0
  simp_rw [hop]
  refine ⟨hi.add hPi,?_⟩
  rw [integral_add hi hPi, hgreen, ← integral_add hi' hPi]
  simp_rw [← hop', show ∀ y, GLSolvability.linearizedOp w Z y = 0 from op_translation_zero hw j, inner_zero_right]
  simp

end LeadingProfile
end GPFilament
