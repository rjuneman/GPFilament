/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileGram

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

def radialCutoff (r : ℝ) : ℝ := Real.smoothTransition ((r^2-1)/3)

def radialPhase (F : ℝ → ℝ) (a : ℝ²) (y : ℝ²) : ℝ :=
  F ‖y‖ * ⟪a,y⟫_ℝ / ‖y‖

def phaseMode (w F : ℝ → ℝ) (a : ℝ²) (y : ℝ²) : ℂ :=
  Complex.I * vortex w y * (radialPhase F a y : ℂ)

def er (θ : ℝ) : ℝ² := !₂[Real.cos θ,Real.sin θ]

def angularMode (a : ℝ²) (θ : ℝ) : ℝ := a 0 * Real.cos θ + a 1 * Real.sin θ

def angularMode' (a : ℝ²) (θ : ℝ) : ℝ := -(a 0 * Real.sin θ) + a 1 * Real.cos θ

theorem angularInner (a : ℝ²) (θ : ℝ) : ⟪a,er θ⟫_ℝ = angularMode a θ :=
  residual_inner_plane a (er θ)

theorem angularD (a : ℝ²) (θ : ℝ) : HasDerivAt (angularMode a) (angularMode' a θ) θ := by
  have H := ((Real.hasDerivAt_cos θ).const_mul (a 0)).add ((Real.hasDerivAt_sin θ).const_mul (a 1))
  change HasDerivAt (angularMode a) _ θ at H
  simpa only [angularMode',mul_neg] using H

theorem angularDD (a : ℝ²) (θ : ℝ) : HasDerivAt (angularMode' a) (-angularMode a θ) θ := by
  have H := (((Real.hasDerivAt_sin θ).const_mul (a 0)).neg).add ((Real.hasDerivAt_cos θ).const_mul (a 1))
  change HasDerivAt (angularMode' a) _ θ at H
  simpa only [angularMode,mul_neg,neg_add] using H

theorem radialPhase_polar (F : ℝ → ℝ) (a : ℝ²) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    radialPhase F a (EuclideanSpace.polar r θ) = F r * angularMode a θ := by
  have H : EuclideanSpace.polar r θ = r • er θ := by
    ext j
    fin_cases j <;> rfl
  rw [radialPhase,EuclideanSpace.norm_polar_of_pos hr,H,real_inner_smul_right,angularInner]
  field_simp [hr.ne']

theorem radialPhase_smoothAt {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0))
    (a : ℝ²) {y : ℝ²} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (radialPhase F a) y := by
  have hN : ContDiffAt ℝ ∞ (norm : ℝ² → ℝ) y := contDiffAt_norm ℝ hy
  exact (((hF.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hy))).comp y hN).mul
    (innerSL ℝ a).contDiff.contDiffAt).div hN (norm_ne_zero_iff.mpr hy)

theorem phaseMode_operator {w F : ℝ → ℝ} (hw : IsVortexProfile w)
    (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (a : ℝ²) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    let y := EuclideanSpace.polar r θ
    GLSolvability.linearizedOp w (phaseMode w F a) y = Complex.I * vortex w y *
      ((((deriv (deriv F) r + (r⁻¹ + 2 * deriv w r / w r) * deriv F r - (r^2)⁻¹ * F r) *
        angularMode a θ : ℝ) : ℂ) +
        Complex.I * ((2 * (r^2)⁻¹ * F r * angularMode' a θ : ℝ) : ℂ)) := by
  let y := EuclideanSpace.polar r θ
  have hy : y ≠ 0 := norm_ne_zero_iff.mp ((EuclideanSpace.norm_polar_of_pos hr θ).trans_ne hr.ne')
  let ψ (y : ℝ²) := (radialPhase F a y : ℂ)
  have hψ : ContDiffAt ℝ ∞ ψ y := Complex.ofRealCLM.contDiff.contDiffAt.comp y (radialPhase_smoothAt hF a hy)
  have hR : (fun r ↦ ψ (EuclideanSpace.polar r θ)) =ᶠ[𝓝 r] fun r ↦ (F r : ℂ) * (angularMode a θ : ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    simp [ψ,radialPhase_polar F a ht]
  have hR' : (deriv fun r ↦ ψ (EuclideanSpace.polar r θ)) =ᶠ[𝓝 r]
      fun r ↦ ((deriv F r : ℝ) : ℂ) * (angularMode a θ : ℂ) := by
    filter_upwards [hR.deriv, Ioi_mem_nhds hr] with t ht ht'
    rw [ht]
    exact (((hF.contDiffAt (Ioi_mem_nhds ht')).differentiableAt (by simp)).hasDerivAt.ofReal_comp.mul_const _).deriv
  have hRd := ((hF.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)
  have hθ : (fun θ ↦ ψ (EuclideanSpace.polar r θ)) = fun θ ↦ (F r : ℂ) * (angularMode a θ : ℂ) := by
    funext θ
    simp [ψ,radialPhase_polar F a hr]
  have hθ' : (deriv fun θ ↦ ψ (EuclideanSpace.polar r θ)) = fun θ ↦ (F r : ℂ) * (angularMode' a θ : ℂ) := by
    rw [hθ]
    funext θ
    exact ((angularD a θ).ofReal_comp.const_mul _).deriv
  change GLSolvability.linearizedOp w (fun z ↦ Complex.I * GLSolvability.vortex w z * ψ z) y =
    Complex.I * GLSolvability.vortex w y * _
  rw [GLSolvability.linearizedOp_iW_mul hw.toGL hy (hψ.of_le (by simp))]
  change _ * GLSolvability.reducedOp _ _ (fun y ↦ ψ y) (EuclideanSpace.polar r θ) = _
  rw [GLSolvability.reducedOp_polar _ _ hr (hψ.of_le (by simp)), hR'.deriv_eq,
    (hRd.hasDerivAt.ofReal_comp.mul_const _).deriv, hR'.self_of_nhds, hθ',
    ((angularDD a θ).ofReal_comp.const_mul _).deriv]
  simp [ψ]
  ring_nf
  simp

end LeadingProfile

end GPFilament
