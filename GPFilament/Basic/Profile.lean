/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GLSolvability.Proof.Profile.Smooth
public import GLSolvability.Proof.Profile.Infinity
public import GLSolvability.Proof.Profile.TheoremV

/-!
# The degree-one profile and vortex (node D3)

`IsVortexProfile` and `vortex` are word for word those of `GPChallenge.lean`. They agree with the definitions of
GLSolvability, whose results are transferred here.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Laplacian Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The degree-one radial profile: `w` is continuous on `[0, ∞)`, `C²` on `(0, ∞)`,
and satisfies `w''(r) + (1/r) w'(r) - (1/r²) w(r) + (1 - w(r)²) w(r) = 0` for `r > 0`, `w(0) = 0`
and `w(r) → 1` as `r → ∞`. -/
structure IsVortexProfile (w : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn w (Ici 0)
  contDiffOn : ContDiffOn ℝ 2 w (Ioi 0)
  ode : ∀ r : ℝ, 0 < r →
    deriv (deriv w) r + (1 / r) * deriv w r - (1 / r ^ 2) * w r + (1 - w r ^ 2) * w r = 0
  apply_zero : w 0 = 0
  tendsto_atTop : Tendsto w atTop (𝓝 1)

open Classical in
/-- The degree-one vortex: `W(0) = 0` and `W(y) = w(|y|) (y₁ + i y₂) / |y|` for `y ≠ 0`. -/
def vortex (w : ℝ → ℝ) (y : ℝ²) : ℂ :=
  if y = 0 then 0
  else (w ‖y‖ : ℂ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) / (‖y‖ : ℂ)

/-! ## Results from GLSolvability -/

variable {w : ℝ → ℝ}

/-- The profile of `GPChallenge.lean` is the profile of GLSolvability. -/
theorem profile_bridge (w : ℝ → ℝ) : IsVortexProfile w ↔ GLSolvability.IsVortexProfile w :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- The vortex of `GPChallenge.lean` is the vortex of GLSolvability. -/
theorem vortex_eq (w : ℝ → ℝ) : vortex w = GLSolvability.vortex w := rfl

namespace IsVortexProfile

theorem toGL (hw : IsVortexProfile w) : GLSolvability.IsVortexProfile w := (profile_bridge w).1 hw

/-- The profile is positive on `(0, ∞)`. -/
theorem pos (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) : 0 < w r := hw.toGL.pos hr

/-- The profile is smaller than `1`. -/
theorem lt_one (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) : w r < 1 := hw.toGL.lt_one hr

/-- The profile is smooth on `(0, ∞)`. -/
theorem contDiffOn_infty (hw : IsVortexProfile w) : ContDiffOn ℝ ∞ w (Ioi 0) :=
  hw.toGL.contDiffOn_infty

/-- The vortex is smooth on `ℝ²`, also at the origin. -/
theorem contDiff_vortex (hw : IsVortexProfile w) : ContDiff ℝ ∞ (vortex w) :=
  hw.toGL.contDiff_vortex

/-- The vortex solves `ΔW + (1 - |W|²) W = 0`. -/
theorem laplacian_vortex (hw : IsVortexProfile w) (y : ℝ²) :
    (Δ (vortex w)) y + ((1 - ‖vortex w y‖ ^ 2 : ℝ) : ℂ) * vortex w y = 0 :=
  hw.toGL.laplacian_vortex y

/-- The modulus of the vortex is `w(|y|)`. -/
theorem norm_vortex (hw : IsVortexProfile w) (y : ℝ²) : ‖vortex w y‖ = w ‖y‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [vortex, hw.apply_zero]
  · exact hw.toGL.norm_vortex_eq hy

/-- The asymptotic form of the profile and its first two derivatives at infinity. -/
theorem exists_infinity_bounds (hw : IsVortexProfile w) :
    ∃ R C : ℝ, 0 < R ∧ ∀ r, R ≤ r →
      |w r - (1 - 1 / (2 * r ^ 2))| ≤ C / r ^ 4 ∧ |deriv w r - 1 / r ^ 3| ≤ C / r ^ 5 ∧
        |deriv (deriv w) r + 3 / r ^ 4| ≤ C / r ^ 6 := by
  obtain ⟨R, C, hR, h⟩ := hw.toGL.exists_infinity_bounds
  exact ⟨R, C, hR, fun r hr ↦ ⟨(h r hr).1, (h r hr).2.2.1, (h r hr).2.2.2⟩⟩

end IsVortexProfile

/-- The map `y ↦ y₁ + i y₂`. -/
def planeToComplex : ℝ² →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
    (ContinuousLinearMap.mul ℝ ℂ).flip Complex.I ∘L Complex.ofRealCLM.comp (EuclideanSpace.proj 1)

theorem planeToComplex_apply (y : ℝ²) :
    planeToComplex y = (y 0 : ℂ) + (y 1 : ℂ) * Complex.I := rfl

theorem norm_planeToComplex (y : ℝ²) : ‖planeToComplex y‖ = ‖y‖ := by
  rw [planeToComplex_apply, Complex.norm_add_mul_I, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The derivative of the vortex at the origin: `DW(0) y = α (y₁ + i y₂)`, where `α = w'(0) > 0`. -/
theorem IsVortexProfile.exists_hasFDerivAt_zero (hw : IsVortexProfile w) :
    ∃ α > 0, Tendsto (fun r ↦ w r / r) (𝓝[>] 0) (𝓝 α) ∧
      HasFDerivAt (vortex w) (α • planeToComplex) 0 := by
  obtain ⟨α, hα, hlim, -⟩ := hw.toGL.exists_origin_expansion
  refine ⟨α, hα, hlim, .of_isLittleO <| Asymptotics.isLittleO_iff.2 fun η hη ↦ ?_⟩
  obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhdsWithin_iff.1 (hlim (Metric.ball_mem_nhds α hη))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ²) hρ] with y hy
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 h0
  have hb : |w ‖y‖ / ‖y‖ - α| < η := by
    refine h ⟨?_, hy0⟩
    simpa using hy
  have e : vortex w y - vortex w 0 - (α • planeToComplex) (y - 0) =
      ((w ‖y‖ / ‖y‖ - α : ℝ) : ℂ) * planeToComplex y := by
    have e1 : (α • planeToComplex) (y - 0) = (α : ℂ) * planeToComplex y := by
      rw [sub_zero]
      exact Complex.real_smul
    rw [e1]
    simp only [vortex, ite_eq_right h0, ite_true, sub_zero, planeToComplex_apply]
    push_cast
    ring
  rw [e, norm_mul, norm_planeToComplex, Complex.norm_real, Real.norm_eq_abs, sub_zero]
  exact mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)

end GPFilament

end
