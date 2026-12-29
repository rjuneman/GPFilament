/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfilePolar
public import GPFilament.Inner.LeadingProfileCorrection

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

def tailPhase (r : ℝ) : ℝ := -(Real.log r)^2 / (2*r)

def tailAmplitude (r : ℝ) : ℝ := -Real.log r / (2*r)

def tailField (w : ℝ → ℝ) (k y : ℝ²) : ℂ :=
  (phaseCutoff y : ℂ) * (phaseMode w tailPhase (rotPlane k) y +
    Complex.I * phaseMode w tailAmplitude k y)

theorem tailPhase_smooth : ContDiffOn ℝ ∞ tailPhase (Ioi 0) :=
  ((Real.contDiffOn_log.mono (fun _ h ↦ ne_of_gt h)).pow 2).neg.div
    (contDiffOn_const.mul contDiffOn_id) (fun r hr ↦ mul_ne_zero (by norm_num) (ne_of_gt hr))

theorem tailAmplitude_smooth : ContDiffOn ℝ ∞ tailAmplitude (Ioi 0) :=
  (Real.contDiffOn_log.mono (fun _ h ↦ ne_of_gt h)).neg.div
    (contDiffOn_const.mul contDiffOn_id) (fun r hr ↦ mul_ne_zero (by norm_num) (ne_of_gt hr))

theorem tailField_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (k : ℝ²) : ContDiff ℝ ∞ (tailField w k) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · have H : ‖y‖ < 1 := by simp [hy]
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds H] with z hz
    simp [tailField, cutoff_zero hz.le]
  · have hM {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioi 0)) (a : ℝ²) :
        ContDiffAt ℝ ∞ (phaseMode w F a) y :=
      (contDiffAt_const.mul hw.contDiff_vortex.contDiffAt).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp y (radialPhase_smoothAt hF a hy))
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y cutoff_smooth.contDiffAt).mul
      ((hM tailPhase_smooth _).add (contDiffAt_const.mul (hM tailAmplitude_smooth _)))

theorem tailField_zero (w : ℝ → ℝ) (k : ℝ²) {y : ℝ²} (hy : ‖y‖ ≤ 1) :
    tailField w k y = 0 := by simp [tailField,cutoff_zero hy]

theorem tailField_even (w : ℝ → ℝ) (k y : ℝ²) : tailField w k (-y) = tailField w k y := by
  simp only [tailField, phaseMode, radialPhase, cutoff_even, vortex_eq, vortex_odd,
    inner_neg_right, norm_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
    mul_neg, neg_mul, neg_div, neg_neg]

def tailRemainder (w : ℝ → ℝ) (R : ℝ) (k : ℝ²) (y : ℝ²) : ℂ :=
  GLSolvability.linearizedOp w (tailField w k) y + leadingSource w R k 0 y

theorem tailRemainder_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k : ℝ²) :
    ContDiff ℝ ∞ (tailRemainder w R k) := by
  have H := (source_smooth hw R).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun y : ℝ² ↦ ((k,(0:ℝ²)),y)))
  exact (op_smooth hw (tailField_smooth hw k)).add H

/-- Radial coefficient left after the explicit first-harmonic phase is removed. -/
def remainderPhase (w : ℝ → ℝ) (c r : ℝ) : ℝ :=
  -(2+c)/r^3 + ((r^3)⁻¹ - deriv w r / w r)*(Real.log r+1+c) +
    (deriv w r / w r)*(Real.log r^2 - 2*Real.log r)/r^2

/-- Radial coefficient left after the explicit first-harmonic amplitude is removed. -/
def remainderAmplitude (w : ℝ → ℝ) (c r : ℝ) : ℝ :=
  -c/r + (1 - (Real.log r)^2)/r^3 + (deriv w r / w r)*(Real.log r - 1)/r^2 -
    (1-(w r)^2)*Real.log r/r + deriv w r / w r

end LeadingProfile
end GPFilament
