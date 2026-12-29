/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Disc
public import GPFilament.Basic.ProfileInfinity
public import GPFilament.Linear.Radial

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament

open EuclideanSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The quotient `ψ = z/(i W)`. -/
def planarQuotient (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : ℂ := z y / (Complex.I * GLSolvability.vortex w y)

/-- The density of the planar form in phase and amplitude: `w² (|∇ψ|² - 4 (∇θ·∇ψ₁) ψ₂ + 2 w² ψ₂²)`. -/
def planarPhaseDensity (w : ℝ → ℝ) (ψ : ℝ² → ℂ) (y : ℝ²) : ℝ :=
  w ‖y‖ ^ 2 * (planarGradSq ψ y - 4 * ((fderiv ℝ ψ y !₂[-y 1, y 0]).re / ‖y‖ ^ 2) * (ψ y).im + 2 * w ‖y‖ ^ 2 * (ψ y).im ^ 2)

/-- The energy of a planar field: that of its zero phase, and the norm of `𝓗_W` of the rest. -/
def splitEnergy (w : ℝ → ℝ) (R : ℝ) (z : ℝ² → ℂ) : ℝ :=
  (∫ r in (0 : ℝ)..R, (w r * deriv (zeroPhase w z) r) ^ 2 * r) + ∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y

namespace DiscPhase

open DiscCoercivity

theorem quotient_smoothAt {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    {y : ℝ²} (hy : y ≠ 0) (hz : ContDiffAt ℝ 1 z y) :
    ContDiffAt ℝ 1 (planarQuotient w z) y := by
  have H : ContDiffAt ℝ 1 (fun x ↦ Complex.I * GLSolvability.vortex w x) y :=
    contDiffAt_const.mul (hw.toGL.contDiff_vortex.contDiffAt.of_le (by simp))
  have hI : ContDiffAt ℝ 1 (fun x ↦ (Complex.I * GLSolvability.vortex w x)⁻¹) y :=
    H.inv (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy))
  unfold planarQuotient
  simp_rw [div_eq_mul_inv]
  exact hz.mul hI

theorem quotient_slice {w : ℝ → ℝ} (_hw : IsVortexProfile w) (z : ℝ² → ℂ) {r : ℝ} (hr : 0 < r)
    (t : ℝ) : planarQuotient w z (polar r t) = slice z (r,t) / (w r : ℂ) := by
  have H := gauge_phase (w := w) hr t
  change gauge t * (Complex.I * GLSolvability.vortex w (polar r t)) = _ at H
  unfold planarQuotient
  rw [← H, slice, mul_div_mul_left _ _ (by
    intro h
    simpa [h] using gauge_norm t)]

theorem quotient_without {w : ℝ → ℝ} (hw : IsVortexProfile w) (z : ℝ² → ℂ)
    {y : ℝ²} (hy : y ≠ 0) :
    planarQuotient w z y = (zeroPhase w z ‖y‖ : ℂ) + planarQuotient w (withoutZeroPhase w z) y := by
  have h := mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy)
  simp only [planarQuotient,withoutZeroPhase,phaseField,Complex.real_smul,sub_div,
    mul_div_cancel_right₀ _ h]
  ring

theorem zeroPhase_smoothAt {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {r : ℝ} (hr : 0 < r) : ContDiffAt ℝ 1 (zeroPhase w z) r := by
  apply ContDiffAt.congr_of_eventuallyEq
    ((meanPhase_smooth (slice_smooth hz)).contDiffAt.div
      ((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hr)).of_le (by simp)) (hw.pos hr).ne')
  filter_upwards [Ioi_mem_nhds hr] with s hs using zeroPhase_eq hw hz.continuous hs

theorem without_smoothAt {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {y : ℝ²} (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (withoutZeroPhase w z) y :=
  hz.contDiffAt.sub (((zeroPhase_smoothAt hw hz (norm_pos_iff.mpr hy)).comp y (contDiffAt_norm ℝ hy)).smul
    (contDiffAt_const.mul (hw.toGL.contDiff_vortex.contDiffAt.of_le (by simp))))

theorem splitEnergy_nonneg (w : ℝ → ℝ) (z : ℝ² → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ splitEnergy w R z := by
  unfold splitEnergy
  apply add_nonneg
  · exact intervalIntegral.integral_nonneg hR (fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1)
  · apply integral_nonneg
    intro y
    unfold planarEnergyDensity planarGradSq
    positivity

theorem splitEnergy_agree {w : ℝ → ℝ} {R : ℝ} {z Z : ℝ² → ℂ}
    (hR : 0 < R) (h : EqOn Z z (closedBall 0 R)) :
    splitEnergy w R Z = splitEnergy w R z := by
  obtain ⟨_,_,hE,hP⟩ := forms_agree (w := w) (χ := fun _ ↦ 0) hR h
  exact congrArg₂ (· + ·) hP hE

end DiscPhase
end GPFilament
