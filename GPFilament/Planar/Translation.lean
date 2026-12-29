/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.GreenEstimate
public import GPFilament.Planar.ModeGrowth

/-! # Mode one (M2) -/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology InnerProductSpace Interval

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- M2. A mode-one solution is a translation plus a remainder of the stated
phase and amplitude orders. Vanishing of the translation moment permits
phase orders below one. -/
theorem translation_green {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ p) :
    ∃ C : ℝ, ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, IsModeSource p q A f → IsRegularMode w 1 1 f u u' →
      (1 ≤ p ∨ ∫ s in Ioi (0 : ℝ), w s ^ 2 * s * ⟪f s, GLSolvability.translationSol w s⟫_ℝ = 0) →
      ∃ c : ℝ, ∀ r, 0 < r →
        |(u r - c • GLSolvability.translationSol w r) 0| ≤ C * A * ((1 + r) ^ p * (1 + Real.log (1 + r))) ∧
        |(u r - c • GLSolvability.translationSol w r) 1| ≤
          C * A * ((1 + r) ^ max q (p - 2) * (1 + Real.log (1 + r))) := by
  obtain ⟨z, z', hz, hs⟩ := hw.toGL.exists_modeOne_symplecticBasis
  have hzc : ∀ i, ContinuousOn (z i) (Ioi 0) :=
    fun i r hr => (hz.1 i r hr).1.continuousAt.continuousWithinAt
  obtain ⟨C, _, hC⟩ := exists_mode_green_bound hw (le_refl 1) hzc (modeOne_envelopes hz) hp hq
  refine ⟨C, fun {f u u' A} hf hu hmom => ?_⟩
  let G := fun i => modeIntegrand w f (z i)
  let a := modeOneCoeff w z f
  let U := variationOfParameters z a
  let U' := variationOfParameters z' a
  have hU : IsRegularMode w 1 1 f U U' := modeOneGreen_isRegular hw hz hs hf
  have hd : IsModeSolution w 1 1 (Ioi 0) 0 (u - U) (u' - U') := by
    simpa only [sub_self] using hu.solution.sub hU.solution
  have h₀ : (u - U) =O[𝓝[>] 0] fun r => r⁻¹ := hu.origin.sub hU.origin
  have hInf : (u - U) =O[atTop] fun r => r := hu.infinity.sub hU.infinity
  obtain ⟨c, hc⟩ := modeOne_kernel_linear hw hz hs hd h₀ hInf
  have hC' := hC hf (fun _ hp₁ => by
    change ∫ s in Ioi (0 : ℝ), G 0 s = 0
    simpa only [G, modeIntegrand, hz.2.1] using hmom.resolve_left (not_le_of_gt hp₁))
  refine ⟨c, fun r hr => ?_⟩
  have hUa : u r - c • translationSol w r = U r := by
    have hh := hc (show r ∈ Ioi (0 : ℝ) from hr)
    change u r - U r = c • translationSol w r at hh
    rw [← hh, sub_sub_cancel]
  have hUe : U r = variationOfParameters z (modePrimitive 1 p G) r := by
    have he (i : Fin 4) : a i r = modePrimitive 1 p G i r := by
      fin_cases i <;>
        simp [a, modeOneCoeff, G, modeIntegrand, modePrimitive, intervalIntegral.integral_of_le hr.le]
    simp only [U, variationOfParameters, he]
  rw [hUa, hUe]
  exact hC' r hr

end GPFilament
