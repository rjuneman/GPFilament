/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.GreenEstimate
public import GPFilament.Planar.ModeGrowth

/-! # The modes from two on (M3) -/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology InnerProductSpace Interval

noncomputable section

namespace GPFilament

open GLSolvability PlanarIntegral

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The coefficient of the regular algebraically growing solution, measured
against its decaying partner with reference radius one. -/
def growthCoeff (w : ℝ → ℝ) (z₀ f : ℝ → ℝ²) : ℝ :=
  ∫ s in Ioi (1 : ℝ), w s ^ 2 * s * ⟪f s, z₀ s⟫_ℝ

/-- M3. The estimate for a fixed higher mode, with the regular algebraically
growing solution removed when its exponent is at most \(p\). -/
theorem higher_green {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : GLSolvability.IsHighModeBasis w k z z')
    (hs : GLSolvability.IsSymplecticBasis w z z' 1) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ p) :
    ∃ C : ℝ, ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, IsModeSource p q A f → IsRegularMode w k 1 f u u' →
      ∀ r, 0 < r →
      |(u r - (if (k : ℝ) ≤ p then growthCoeff w (z 0) f else 0) • z 1 r) 0| ≤
        C * A * ((1 + r) ^ p * (1 + Real.log (1 + r))) ∧
      |(u r - (if (k : ℝ) ≤ p then growthCoeff w (z 0) f else 0) • z 1 r) 1| ≤
        C * A * ((1 + r) ^ max q (p - 2) * (1 + Real.log (1 + r))) := by
  have hk₁ : k ≠ 1 := by omega
  have hzc : ∀ i, ContinuousOn (z i) (Ioi 0) :=
    fun i r hr => (hz.1 i r hr).1.continuousAt.continuousWithinAt
  obtain ⟨C, _, hC⟩ := exists_mode_green_bound hw (show 1 ≤ k by omega) hzc (highMode_envelopes hk hz) hp hq
  refine ⟨C, fun {f u u' A} hf hu r hr => ?_⟩
  let G := fun i => modeIntegrand w f (z i)
  let a := highModeCoeff w z f
  let U := variationOfParameters z a
  let U' := variationOfParameters z' a
  have hU : IsRegularMode w k 1 f U U' := highModeGreen_isRegular hw hk hz hs hf
  have hd : IsModeSolution w k 1 (Ioi 0) 0 (u - U) (u' - U') := by
    simpa only [sub_self] using hu.solution.sub hU.solution
  have h₀ : (u - U) =O[𝓝[>] 0] fun r => r⁻¹ := hu.origin.sub hU.origin
  have hInf : (u - U) =O[atTop] fun r => r := hu.infinity.sub hU.infinity
  have hh := (highMode_kernel_linear hw hk hz hs hd h₀ hInf) (show r ∈ Ioi (0 : ℝ) from hr)
  have he : u r = U r := sub_eq_zero.mp hh
  have hC' := hC hf (fun hk _ => (hk₁ hk).elim)
  let b := if (k : ℝ) ≤ p then growthCoeff w (z 0) f else 0
  have hUe : U r - b • z 1 r = variationOfParameters z (modePrimitive k p G) r := by
    have htail s (hs : 0 < s) : IntegrableOn (G 0) (Ioi s) :=
      integrableOn_tail_of_support (modeIntegrand_continuousOn hw hf.continuousOn (hzc 0))
        (modeIntegrand_support hf) hs
    have ha₀ : a 0 r + b = modePrimitive k p G 0 r := by
      simp only [a, highModeCoeff, Fin.isValue, true_or, modePrimitive, ite_eq_right hk₁]
      change -(∫ s in Ioi r, G 0 s) + b = _
      by_cases h : (k : ℝ) ≤ p
      · rw [ite_eq_left h]
        change -(∫ s in Ioi r, G 0 s) + (if (k : ℝ) ≤ p then ∫ s in Ioi (1 : ℝ), G 0 s else 0) = _
        rw [ite_eq_left h]
        calc
          _ = (∫ s in Ioi (1 : ℝ), G 0 s) - ∫ s in Ioi r, G 0 s := by ring
          _ = _ := intervalIntegral.integral_Ioi_sub_Ioi' (htail 1 one_pos) (htail r hr)
      · simp [b, ite_eq_right h]
    have ha₁ : a 1 r = modePrimitive k p G 1 r := by
      simp [a, highModeCoeff, modePrimitive, G, modeIntegrand, intervalIntegral.integral_of_le hr.le]
    have ha₂ : a 2 r = modePrimitive k p G 2 r := by
      simp [a, highModeCoeff, modePrimitive, G, modeIntegrand, intervalIntegral.integral_of_le hr.le]
    have ha₃ : a 3 r = modePrimitive k p G 3 r := by
      simp [a, highModeCoeff, modePrimitive, G, modeIntegrand]
    simp only [U, variationOfParameters, ← ha₀, ← ha₁, ← ha₂, ← ha₃, add_smul]
    abel
  change |(u r - b • z 1 r) 0| ≤ _ ∧ |(u r - b • z 1 r) 1| ≤ _
  rw [he, hUe]
  exact hC' r hr

end GPFilament
