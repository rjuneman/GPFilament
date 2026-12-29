/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualPullback

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix Topology Laplacian

namespace GPFilament.WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def difference (ε T : ℝ) (U : ℝ³ → ℝ → ℂ) (a H₁ H₂ : ℝ³ → ℝ → ℝ)
    (x : ℝ³) (t : ℝ) (μ : ℂ) : ℂ :=
  let b := outerAmplitude ε T H₂ a
  gpResidual ε T (outerCorrection U a b) x t / Complex.exp (μ + Complex.I * a x t - b x t)
    - (gpResidual ε T U x t - Complex.I * U x t * (H₁ x t + Complex.I * H₂ x t)) / Complex.exp μ

theorem normalized_identity {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {U : ℝ³ → ℝ → ℂ} {a H₁ H₂ : ℝ³ → ℝ → ℝ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ ∞ (uncurry H₂) (univ ×ˢ Icc 0 T))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hwave : -fastDeriv ε T (fastDeriv ε T a) x t + (Δ (a · t)) x =
      fastDeriv ε T H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ
        - H₁ x t / ε^2)
    {μ h : ℂ} (hfactor : U x t = Complex.exp μ * h) :
    let b := outerAmplitude ε T H₂ a
    let R₁ : ℝ := ε^2 * ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ
      - 2*ε^2*⟪gradient (a · t) x,gradient (b · t) x⟫_ℝ
    let R₂ : ℝ := -2 * (‖U x t‖^2-1) * b x t + ε^2 * (Δ (b · t)) x
      + ε^2 * (‖gradient (a · t) x‖^2 - ‖gradient (b · t) x‖^2)
      - ‖U x t‖^2 * (1-Real.exp (-2*b x t)-2*b x t)
    difference ε T U a H₁ H₂ x t μ =
      2 * (ε:ℂ)^2 * (∑ j : Fin 3, fderiv ℝ (U · t) x (EuclideanSpace.single j 1) *
        (Complex.I * (gradient (a · t) x j : ℂ) - (gradient (b · t) x j : ℂ))) / Complex.exp μ +
      Complex.I * h * ((R₁ : ℂ)+Complex.I * (R₂ : ℂ)) := by
  dsimp only
  unfold difference
  dsimp only
  rw [outer_identity hε hT hU hH ha ht hwave]
  dsimp only
  rw [show μ + Complex.I * (a x t : ℂ) - (outerAmplitude ε T H₂ a x t : ℂ) =
    μ + (Complex.I * (a x t : ℂ) - (outerAmplitude ε T H₂ a x t : ℂ)) by ring,
    Complex.exp_add,outerCorrection]
  rw [hfactor]
  push_cast
  field_simp [Complex.exp_ne_zero]
  ring

theorem normalized_identity_outer {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T)
    {U : ℝ³ → ℝ → ℂ} {a H₁ H₂ : ℝ³ → ℝ → ℝ}
    (hU : ContDiffOn ℝ ∞ (uncurry U) (univ ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ ∞ (uncurry H₂) (univ ×ˢ Icc 0 T))
    (ha : ContDiffOn ℝ ∞ (uncurry a) (univ ×ˢ Icc 0 T))
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hwave : -fastDeriv ε T (fastDeriv ε T a) x t + (Δ (a · t)) x =
      fastDeriv ε T H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ
        - H₁ x t / ε^2)
    {μ h : ℂ} (h0 : h ≠ 0) (hfactor : U x t = Complex.exp μ * h) :
    let b := outerAmplitude ε T H₂ a
    let v := phaseGradient (U · t) x
    let p := amplitudeGradient (U · t) x
    let q := ‖U x t‖^2
    let T₁ : ℝ := 2 * ε^2 * ⟪p,gradient (a · t) x⟫_ℝ
      - √2 * ε^3 * ⟪v,gradient (fastDeriv ε T a · t) x⟫_ℝ - 2*ε^2*⟪gradient (a · t) x,gradient (b · t) x⟫_ℝ
    let T₂ : ℝ := -2 * (q-1) * b x t + ε^2 * (Δ (b · t)) x + 2*ε^2*⟪p,gradient (b · t) x⟫_ℝ
      + 2*ε^2*⟪v,gradient (a · t) x⟫_ℝ + ε^2 * (‖gradient (a · t) x‖^2 - ‖gradient (b · t) x‖^2)
      - q * (1-Real.exp (-2*b x t)-2*b x t)
    difference ε T U a H₁ H₂ x t μ = Complex.I*h*((T₁:ℂ)+Complex.I*(T₂:ℂ)) := by
  have hU₀ : U x t ≠ 0 := hfactor ▸ mul_ne_zero (Complex.exp_ne_zero _) h0
  dsimp only
  unfold difference
  dsimp only
  rw [outer_identity_of_ne_zero hε hT hU hH ha ht hU₀ hwave]
  rw [show μ + Complex.I * (a x t : ℂ) - (outerAmplitude ε T H₂ a x t : ℂ) =
    μ + (Complex.I * (a x t : ℂ) - (outerAmplitude ε T H₂ a x t : ℂ)) by ring,
    Complex.exp_add,outerCorrection]
  rw [hfactor]
  push_cast
  field_simp [Complex.exp_ne_zero]
  ring

end GPFilament.WaveResidual
