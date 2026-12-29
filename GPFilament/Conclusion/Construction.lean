/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Limits
public import GPFilament.Conclusion.Contraction
public import GPFilament.Conclusion.Scaling
public import GPFilament.Geometry.Chart
public import GPFilament.Phase.Expansion

/-!
# What section 9 uses of the construction

The terminal approximation of Theorem 3 of the paper, its centre with a normal frame, the phase at the centre, and the properties of these objects which the proof
of the main theorems uses. The linear estimate of Theorem 4 about the approximation is a separate hypothesis.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The objects of Theorem 3 for one `ε`: the terminal approximation `U(x, t)`, its centre `Γ(s, t)` with the normal frame `(e₁, e₂)`, and the phase `β(s, t)`
at the centre. -/
structure TerminalStage where
  U : ℝ³ → ℝ → ℂ
  Γ : ℝ → ℝ → ℝ³
  e₁ : ℝ → ℝ → ℝ³
  e₂ : ℝ → ℝ → ℝ³
  β : ℝ → ℝ → ℝ

/-- The approximation in the normal plane at `Γ(s, t)`, in the variables of the core and without the phase at the centre. -/
def TerminalStage.profile (D : TerminalStage) (ε s t : ℝ) (y : ℝ²) : ℂ :=
  Complex.exp (-(Complex.I * D.β s t)) * D.U (tubePoint (D.Γ · t) (D.e₁ · t) (D.e₂ · t) s (ε • y)) t

/-- The properties of the terminal approximation at one `ε`, of regularity `N` and accuracy `M`. The number `B` bounds the geometry, `G` the quantities that may
grow like a power of `|log ε|`. The first condition and `finite_energy` are qualitative. -/
structure IsTerminalStage (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (N : ℕ) (M B G ε : ℝ) (D : TerminalStage) : Prop where
  bounded : IsSlabBounded T D.U
  residual : IsSlabSobolev T (gpResidual ε T D.U)
  residual_le : ∀ t ∈ Icc 0 T, hNorm N (gpResidual ε T D.U · t) ≤ G * ε ^ M
  field_le : ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ k (D.U · t) x‖ ≤ G / ε ^ k
  finite_energy : ∀ t ∈ Icc 0 T, MemLp (fderiv ℝ (D.U · t)) 2 ∧ MemLp (fun x ↦ 1 - ‖D.U x t‖ ^ 2) 2
  embedded : IsEmbeddedFamily L T D.Γ
  frame : IsOrientedNormalFrame L T D.Γ D.e₁ D.e₂
  phase : ContDiffOn ℝ ∞ (Function.uncurry D.β) (univ ×ˢ Icc 0 T) ∧ ∀ t ∈ Icc 0 T, Function.Periodic (D.β · t) L
  curve_le : ∀ t ∈ Icc 0 T, ∀ s, ‖D.Γ s t - γ₀ s t‖ ≤ B / |Real.log ε| ∧ ‖deriv (D.Γ · t) s - deriv (γ₀ · t) s‖ ≤ B / |Real.log ε|
  jets_le : ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (D.Γ · t) s‖ ≤ B ∧ ‖iteratedDeriv k (D.e₁ · t) s‖ ≤ B ∧ ‖iteratedDeriv k (D.e₂ · t) s‖ ≤ B
  phase_le : ∀ k ≤ N, 1 ≤ k → ∀ t ∈ Icc 0 T, ∀ s, |iteratedDeriv k (D.β · t) s| ≤ G
  centred : ∀ t ∈ Icc 0 T, ∀ s, D.U (D.Γ s t) t = 0
  profile_le : ∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ < 1 → ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦ D.profile ε z.1 t z.2) (s, y)‖ ≤ B

/-- The terminal approximations for all small `ε`, with constants that do not depend on `ε`: near the centre they have the profile of the vortex, they vanish only
at the centre, and away from it their modulus is nearly one and their phase gradient is nearly the Biot–Savart field of the centre. -/
structure IsConstruction (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (w : ℝ → ℝ) (N : ℕ) (M B : ℝ) (P : ℕ) (ε₀ : ℝ) (D : ℝ → TerminalStage) : Prop where
  stage : ∀ ε ∈ Ioo 0 ε₀, IsTerminalStage L T γ₀ N M B (B * |Real.log ε| ^ P) ε (D ε)
  core : ∀ R > 0, ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ ≤ R →
    ‖(D ε).profile ε s t y - vortex w y‖ + ‖fderiv ℝ ((D ε).profile ε s t) y - fderiv ℝ (vortex w) y‖ < η
  modulus : ∀ r > 0, ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, ε * r ≤ Metric.infDist x (range ((D ε).Γ · t)) → c ≤ ‖(D ε).U x t‖
  exterior : ∀ r > 0, ∀ ϱ, ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, r ≤ Metric.infDist x (range ((D ε).Γ · t)) → ‖x‖ ≤ ϱ →
    |‖(D ε).U x t‖ - 1| + ‖fderiv ℝ ((D ε).U · t) x -
      (Complex.I * (D ε).U x t) • Complex.ofRealCLM.comp (innerSL ℝ (loopBiotSavart L ((D ε).Γ · t) x))‖ < η

/-- The `H¹` estimate of Theorem 4 for the linear equation about the rescaled approximation. The number `Λ` does not depend on the orders `N`, `M`. -/
def HasStageLinearBound (T Λ B : ℝ) (ε₀ : ℝ) (D : ℝ → TerminalStage) : Prop := ∀ ε ∈ Ioo 0 ε₀,
  HasLinearBound (ε ^ 2 * |Real.log ε|) T (fun X t ↦ 1 - 2 * ‖(D ε).U (ε • X) t‖ ^ 2) (fun X t ↦ -(D ε).U (ε • X) t ^ 2) 1 (B * ε ^ (-(4 + Λ * T)))

end GPFilament

end
