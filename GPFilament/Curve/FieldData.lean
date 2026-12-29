/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Loop
public import GPFilament.Curve.Chart
public import GPFilament.Curve.FinitePart

/-! # Backgrounds, state jets, and the reduced curve field -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

/-- The geometry of the background at one time: a unit-speed loop with its frame, and the time derivatives of the point and the frame. -/
structure Background where
  c : ℝ → ℝ³
  e₁ : ℝ → ℝ³
  e₂ : ℝ → ℝ³
  c' : ℝ → ℝ³
  e₁' : ℝ → ℝ³
  e₂' : ℝ → ℝ³

namespace Background

/-- The background is smooth and periodic, and its frame has constant connection. -/
structure IsSmooth (L 𝔞 : ℝ) (b : Background) : Prop where
  loop : IsFramedLoop L 1 𝔞 b.c b.e₁ b.e₂
  c' : IsSmoothPeriodic L b.c'
  e₁' : IsSmoothPeriodic L b.e₁'
  e₂' : IsSmoothPeriodic L b.e₂'

/-- The curve `γ⁰ + f₃ 𝐭⁰ + f₁ 𝐞₁⁰ + f₂ 𝐞₂⁰`. -/
def graph (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (s : ℝ) : ℝ³ := b.c s + g s • deriv b.c s + f s 0 • b.e₁ s + f s 1 • b.e₂ s

/-- The velocity of this curve when the graph is fixed and the background moves. -/
def drift (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (s : ℝ) : ℝ³ :=
  b.c' s + g s • deriv b.c' s + f s 0 • b.e₁' s + f s 1 • b.e₂' s

/-- The tangential component `g` and the speed `lam` that belong to the graph `f` and the mean `β`: the solution of C1. -/
structure IsChart (L ρ₁ : ℝ) (b : Background) (f : ℝ → ℝ²) (β : ℝ) (g : ℝ → ℝ) (lam : ℝ) : Prop where
  graph_smooth : ContDiff ℝ ∞ f ∧ Periodic f L
  smooth : IsSmoothPeriodic L g
  mean : circleMean L g = β
  small : (∀ s, |g s| ≤ ρ₁) ∧ |lam - 1| ≤ ρ₁
  speed : ∀ s, ‖deriv (b.graph f g) s‖ = lam

end Background

/-- The normal velocity of a loop of constant speed: `(1 + δ (log ℓ + 𝔠)) 𝐭 × K + δ Π𝒩`, with `δ = 1/|log ε|`. -/
def loopVelocity (L δ 𝔠 lam : ℝ) (Γ : ℝ → ℝ³) (s : ℝ) : ℝ³ :=
  ((1 + δ * (Real.log (L * lam) + 𝔠)) * (lam ^ 3)⁻¹) • (deriv Γ s ×ₑ deriv (deriv Γ) s)
    + δ • (loopField L Γ s - (tangentialField L lam Γ s / lam) • deriv Γ s)

/-- The velocity relative to the moving background. The tangential velocity in the gauge of the paper is the lift of the normal velocity. -/
def relativeVelocity (L δ 𝔠 lam : ℝ) (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (s : ℝ) : ℝ³ :=
  constantSpeedLift L lam (b.graph f g) (loopVelocity L δ 𝔠 lam (b.graph f g)) s - b.drift f g s

/-- The reduced vector field `𝒢_ε(t, z)` for `z = (f, β)` (paper, `exactf123system` and `reduced-vector-field-identity`). -/
def reducedField (L δ 𝔠 lam : ℝ) (b : Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) : (ℝ → ℝ²) × ℝ :=
  (fun s ↦ !₂[⟪relativeVelocity L δ 𝔠 lam b f g s, b.e₁ s⟫_ℝ, ⟪relativeVelocity L δ 𝔠 lam b f g s, b.e₂ s⟫_ℝ],
    circleMean L fun s ↦ ⟪relativeVelocity L δ 𝔠 lam b f g s, deriv b.c s⟫_ℝ)

/-- The derivatives of orders `0, …, n - 1` of a function at a point. -/
def derivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (g : ℝ → E) (s : ℝ) : Fin n → E := fun i ↦ iteratedDeriv i g s

/-- The values of `z = (f, β)` and eight derivatives. -/
abbrev StateJet := (Fin 9 → ℝ²) × ℝ

/-- The values of the background and ten derivatives, with the parameters `δ` and `𝔠`. -/
abbrev BackgroundJet := (Fin 11 → Fin 6 → ℝ³) × ℝ × ℝ

def stateJet (f : ℝ → ℝ²) (β : ℝ) (s : ℝ) : StateJet := (derivs 9 f s, β)

/-- The point `γ⁰` itself is replaced by its tangent, because the problem is invariant under translations of space. -/
def backgroundJet (b : Background) (δ 𝔠 : ℝ) (s : ℝ) : BackgroundJet :=
  (fun i ↦ ![iteratedDeriv i (deriv b.c) s, iteratedDeriv i b.e₁ s, iteratedDeriv i b.e₂ s, iteratedDeriv i b.c' s, iteratedDeriv i b.e₁' s,
    iteratedDeriv i b.e₂' s], δ, 𝔠)

/-- The admissible backgrounds: the tangent, the frame and the time derivatives, each with ten derivatives, are less than `R`, and the divided differences of the curve are
greater than `R⁻¹` on half a period. Both inequalities are strict. -/
def Background.IsBounded (L R δ 𝔠 : ℝ) (b : Background) : Prop :=
  (∀ s, ‖backgroundJet b δ 𝔠 s‖ < R) ∧ ∀ s, ∀ h ∈ Icc (-(L / 2)) (L / 2), R⁻¹ < ‖dividedDiff b.c s h‖

/-- `𝔾` is the reduced vector field as a smooth map of jets in `C⁰`, on the open set `U`. The states are small in the first three derivatives. -/
structure IsFieldMap (L R ρ ρ₁ : ℝ) [Fact (0 < L)] (U : Set C(AddCircle L, StateJet × BackgroundJet))
    (𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) : Prop where
  pos : 0 < ρ ∧ 0 < ρ₁
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ 𝔾 U
  equivariant : TranslationEquivariant U 𝔾
  chart : ∀ {𝔞 δ 𝔠 : ℝ} {b : Background}, b.IsSmooth L 𝔞 → b.IsBounded L R δ 𝔠 → ∀ {f : ℝ → ℝ²} {β : ℝ}, ContDiff ℝ ∞ f → Periodic f L →
    (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ρ) → |β| < ρ →
      toCircle L (fun s ↦ (stateJet f β s, backgroundJet b δ 𝔠 s)) ∈ U ∧ ∃! p : (ℝ → ℝ) × ℝ, b.IsChart L ρ₁ f β p.1 p.2
  /-- The jets lie in a closed subset of `U`, so relatively compact sets of jets have their closure in `U`. -/
  closed : ∃ F ⊆ U, IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, translateCircle a u ∈ F) ∧
    ∀ {𝔞 δ 𝔠 : ℝ} {b : Background}, b.IsSmooth L 𝔞 → b.IsBounded L R δ 𝔠 → ∀ {f : ℝ → ℝ²} {β : ℝ}, ContDiff ℝ ∞ f → Periodic f L →
      (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ρ) → |β| < ρ → toCircle L (fun s ↦ (stateJet f β s, backgroundJet b δ 𝔠 s)) ∈ F
  eq : ∀ {𝔞 δ 𝔠 : ℝ} {b : Background}, b.IsSmooth L 𝔞 → b.IsBounded L R δ 𝔠 → ∀ {f : ℝ → ℝ²} {β : ℝ} {g : ℝ → ℝ} {lam : ℝ},
    (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ρ) → |β| < ρ → b.IsChart L ρ₁ f β g lam →
      𝔾 (toCircle L fun s ↦ (stateJet f β s, backgroundJet b δ 𝔠 s)) =
        toCircle L fun s ↦ ((reducedField L δ 𝔠 lam b f g).1 s, (reducedField L δ 𝔠 lam b f g).2)

end GPFilament

end
