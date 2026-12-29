/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib
public import GPFilament

/-!
# The vortex filament conjecture for the Gross–Pitaevskii equation

This file translates the main results of M. del Pino, R. Juneman, M. Musso and J. Wei, *On the
vortex filament conjecture for the Gross–Pitaevskii equation*, arXiv:2609.13078v1, into Lean 4. The
first theorem, `vortex_filament` (Theorem 1 of the paper), asserts the existence of smooth
finite-energy solutions of the three-dimensional Gross–Pitaevskii equation whose vortex filaments
converge to a given smooth embedded closed binormal flow on a finite time interval, while the
second, `vortex_filament_refined` (the refined motion law of the paper), states that, for any
prescribed integer `q ≥ 0`, the solutions can be chosen so that their filaments follow a corrected
binormal flow up to an error `O(ε |log ε|^b)` in the Sobolev space `H^q`.

Throughout, `I = [0, T]`, and functions on `𝕋_L = ℝ/Lℤ` are `L`-periodic functions on `ℝ`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Laplacian Matrix

set_option autoImplicit false

noncomputable section

namespace GPChallenge

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
/- The cross product on `ℝ³`: Mathlib's `⨯₃`, applied to coordinates. -/
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-! ## Section 1: Setting and notation -/

/-- A smooth family of embedded closed curves `γ(·, t)`, `t ∈ I`, parametrised by `s ∈ 𝕋_L`. -/
structure IsEmbeddedFamily (L T : ℝ) (γ : ℝ → ℝ → ℝ³) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry γ) (univ ×ˢ Icc 0 T)
  periodic : ∀ t ∈ Icc 0 T, Function.Periodic (γ · t) L
  injOn : ∀ t ∈ Icc 0 T, InjOn (γ · t) (Ico 0 L)
  deriv_ne_zero : ∀ t ∈ Icc 0 T, ∀ s : ℝ, deriv (γ · t) s ≠ 0

/-- An admissible flow, with `L > 0` and `T > 0`: a smooth family of embeddings
`γ(·, t)` of `𝕋_L`, for `t ∈ I`, with `|γ_s| = 1` and `γ_t = γ_s × γ_ss` on `𝕋_L × I`. -/
structure IsAdmissibleFlow (L T : ℝ) (γ : ℝ → ℝ → ℝ³) : Prop where
  length_pos : 0 < L
  time_pos : 0 < T
  embedded : IsEmbeddedFamily L T γ
  unit_speed : ∀ t ∈ Icc 0 T, ∀ s : ℝ, ‖deriv (γ · t) s‖ = 1
  binormal : ∀ t ∈ Icc 0 T, ∀ s : ℝ,
    derivWithin (γ s) (Icc 0 T) t = deriv (γ · t) s ×ₑ deriv (deriv (γ · t)) s

/-- A uniform tube radius `ρ > 0` for `γ`: for each `t ∈ I`, every point `x` within distance `ρ` of
the curve `γ(·, t)` can be written uniquely as `x = γ(s, t) + v` with `s ∈ 𝕋_L`, `|v| < ρ` and `v`
orthogonal to `γ_s(s, t)`. -/
def IsUniformTubeRadius (L T : ℝ) (γ : ℝ → ℝ → ℝ³) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ t ∈ Icc 0 T, ∀ x : ℝ³, Metric.infDist x (range (γ · t)) < ρ →
    ∃! s : ℝ, s ∈ Ico 0 L ∧ ‖x - γ s t‖ < ρ ∧ ⟪x - γ s t, deriv (γ · t) s⟫_ℝ = 0

/-- A finite-energy solution of the Gross–Pitaevskii equation: `u` is smooth on `ℝ³ × I`, satisfies
`i |log ε| u_t + Δu + ε⁻² (1 - |u|²) u = 0` there, and `∇u(·, t)` and `1 - |u(·, t)|²` belong to
`L²(ℝ³)` for every `t ∈ I`. -/
structure IsFiniteEnergySolution (ε T : ℝ) (u : ℝ³ → ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Icc 0 T)
  equation : ∀ t ∈ Icc 0 T, ∀ x : ℝ³,
    |Real.log ε| • (Complex.I * derivWithin (u x) (Icc 0 T) t) + (Δ (u · t)) x
      + ((1 - ‖u x t‖ ^ 2) / ε ^ 2) • u x t = 0
  finite_energy : ∀ t ∈ Icc 0 T, MemLp (fderiv ℝ (u · t)) 2 ∧ MemLp (fun x ↦ 1 - ‖u x t‖ ^ 2) 2

/-- The phase gradient `P(f) = Im(f̄ ∇f) / |f|²`, with components `Im(f̄ ∂_{x_j}f) / |f|²`. -/
def phaseGradient (f : ℝ³ → ℂ) (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    (conj (f x) * fderiv ℝ f x (EuclideanSpace.single j 1)).im / ‖f x‖ ^ 2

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

/-! ## Section 2: The vortex filament theorem -/

/-- The Biot–Savart field `B⁰(x, t)` of the curve `γ(·, t)`. -/
def biotSavart (L : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ³ :=
  (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..L, (‖x - γ s t‖ ^ 3)⁻¹ • (deriv (γ · t) s ×ₑ (x - γ s t))

/-- An oriented normal frame `(e₁, e₂)` along `γ`: smooth maps `𝕋_L × I → ℝ³`, orthonormal at every
point, with `e₁ × e₂ = γ_s / |γ_s|`. -/
structure IsOrientedNormalFrame (L T : ℝ) (γ e₁ e₂ : ℝ → ℝ → ℝ³) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry e₁) (univ ×ˢ Icc 0 T) ∧
    ContDiffOn ℝ ∞ (Function.uncurry e₂) (univ ×ˢ Icc 0 T)
  periodic : ∀ t ∈ Icc 0 T,
    Function.Periodic (e₁ · t) L ∧ Function.Periodic (e₂ · t) L
  orthonormal : ∀ t ∈ Icc 0 T, ∀ s : ℝ, Orthonormal ℝ ![e₁ s t, e₂ s t]
  cross_eq : ∀ t ∈ Icc 0 T, ∀ s : ℝ, e₁ s t ×ₑ e₂ s t = ‖deriv (γ · t) s‖⁻¹ • deriv (γ · t) s

/-- An isolated zero of `f` at the origin, of degree `+1`: `f(0) = 0`, and on every sufficiently
small circle around the origin `f` is nonzero and its argument increases by `2π` anticlockwise. -/
def HasDegreeOneZero (f : ℝ² → ℂ) : Prop :=
  f 0 = 0 ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ α : ℝ → ℝ,
    ContinuousOn α (Icc 0 (2 * Real.pi)) ∧ α (2 * Real.pi) = α 0 + 2 * Real.pi ∧
      ∀ θ ∈ Icc 0 (2 * Real.pi),
        let y : ℝ² := !₂[r * Real.cos θ, r * Real.sin θ]
        f y ≠ 0 ∧ f y = (‖f y‖ : ℂ) * Complex.exp (Complex.I * (α θ : ℂ))

/-- The objects constructed in Theorem 1 for each `ε`: the solution `u_ε(x, t)`, the filament
`γ_ε(s, t)`, the normal frame `(e₁(s, t), e₂(s, t))` along it and the phase `β_ε(s, t)`. -/
structure FilamentFamily where
  u : ℝ → ℝ³ → ℝ → ℂ
  γ : ℝ → ℝ → ℝ → ℝ³
  e₁ : ℝ → ℝ → ℝ → ℝ³
  e₂ : ℝ → ℝ → ℝ → ℝ³
  β : ℝ → ℝ → ℝ → ℝ

/-- The solution `u_ε(·, t)` on the normal plane at `γ_ε(s, t)`, in the coordinates given by
`(e₁, e₂)`. -/
def FilamentFamily.normalSlice (F : FilamentFamily) (ε s t : ℝ) (y : ℝ²) : ℂ :=
  F.u ε (F.γ ε s t + y 0 • F.e₁ ε s t + y 1 • F.e₂ ε s t) t

/-- The difference between `u_ε` on the normal plane at `γ_ε(s, t)`, rescaled by `ε`, and the vortex
`e^{iβ_ε(s, t)} W`. -/
def FilamentFamily.coreError (F : FilamentFamily) (w : ℝ → ℝ) (ε s t : ℝ) (y : ℝ²) : ℂ :=
  F.normalSlice ε s t (ε • y) - Complex.exp (Complex.I * (F.β ε s t : ℂ)) * vortex w y

/-- The conclusions of Theorem 1 for the family `F`. For every `0 < ε < ε₀`, `u_ε` is a
finite-energy solution, `γ_ε` is a smooth family of embeddings with images `Γ_{ε,t}`, `(e₁, e₂)` is
an oriented normal frame along `γ_ε`, and `β_ε` is a function on `𝕋_L × I`. Moreover:
1. For all `t ∈ I`, the zeros of `u_ε(·, t)` with `dist(x, Γ⁰_t) < ρ₀/2` form exactly `Γ_{ε,t}`, and
   the Hausdorff distance satisfies `d_H(Γ_{ε,t}, Γ⁰_t) ≤ C / |log ε|`. For every `(s, t)`, the map
   `y ↦ u_ε(γ_ε + y₁ e₁ + y₂ e₂, t)` has an isolated zero of degree `+1` at `y = 0`.
2. For every `R > 0`, `u_ε(γ_ε + ε y₁ e₁ + ε y₂ e₂, t) - e^{iβ_ε} W(y) → 0` in `C¹({|y| ≤ R})`,
   uniformly in `(s, t)`, as `ε ↓ 0`.
3. For every compact `D ⊂ ℝ³ × I` with `x ∉ Γ⁰_t` for all `(x, t) ∈ D`, `u_ε ≠ 0` on `D` for all
   small `ε`, and `||u_ε| - 1| + |P(u_ε) - B⁰| → 0` uniformly on `D` as `ε ↓ 0`. -/
structure HasFilament (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (ρ₀ : ℝ) (w : ℝ → ℝ) (C ε₀ : ℝ)
    (F : FilamentFamily) : Prop where
  solution : ∀ ε ∈ Ioo 0 ε₀, IsFiniteEnergySolution ε T (F.u ε)
  embedded : ∀ ε ∈ Ioo 0 ε₀, IsEmbeddedFamily L T (F.γ ε)
  frame : ∀ ε ∈ Ioo 0 ε₀, IsOrientedNormalFrame L T (F.γ ε) (F.e₁ ε) (F.e₂ ε)
  periodic_phase : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, Function.Periodic (F.β ε · t) L
  zero_set : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
    {x : ℝ³ | Metric.infDist x (range (γ₀ · t)) < ρ₀ / 2 ∧ F.u ε x t = 0} = range (F.γ ε · t)
  hausdorffDist_le : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
    Metric.hausdorffDist (range (F.γ ε · t)) (range (γ₀ · t)) ≤ C / |Real.log ε|
  degree : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ∀ s : ℝ, HasDegreeOneZero (F.normalSlice ε s t)
  core_limit : ∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ y : ℝ², ‖y‖ ≤ R →
      ‖F.coreError w ε s t y‖ + ‖fderiv ℝ (F.coreError w ε s t) y‖ < η
  exterior_limit : ∀ D : Set (ℝ³ × ℝ), IsCompact D →
    (∀ p ∈ D, p.2 ∈ Icc 0 T ∧ p.1 ∉ range (γ₀ · p.2)) → ∀ η : ℝ, 0 < η →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ D, F.u ε p.1 p.2 ≠ 0 ∧ |‖F.u ε p.1 p.2‖ - 1|
      + ‖phaseGradient (F.u ε · p.2) p.1 - biotSavart L γ₀ p.1 p.2‖ < η

private theorem toEmbedded {L T : ℝ} {γ : ℝ → ℝ → ℝ³} (h : IsEmbeddedFamily L T γ) : GPFilament.IsEmbeddedFamily L T γ :=
  ⟨h.smooth, h.periodic, h.injOn, h.deriv_ne_zero⟩

private theorem ofEmbedded {L T : ℝ} {γ : ℝ → ℝ → ℝ³} (h : GPFilament.IsEmbeddedFamily L T γ) : IsEmbeddedFamily L T γ :=
  ⟨h.smooth, h.periodic, h.injOn, h.deriv_ne_zero⟩

private theorem toFlow {L T : ℝ} {γ : ℝ → ℝ → ℝ³} (h : IsAdmissibleFlow L T γ) : GPFilament.IsAdmissibleFlow L T γ :=
  ⟨h.length_pos, h.time_pos, toEmbedded h.embedded, h.unit_speed, h.binormal⟩

private theorem toProfile {w : ℝ → ℝ} (h : IsVortexProfile w) : GPFilament.IsVortexProfile w :=
  ⟨h.continuousOn, h.contDiffOn, h.ode, h.apply_zero, h.tendsto_atTop⟩

/-- The family of the library as a family in the sense of this file. -/
private def ofFamily (F : GPFilament.FilamentFamily) : FilamentFamily := ⟨F.u, F.γ, F.e₁, F.e₂, F.β⟩

private theorem ofFilament {L T ρ₀ C ε₀ : ℝ} {γ₀ : ℝ → ℝ → ℝ³} {w : ℝ → ℝ} {F : GPFilament.FilamentFamily}
    (h : GPFilament.HasFilament L T γ₀ ρ₀ w C ε₀ F) : HasFilament L T γ₀ ρ₀ w C ε₀ (ofFamily F) where
  solution ε hε := ⟨(h.solution ε hε).smooth, (h.solution ε hε).equation, (h.solution ε hε).finite_energy⟩
  embedded ε hε := ofEmbedded (h.embedded ε hε)
  frame ε hε := ⟨(h.frame ε hε).smooth, (h.frame ε hε).periodic, (h.frame ε hε).orthonormal, (h.frame ε hε).cross_eq⟩
  periodic_phase := h.periodic_phase
  zero_set := h.zero_set
  hausdorffDist_le := h.hausdorffDist_le
  degree := h.degree
  core_limit := h.core_limit
  exterior_limit := h.exterior_limit

/-- **Theorem 1** of the paper. Let `γ₀` be an admissible flow, `ρ₀` a uniform tube
radius for `γ₀`, and `w` the degree-one profile. Then there are constants `C > 0` and
`0 < ε₀ < e⁻²` and, for each `0 < ε < ε₀`, a finite-energy solution `u_ε`, a filament `γ_ε`, a
normal frame along it and a phase `β_ε`, with the properties listed in `HasFilament`. -/
theorem vortex_filament (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : IsAdmissibleFlow L T γ₀)
    (ρ₀ : ℝ) (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧
      HasFilament L T γ₀ ρ₀ w C ε₀ F := by
  obtain ⟨C, ε₀, F, hC, hε₀, hε₀', h⟩ := GPFilament.vortex_filament L T γ₀ (toFlow hγ₀) ρ₀ hρ₀ w (toProfile hw)
  exact ⟨C, ε₀, ofFamily F, hC, hε₀, hε₀', ofFilament h⟩

/-! ## Section 3: The refined motion theorem -/

/-- The speed `λ(t) = |γ_s(0, t)|` of a constant-speed family. -/
def speed (γ : ℝ → ℝ → ℝ³) (t : ℝ) : ℝ := ‖deriv (γ · t) 0‖

/-- A constant-speed family: a smooth family of embedded closed curves such that, for each `t ∈ I`,
`|γ_s(·, t)|` is a constant `λ(t) > 0`. -/
structure IsConstantSpeedFamily (L T : ℝ) (γ : ℝ → ℝ → ℝ³) : Prop where
  embedded : IsEmbeddedFamily L T γ
  norm_deriv : ∀ t ∈ Icc 0 T, ∀ s : ℝ, ‖deriv (γ · t) s‖ = speed γ t

/-- The unit tangent `𝐭 = γ_s / λ` of a constant-speed family. -/
def unitTangent (γ : ℝ → ℝ → ℝ³) (s t : ℝ) : ℝ³ := (speed γ t)⁻¹ • deriv (γ · t) s

/-- The curvature vector `K = γ_ss / λ²` of a constant-speed family. -/
def curvature (γ : ℝ → ℝ → ℝ³) (s t : ℝ) : ℝ³ := (speed γ t ^ 2)⁻¹ • deriv (deriv (γ · t)) s

/-- The integrand of the finite-part field at time `t`,
`γ_s(s+h) × (γ(s) - γ(s+h)) / |γ(s) - γ(s+h)|³ - 𝐭(s) × K(s) / (2|h|)`. -/
def finitePartIntegrand (γ : ℝ → ℝ → ℝ³) (s t h : ℝ) : ℝ³ :=
  (‖γ s t - γ (s + h) t‖ ^ 3)⁻¹ • (deriv (γ · t) (s + h) ×ₑ (γ s t - γ (s + h) t))
    - (2 * |h|)⁻¹ • (unitTangent γ s t ×ₑ curvature γ s t)

/-- The finite-part Biot–Savart field `𝒩(s, t)`, the integral of
`finitePartIntegrand` over `-L/2 ≤ h ≤ L/2`. -/
def finitePart (L : ℝ) (γ : ℝ → ℝ → ℝ³) (s t : ℝ) : ℝ³ :=
  ∫ h in (-(L / 2))..(L / 2), finitePartIntegrand γ s t h

/-- The integrand of the vortex-core constant. -/
def coreIntegrand (w : ℝ → ℝ) (r : ℝ) : ℝ := deriv w r ^ 2 * r - 2 * w r * deriv w r * Real.log r

/-- The vortex-core constant `𝔠_ε`, where `R = δ/ε`. -/
def coreConstant (w : ℝ → ℝ) (R : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..R, coreIntegrand w r) / w R ^ 2 - 1 / 2

/-- The corrected velocity of a constant-speed family,
`V = 𝐭 × K + |log ε|⁻¹ ((log ℓ + 𝔠_ε) 𝐭 × K + Π𝒩)`, where `ℓ = L λ` is the length and
`Π𝒩 = 𝒩 - (𝐭 · 𝒩) 𝐭`. -/
def correctedVelocity (L δ ε : ℝ) (w : ℝ → ℝ) (γ : ℝ → ℝ → ℝ³) (s t : ℝ) : ℝ³ :=
  unitTangent γ s t ×ₑ curvature γ s t
    + |Real.log ε|⁻¹ • ((Real.log (L * speed γ t) + coreConstant w (δ / ε)) •
          (unitTangent γ s t ×ₑ curvature γ s t)
        + (finitePart L γ s t
          - ⟪unitTangent γ s t, finitePart L γ s t⟫_ℝ • unitTangent γ s t))

/-- The `H^q(𝕋_L)` norm of a smooth `L`-periodic `φ`: `‖φ‖² = ∑_{j ≤ q} ∫₀ᴸ |∂_s^j φ|² ds`. -/
def sobolevNorm (L : ℝ) (q : ℕ) (φ : ℝ → ℝ³) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (q + 1), ∫ s in (0 : ℝ)..L, ‖iteratedDeriv j φ s‖ ^ 2)

/-- The refined motion law: `γ` is a constant-speed family with `γ(·, 0) = γ₀(·, 0)`, `a` is a
smooth function on `𝕋_L × I`, and `γ_t = a 𝐭 + V`, `a_s = λ (K · V - ⟨K · V⟩)` and `⟨a⟩ = 0`, where
`V` is the corrected velocity of `γ` and `⟨·⟩` is the average over `𝕋_L`. The field `well_defined`
records that `w(δ/ε) > 0` and that the integrals in `V` and in the equation for `a` exist. -/
structure SolvesRefinedLaw (L T δ ε : ℝ) (w : ℝ → ℝ) (γ₀ γ : ℝ → ℝ → ℝ³)
    (a : ℝ → ℝ → ℝ) : Prop where
  constant_speed : IsConstantSpeedFamily L T γ
  initial : ∀ s : ℝ, γ s 0 = γ₀ s 0
  smooth : ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T)
  periodic : ∀ t ∈ Icc 0 T, Function.Periodic (a · t) L
  velocity : ∀ t ∈ Icc 0 T, ∀ s : ℝ,
    derivWithin (γ s) (Icc 0 T) t = a s t • unitTangent γ s t + correctedVelocity L δ ε w γ s t
  gauge : ∀ t ∈ Icc 0 T, ∀ s : ℝ,
    deriv (a · t) s = speed γ t * (⟪curvature γ s t, correctedVelocity L δ ε w γ s t⟫_ℝ
      - (⨍ σ in (0 : ℝ)..L, ⟪curvature γ σ t, correctedVelocity L δ ε w γ σ t⟫_ℝ))
  mean_zero : ∀ t ∈ Icc 0 T, (⨍ s in (0 : ℝ)..L, a s t) = 0
  well_defined : 0 < w (δ / ε) ∧ IntervalIntegrable (coreIntegrand w) volume 0 (δ / ε) ∧
    ∀ t ∈ Icc 0 T,
      (∀ s : ℝ, IntervalIntegrable (finitePartIntegrand γ s t) volume (-(L / 2)) (L / 2)) ∧
      IntervalIntegrable (fun s ↦ ⟪curvature γ s t, correctedVelocity L δ ε w γ s t⟫_ℝ) volume 0 L

private theorem ofRefinedLaw {L T δ ε : ℝ} {w : ℝ → ℝ} {γ₀ γ : ℝ → ℝ → ℝ³} {a : ℝ → ℝ → ℝ}
    (h : GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ a) : SolvesRefinedLaw L T δ ε w γ₀ γ a where
  constant_speed := ⟨ofEmbedded h.constant_speed.embedded, h.constant_speed.norm_deriv⟩
  initial := h.initial
  smooth := h.smooth
  periodic := h.periodic
  velocity := h.velocity
  gauge := h.gauge
  mean_zero := h.mean_zero
  well_defined := h.well_defined

/-- **The refined motion law** of the paper. Let `γ₀`, `ρ₀` and `w` be as in Theorem 1,
and let `q ≥ 0` be an integer. Then the constants and the family in Theorem 1 can be chosen,
depending on `q`, so that there are `0 < δ < ρ₀/2`, `C_q > 0` and `b_q ≥ 0` and, for each
`0 < ε < ε₀`, a constant-speed family `γ_ε⁽¹⁾` and a function `a_ε` satisfying `SolvesRefinedLaw`,
with `sup_{t ∈ I} ‖γ_ε(·, t) - γ_ε⁽¹⁾(·, t)‖_{H^q(𝕋_L)} ≤ C_q ε |log ε|^{b_q}`. Here `γ_ε(·, t)`
is the parametrisation of the zero set `Γ_{ε,t}` of `u_ε` from Theorem 1. -/
theorem vortex_filament_refined (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : IsAdmissibleFlow L T γ₀)
    (ρ₀ : ℝ) (hρ₀ : IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) (q : ℕ) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧
      HasFilament L T γ₀ ρ₀ w C ε₀ F ∧
      ∃ (δ Cq bq : ℝ) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ),
        0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < Cq ∧ 0 ≤ bq ∧ ∀ ε ∈ Ioo 0 ε₀,
          SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
          ∀ t ∈ Icc 0 T,
            sobolevNorm L q (fun s ↦ F.γ ε s t - γ₁ ε s t) ≤ Cq * ε * |Real.log ε| ^ bq := by
  obtain ⟨C, ε₀, F, hC, hε₀, hε₀', h, δ, Cq, bq, γ₁, a, hδ, hδ', hCq, hbq, h'⟩ :=
    GPFilament.vortex_filament_refined L T γ₀ (toFlow hγ₀) ρ₀ hρ₀ w (toProfile hw) q
  exact ⟨C, ε₀, ofFamily F, hC, hε₀, hε₀', ofFilament h, δ, Cq, bq, γ₁, a, hδ, hδ', hCq, hbq,
    fun ε hε ↦ ⟨ofRefinedLaw (h' ε hε).1, (h' ε hε).2⟩⟩

end GPChallenge

end
