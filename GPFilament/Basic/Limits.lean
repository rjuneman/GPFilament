/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Flow
public import GPFilament.Basic.Equation
public import GPFilament.Basic.Profile

/-!
# The conclusions of Theorem 1 (node D4)

The definitions are word for word those of `GPChallenge.lean`. The second part restates the two limits as uniform
convergence, and shows that the change of the argument in `HasDegreeOneZero` does not depend on the choice of the
argument.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Laplacian Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
/- The cross product on `ℝ³`: Mathlib's `⨯₃`, applied to coordinates. -/
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- The Biot–Savart field `B⁰(x, t)` of the curve `γ(·, t)`. -/
def biotSavart (L : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ³ :=
  (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..L, (‖x - γ s t‖ ^ 3)⁻¹ • (deriv (γ · t) s ×ₑ (x - γ s t))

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

/-! ## The limits as uniform convergence -/

variable {L T ρ₀ C ε₀ : ℝ} {γ₀ : ℝ → ℝ → ℝ³} {w : ℝ → ℝ} {F : FilamentFamily}

/-- Property 2 of Theorem 1 as uniform convergence in `(s, t, y)`, for `|y| ≤ R`. -/
theorem HasFilament.tendstoUniformlyOn_coreError (h : HasFilament L T γ₀ ρ₀ w C ε₀ F) {R : ℝ}
    (hR : 0 < R) :
    TendstoUniformlyOn
      (fun (ε : ℝ) (p : ℝ × ℝ × ℝ²) ↦
        ‖F.coreError w ε p.1 p.2.1 p.2.2‖ + ‖fderiv ℝ (F.coreError w ε p.1 p.2.1) p.2.2‖)
      (fun _ ↦ 0) (𝓝[>] 0) (univ ×ˢ Icc 0 T ×ˢ Metric.closedBall 0 R) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ ?_
  filter_upwards [h.core_limit R hR η hη] with ε hε p hp
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  exact hε p.2.1 hp.2.1 p.1 p.2.2 (mem_closedBall_zero_iff.1 hp.2.2)

/-- Property 3 of Theorem 1 as uniform convergence on the compact set `D`. -/
theorem HasFilament.tendstoUniformlyOn_exterior (h : HasFilament L T γ₀ ρ₀ w C ε₀ F)
    {D : Set (ℝ³ × ℝ)} (hD : IsCompact D)
    (hD' : ∀ p ∈ D, p.2 ∈ Icc 0 T ∧ p.1 ∉ range (γ₀ · p.2)) :
    TendstoUniformlyOn
      (fun (ε : ℝ) (p : ℝ³ × ℝ) ↦ |‖F.u ε p.1 p.2‖ - 1|
        + ‖phaseGradient (F.u ε · p.2) p.1 - biotSavart L γ₀ p.1 p.2‖)
      (fun _ ↦ 0) (𝓝[>] 0) D := by
  refine Metric.tendstoUniformlyOn_iff.2 fun η hη ↦ ?_
  filter_upwards [h.exterior_limit D hD hD' η hη] with ε hε p hp
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  exact (hε p hp).2

/-! ## The change of the argument -/

/-- Two continuous choices of the argument of the same function change by the same amount. -/
theorem sub_eq_sub_of_exp_eq {α α' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hα : ContinuousOn α (Icc 0 b))
    (hα' : ContinuousOn α' (Icc 0 b))
    (h : ∀ θ ∈ Icc 0 b, Complex.exp (Complex.I * (α θ : ℂ)) = Complex.exp (Complex.I * (α' θ : ℂ))) :
    α b - α 0 = α' b - α' 0 := by
  have hm : MapsTo (fun θ ↦ α θ - α' θ) (Icc 0 b) (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) := by
    intro θ hθ
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (h θ hθ)
    refine ⟨n, ?_⟩
    have e : (α θ : ℂ) = α' θ + n * (2 * Real.pi) :=
      mul_left_cancel₀ Complex.I_ne_zero (by rw [hn]; ring)
    have e' : α θ = α' θ + n * (2 * Real.pi) := by exact_mod_cast e
    simp only [zsmul_eq_mul]
    linarith
  have hdisc : IsDiscrete (AddSubgroup.zmultiples (2 * Real.pi) : Set ℝ) :=
    ⟨inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi)))⟩
  have := isPreconnected_Icc.constant_of_mapsTo hdisc (hα.sub hα') hm (left_mem_Icc.2 hb)
    (right_mem_Icc.2 hb)
  rw [Pi.sub_apply, Pi.sub_apply] at this
  linarith

/-- In `HasDegreeOneZero` every continuous choice of the argument on a small circle increases by `2π`. -/
theorem HasDegreeOneZero.argument_change {f : ℝ² → ℂ} (h : HasDegreeOneZero f) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ α : ℝ → ℝ, ContinuousOn α (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), let y : ℝ² := !₂[r * Real.cos θ, r * Real.sin θ]
        f y = (‖f y‖ : ℂ) * Complex.exp (Complex.I * (α θ : ℂ))) →
      α (2 * Real.pi) = α 0 + 2 * Real.pi := by
  filter_upwards [h.2] with r ⟨β, hβ, hβ', hr⟩ α hα hα'
  have := sub_eq_sub_of_exp_eq Real.two_pi_pos.le hα hβ fun θ hθ ↦ by
    have h1 := hα' θ hθ
    obtain ⟨h0, h2⟩ := hr θ hθ
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)) (h1.symm.trans h2)
  linarith

end GPFilament

end
