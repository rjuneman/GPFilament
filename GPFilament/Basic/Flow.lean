/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.EmbeddedFamilies

/-!
# Curves and the refined motion law (node D1)

The definitions about curves are word for word those of `GPChallenge.lean`, in the namespace `GPFilament`;
`scripts/check_statements.sh` compares them. The second part relates them to the general lemmas
on families of closed curves, where a moving curve is written `γ t s`.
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

/-- An oriented normal frame `(e₁, e₂)` along `γ`: smooth maps `𝕋_L × I → ℝ³`, orthonormal at every
point, with `e₁ × e₂ = γ_s / |γ_s|`. -/
structure IsOrientedNormalFrame (L T : ℝ) (γ e₁ e₂ : ℝ → ℝ → ℝ³) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry e₁) (univ ×ˢ Icc 0 T) ∧
    ContDiffOn ℝ ∞ (Function.uncurry e₂) (univ ×ˢ Icc 0 T)
  periodic : ∀ t ∈ Icc 0 T,
    Function.Periodic (e₁ · t) L ∧ Function.Periodic (e₂ · t) L
  orthonormal : ∀ t ∈ Icc 0 T, ∀ s : ℝ, Orthonormal ℝ ![e₁ s t, e₂ s t]
  cross_eq : ∀ t ∈ Icc 0 T, ∀ s : ℝ, e₁ s t ×ₑ e₂ s t = ‖deriv (γ · t) s‖⁻¹ • deriv (γ · t) s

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

/-! ## Exchanging the two arguments -/

section Swap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {f : ℝ → ℝ → E}

/-- Smoothness on `𝕋_L × I`, with the time first. -/
theorem contDiffOn_time_first (h : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun t s ↦ f s t) (Icc 0 T ×ˢ univ) :=
  h.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨mem_univ _, hp.1⟩

/-- Smoothness on `𝕋_L × I`, with the time last. -/
theorem contDiffOn_time_last
    (h : ContDiffOn ℝ ∞ (Function.uncurry fun t s ↦ f s t) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T) :=
  h.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨hp.2, mem_univ _⟩

/-- Each time slice of a function that is smooth on `𝕋_L × I` is smooth. -/
theorem contDiff_slice (h : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (f · t) :=
  Prelim.contDiff_slice ht (contDiffOn_time_first h)

/-- The derivative in `s` is smooth on `𝕋_L × I`, up to the endpoints of `I`. -/
theorem contDiffOn_deriv (hT : 0 < T)
    (h : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun s t ↦ deriv (f · t) s) (univ ×ˢ Icc 0 T) :=
  contDiffOn_time_last (Prelim.contDiffOn_deriv_snd hT (contDiffOn_time_first h))

/-- The one-sided derivative in `t` is smooth on `𝕋_L × I`, up to the endpoints of `I`. -/
theorem contDiffOn_derivWithin (hT : 0 < T)
    (h : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun s t ↦ derivWithin (f s) (Icc 0 T) t)
      (univ ×ˢ Icc 0 T) :=
  contDiffOn_time_last
    (Prelim.contDiffOn_derivWithin_fst hT (contDiffOn_time_first h))

end Swap

/-! ## Families with the time as the first argument -/

variable {L T : ℝ} {γ : ℝ → ℝ → ℝ³}

/-- An embedded family, with the time as the first argument. -/
theorem IsEmbeddedFamily.toTimeFirst (h : IsEmbeddedFamily L T γ) :
    Prelim.IsEmbeddedFamily L T fun t s ↦ γ s t where
  contDiffOn := contDiffOn_time_first h.smooth
  periodic := h.periodic
  deriv_ne_zero := h.deriv_ne_zero
  injOn := h.injOn

/-- Injectivity on `[0, L)` is injectivity on the circle `𝕋_L`. -/
theorem IsEmbeddedFamily.apply_eq_iff (h : IsEmbeddedFamily L T γ) (hL : 0 < L) {t : ℝ}
    (ht : t ∈ Icc 0 T) {s s' : ℝ} : γ s t = γ s' t ↔ (s : AddCircle L) = (s' : AddCircle L) := by
  have : Fact (0 < L) := ⟨hL⟩
  have hp {a b : ℝ} (hab : (a : AddCircle L) = (b : AddCircle L)) : γ a t = γ b t :=
    congrArg (h.periodic t ht).lift hab
  have rep (a : ℝ) : ∃ r ∈ Ico 0 L, (r : AddCircle L) = (a : AddCircle L) :=
    ⟨AddCircle.equivIco L 0 a, by simpa only [zero_add] using (AddCircle.equivIco L 0 a).2,
      AddCircle.coe_equivIco⟩
  refine ⟨fun e ↦ ?_, hp⟩
  obtain ⟨r, hr, er⟩ := rep s
  obtain ⟨r', hr', er'⟩ := rep s'
  rw [← er, ← er', h.injOn t ht hr hr' ((hp er).trans (e.trans (hp er').symm))]

end GPFilament

end
