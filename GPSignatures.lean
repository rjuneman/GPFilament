/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament

/-!
# Signatures of the proved nodes

For each proved node of `BLUEPRINT.md` this file repeats the main declaration, under the same name in the namespace
`GPSignatures`, and proves it by the result of the library. A definition is repeated and compared by `rfl`, a structure by
the equivalence with its fields. A later change of a proved statement therefore breaks the build. The file does not repeat
the definitions that occur inside the statements: `scripts/check_statements.sh` compares those with `GPChallenge.lean`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ContDiff ComplexConjugate InnerProductSpace Laplacian Matrix FourierTransform BesselPotentialSpace SchwartzMap

set_option autoImplicit false

noncomputable section

namespace GPSignatures

open GPFilament (IsEmbeddedFamily IsOrientedNormalFrame IsFiniteEnergySolution IsVortexProfile phaseGradient
  biotSavart FilamentFamily HasDegreeOneZero IsTubeRadius
  fastDeriv outerAmplitude outerCorrection)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

/-- D1: the definition of an admissible flow. -/
theorem IsAdmissibleFlow (L T : ℝ) (γ : ℝ → ℝ → ℝ³) :
    GPFilament.IsAdmissibleFlow L T γ ↔
      0 < L ∧ 0 < T ∧ IsEmbeddedFamily L T γ ∧
        (∀ t ∈ Icc 0 T, ∀ s : ℝ, ‖deriv (γ · t) s‖ = 1) ∧
        ∀ t ∈ Icc 0 T, ∀ s : ℝ,
          derivWithin (γ s) (Icc 0 T) t = deriv (γ · t) s ×ₑ deriv (deriv (γ · t)) s :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- D2: the residual of the Gross–Pitaevskii equation. -/
theorem gpResidual (ε T : ℝ) (u : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) :
    GPFilament.gpResidual ε T u x t =
      (ε ^ 2 * |Real.log ε|) • (Complex.I * derivWithin (u x) (Icc 0 T) t) + ε ^ 2 • (Δ (u · t)) x
        + (1 - ‖u x t‖ ^ 2) • u x t := rfl

/-- D2: a function solves the equation exactly when its residual vanishes. -/
theorem gpResidual_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (T : ℝ) (u : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) :
    GPFilament.gpResidual ε T u x t = 0 ↔
      |Real.log ε| • (Complex.I * derivWithin (u x) (Icc 0 T) t) + (Δ (u · t)) x
        + ((1 - ‖u x t‖ ^ 2) / ε ^ 2) • u x t = 0 :=
  GPFilament.gpResidual_eq_zero_iff hε T u x t

/-- D3: the profile is the profile of GLSolvability. -/
theorem profile_bridge (w : ℝ → ℝ) : IsVortexProfile w ↔ GLSolvability.IsVortexProfile w :=
  GPFilament.profile_bridge w

/-- D3: every derivative of the profile decays. -/
theorem IsVortexProfile.exists_iteratedDeriv_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → |iteratedDeriv n w r| ≤ C / r ^ (n + 2) :=
  GPFilament.IsVortexProfile.exists_iteratedDeriv_bound hw hn

/-- D4: the conclusions of Theorem 1. -/
theorem HasFilament (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (ρ₀ : ℝ) (w : ℝ → ℝ) (C ε₀ : ℝ)
    (F : FilamentFamily) :
    GPFilament.HasFilament L T γ₀ ρ₀ w C ε₀ F ↔
      (∀ ε ∈ Ioo 0 ε₀, IsFiniteEnergySolution ε T (F.u ε)) ∧
      (∀ ε ∈ Ioo 0 ε₀, IsEmbeddedFamily L T (F.γ ε)) ∧
      (∀ ε ∈ Ioo 0 ε₀, IsOrientedNormalFrame L T (F.γ ε) (F.e₁ ε) (F.e₂ ε)) ∧
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, Function.Periodic (F.β ε · t) L) ∧
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
        {x : ℝ³ | Metric.infDist x (range (γ₀ · t)) < ρ₀ / 2 ∧ F.u ε x t = 0} = range (F.γ ε · t)) ∧
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T,
        Metric.hausdorffDist (range (F.γ ε · t)) (range (γ₀ · t)) ≤ C / |Real.log ε|) ∧
      (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 T, ∀ s : ℝ, HasDegreeOneZero (F.normalSlice ε s t)) ∧
      (∀ R : ℝ, 0 < R → ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ∀ t ∈ Icc 0 T, ∀ s : ℝ, ∀ y : ℝ², ‖y‖ ≤ R →
          ‖F.coreError w ε s t y‖ + ‖fderiv ℝ (F.coreError w ε s t) y‖ < η) ∧
      ∀ D : Set (ℝ³ × ℝ), IsCompact D →
        (∀ p ∈ D, p.2 ∈ Icc 0 T ∧ p.1 ∉ range (γ₀ · p.2)) → ∀ η : ℝ, 0 < η →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ D, F.u ε p.1 p.2 ≠ 0 ∧ |‖F.u ε p.1 p.2‖ - 1|
          + ‖phaseGradient (F.u ε · p.2) p.1 - biotSavart L γ₀ p.1 p.2‖ < η :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- G1: periodic oriented normal frames. -/
theorem periodic_frame {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (h : IsEmbeddedFamily L T γ) : ∃ e₁ e₂, IsOrientedNormalFrame L T γ e₁ e₂ :=
  GPFilament.periodic_frame hL hT h

/-- G2: tube radii that are uniform in time and stable under small `C²` changes of the curve. -/
theorem uniform_tube {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (h : IsEmbeddedFamily L T γ) :
    ∃ r > 0, ∃ δ > 0, ∀ t ∈ Icc 0 T, ∀ c : ℝ → ℝ³, ContDiff ℝ 2 c → Function.Periodic c L →
      (∀ s, ‖deriv c s - deriv (γ · t) s‖ ≤ δ) →
      (∀ s, ‖deriv (deriv c) s - deriv (deriv (γ · t)) s‖ ≤ δ) →
      ∀ ρ ∈ Ioc 0 r, IsTubeRadius L c ρ :=
  GPFilament.uniform_tube hL hT h

/-- G4: a positive Jacobian gives a zero of degree one. -/
theorem positive_local_degree {f : ℝ² → ℂ} {A : ℝ² →L[ℝ] ℂ} (h0 : f 0 = 0) (hf : ∀ᶠ y in 𝓝 0, ContinuousAt f y)
    (hA : HasFDerivAt f A 0)
    (hdet : 0 < (conj (A (EuclideanSpace.single 0 1)) * A (EuclideanSpace.single 1 1)).im) : HasDegreeOneZero f :=
  GPFilament.positive_local_degree h0 hf hA hdet

/-- W2: Lemma 7.2, the weighted spherical means. -/
theorem spherical_means : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ x : ℝ³,
    √(1 + ‖x‖ ^ 2) * ∫ r in (0 : ℝ)..T, r * ∫ z : Metric.sphere (0 : ℝ³) 1,
      (√(1 + ‖x + r • (z : ℝ³)‖ ^ 2) ^ 3)⁻¹ ∂(volume : Measure ℝ³).toSphere ≤ C * Real.log (2 + T) :=
  GPFilament.spherical_means

open GPFilament.NashMoser in
/-- N1: the low grades in one step of the Nash–Moser iteration. -/
theorem NashMoser.IsTameProblem.step_low {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    {C : ℕ → ℝ} {r : ℝ} {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Ψ : X → Y → X}
    {S : ℝ → X → X} (H : IsTameProblem C r N M Φ D Ψ S) (hN : IsGraded N) (hr : 0 ≤ r) (hr1 : r ≤ 1) {d : Y}
    {q q' K : ℝ} {u v : X} (hK : C 25 ≤ K) (hq : 200 * K ^ 9 ≤ q ^ 2) (hq1 : 1 ≤ q) (hq' : q' ^ 2 = q ^ 3)
    (h : LowBounds r N M Φ S d q u v) (hd : M 24 (d - Φ 0) ≤ 1) (hroom : N 0 v + 4 * K ^ 2 * q⁻¹ ^ 18 ≤ r) :
    LowBounds r N M Φ S d q' (v + Ψ v (d - Φ v)) (S (q' ^ 2) (v + Ψ v (d - Φ v))) ∧
      N 2 (S (q' ^ 2) (v + Ψ v (d - Φ v))) ≤ N 2 v + 11 * K ^ 4 * q⁻¹ ^ 14 :=
  GPFilament.NashMoser.IsTameProblem.step_low H hN hr hr1 hK hq hq1 hq' h hd hroom

open GPFilament.NashMoser in
/-- N2: the Nash–Moser theorem, with constants that are chosen before the spaces. -/
theorem NashMoser.newton_convergence {C : ℕ → ℝ} {r η : ℝ} (hη : 0 < η) (hηr : η ≤ r) (hr1 : r ≤ 1) :
    ∃ δ > 0, ∃ B : ℕ → ℝ, ∀ {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
      {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Ψ : X → Y → X} {S : ℝ → X → X},
      IsGraded N → IsGradedComplete N → IsGraded M → IsTameProblem C r N M Φ D Ψ S →
      ∀ d : Y, M 1 (d - Φ 0) ≤ δ → M 24 (d - Φ 0) ≤ 1 →
        ∃ u, Φ u = d ∧ N 2 u ≤ η ∧ ∀ n, N n u ≤ B n * (1 + M (n + 10) (d - Φ 0)) :=
  GPFilament.NashMoser.newton_convergence hη hηr hr1

/-- W1: Lemma 7.1, the residual after a coupled outer correction. -/
theorem outer_identity {ε T : ℝ} {U : ℝ³ → ℝ → ℂ} {H₁ H₂ a : ℝ³ → ℝ → ℝ} (hε : 0 < ε) (hT : 0 < T)
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ Icc 0 T))
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H₂) (univ ×ˢ Icc 0 T))
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hwave : -fastDeriv ε T (fastDeriv ε T a) x t + (Δ (a · t)) x =
      fastDeriv ε T H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ - H₁ x t / ε ^ 2) :
    let b := outerAmplitude ε T H₂ a
    let R₁ : ℝ := -2 * ε ^ 2 * ⟪gradient (a · t) x, gradient (b · t) x⟫_ℝ
    let R₂ : ℝ := -2 * (‖U x t‖ ^ 2 - 1) * b x t + ε ^ 2 * (Δ (b · t)) x
      + ε ^ 2 * (‖gradient (a · t) x‖ ^ 2 - ‖gradient (b · t) x‖ ^ 2)
      - ‖U x t‖ ^ 2 * (1 - Real.exp (-2 * b x t) - 2 * b x t)
    GPFilament.gpResidual ε T (outerCorrection U a b) x t =
      Complex.exp (Complex.I * (a x t : ℂ) - (b x t : ℂ)) * (GPFilament.gpResidual ε T U x t - Complex.I * U x t * ((H₁ x t : ℂ) + Complex.I * (H₂ x t : ℂ))
        + 2 * (ε : ℂ) ^ 2 * ∑ j : Fin 3, fderiv ℝ (U · t) x (EuclideanSpace.single j 1)
            * (Complex.I * (gradient (a · t) x j : ℂ) - (gradient (b · t) x j : ℂ)))
      + Complex.I * outerCorrection U a b x t *
        (((ε ^ 2 * ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ + R₁ : ℝ) : ℂ) + Complex.I * (R₂ : ℂ)) :=
  GPFilament.outer_identity hε hT hU hH ha ht hwave

open GPFilament.NashMoser in
/-- N3: the solution of the Nash–Moser equation is `C²` in a parameter, in every grade, with the differentiated equations. -/
theorem NashMoser.inverse_c2 {C : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ η > 0, ∃ δ > 0, ∀ {X Y P : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] [NormedAddCommGroup P]
      [NormedSpace ℝ P] {N : ℕ → Seminorm ℝ X} {M : ℕ → Seminorm ℝ Y} {Φ : X → Y} {D : X → X → Y} {Q : X → X → X → Y}
      {Ψ : X → Y → X} {S : ℝ → X → X},
      IsGraded N → IsGradedComplete N → IsGraded M → IsSmoothTameProblem C r N M Φ D Q Ψ S →
      ∀ {U : Set P} {d : P → Y} {d' : P → P →ₗ[ℝ] Y} {d'' : P → P →ₗ[ℝ] P →ₗ[ℝ] Y}, IsOpen U →
      (∀ b ∈ U, M 1 (d b - Φ 0) ≤ δ ∧ M 24 (d b - Φ 0) ≤ 1) → (∀ n, ∀ a ∈ U, IsGradeC2 (M n) d d' d'' a) →
      ∃ (z : P → X) (z' : P → P →ₗ[ℝ] X) (z'' : P → P →ₗ[ℝ] P →ₗ[ℝ] X),
        (∀ b ∈ U, Φ (z b) = d b ∧ N 2 (z b) ≤ η ∧ ∀ u, N 2 u ≤ η → Φ u = d b → u = z b) ∧
        (∀ b ∈ U, ∀ h, D (z b) (z' b h) = d' b h) ∧
        (∀ b ∈ U, ∀ k h, D (z b) (z'' b k h) + Q (z b) (z' b k) (z' b h) = d'' b k h) ∧
        ∀ n, ∀ a ∈ U, IsGradeC2 (N n) z z' z'' a :=
  GPFilament.NashMoser.inverse_c2 hr hr1

/-- G5: the circulation of the half-normalised Biot–Savart field of a closed curve along a disjoint closed curve. -/
theorem integral_periods {L K : ℝ} (hL : 0 < L) (hK : 0 < K) {c β : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hcL : Function.Periodic c L) (hβ : ContDiff ℝ ∞ β) (hβK : Function.Periodic β K) (hd : ∀ s v, β v ≠ c s) :
    ∃ n : ℤ, ∫ v in (0 : ℝ)..K, ⟪GPFilament.biotSavart L (fun s _ ↦ c s) (β v) 0, deriv β v⟫_ℝ = 2 * Real.pi * n :=
  GPFilament.integral_periods hL hK hc hcL hβ hβK hd

/-- G3: the Laplacian in tube coordinates. -/
theorem laplacian_tube {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (h : GPFilament.IsFramedCurve lam c e₁ e₂) {s : ℝ} {z : ℝ²}
    (hh : 0 < GPFilament.tubeFactor lam c e₁ e₂ s z) {f : ℝ³ → F} {g : ℝ → ℝ² → F}
    (hf : ContDiffAt ℝ 2 f (GPFilament.tubePoint c e₁ e₂ s z))
    (hg : ∀ᶠ p in 𝓝 (s, z), f (GPFilament.tubePoint c e₁ e₂ p.1 p.2) = g p.1 p.2) :
    (Δ f) (GPFilament.tubePoint c e₁ e₂ s z) =
      (Δ (g s)) z - (GPFilament.tubeFactor lam c e₁ e₂ s z)⁻¹ • fderiv ℝ (g s) z (GPFilament.normalCurvature lam c e₁ e₂ s)
        + (lam * GPFilament.tubeFactor lam c e₁ e₂ s z)⁻¹ • GPFilament.horizontalDeriv e₁ e₂
            (fun s z ↦ (lam * GPFilament.tubeFactor lam c e₁ e₂ s z)⁻¹ • GPFilament.horizontalDeriv e₁ e₂ g s z) s z :=
  GPFilament.laplacian_tube h hh hf hg

/-- W4: the pointwise wave estimate. -/
theorem pointwise_wave (m : ℕ) : ∃ C : ℝ, ∀ {T A : ℝ} {F : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T) → GPFilament.HasCubicDecay T (m + 2) A F → ∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤
        C * Real.log (2 + T) * A * (√(1 + ‖x‖ ^ 2))⁻¹ :=
  GPFilament.pointwise_wave m

/-- W5: the wave energy estimate. -/
theorem local_wave_energy (m : ℕ) : ∃ C : ℝ, ∀ {T A : ℝ} {F : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T) → GPFilament.HasCubicDecay T (m + 3) A F → ∀ k, 1 ≤ k → k ≤ m + 1 → ∀ t ∈ Icc 0 T,
      Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2) ∧
      ∫ x, ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2 ≤
        C * (1 + T) * Real.log (2 + T) * A ^ 2 :=
  GPFilament.local_wave_energy m

/-- S3: the derivatives `∂_t^j ∂_s^q f` on the closed time interval. -/
theorem mixedDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : ℝ) (j q : ℕ) (f : ℝ → ℝ → E) (s t : ℝ) :
    GPFilament.mixedDeriv T j q f s t = iteratedDerivWithin j (fun t ↦ iteratedDeriv q (f · t) s) (Icc 0 T) t := rfl

/-- S3: the parabolic norm of the space `𝔛^m`. -/
theorem pathNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L T : ℝ) (m : ℕ) (f : ℝ → ℝ → E) :
    GPFilament.pathNorm L T m f = ∑ p ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1) with 2 * p.1 + p.2 ≤ m,
      ⨆ t : Icc 0 T, √(∫ s in (0 : ℝ)..L, ‖GPFilament.mixedDeriv T p.1 p.2 f s t‖ ^ 2) := rfl

/-- S3: smoothing operators on the even grades of the path space. -/
theorem smoothing_scale {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {L T : ℝ}
    (hL : 0 < L) (hT : 0 < T) (G : ℕ) :
    ∃ (S : ℝ → GPFilament.pathSpace L T E →ₗ[ℝ] GPFilament.pathSpace L T E) (C : ℕ → ℝ), ∀ κ : ℝ, 1 ≤ κ → ∀ a b : ℕ, Even a → Even b →
      a ≤ b → b ≤ a + G → ∀ v, GPFilament.pathSeminorm hL hT b (S κ v) ≤ C b * (κ ^ (b - a) * GPFilament.pathSeminorm hL hT a v) ∧
        κ ^ (b - a) * GPFilament.pathSeminorm hL hT a (S κ v - v) ≤ C b * GPFilament.pathSeminorm hL hT b v ∧
        ∀ ℓ : E →L[ℝ] ℝ, (∀ s s' t, ℓ ((v : ℝ → ℝ → E) s t) = ℓ ((v : ℝ → ℝ → E) s' t)) →
          ∀ s s' t, ℓ ((S κ v : ℝ → ℝ → E) s t) = ℓ ((S κ v : ℝ → ℝ → E) s' t) :=
  GPFilament.smoothing_scale hL hT G

/-- S3: the path space is graded and complete. -/
theorem isGraded_path {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    GPFilament.NashMoser.IsGraded (fun m ↦ GPFilament.pathSeminorm (E := E) hL hT m) ∧
      GPFilament.NashMoser.IsGradedComplete (fun m ↦ GPFilament.pathSeminorm (E := E) hL hT m) :=
  ⟨GPFilament.isGraded_path hL hT, GPFilament.isGradedComplete_path hL hT⟩

/-- C2: the function `ρ` of Lemma 4.1. -/
theorem flatRho (Q : ℝ) : GPFilament.flatRho Q = if Q = 0 then 0 else Real.sin Q / Q - (1 - Real.cos Q) / Q ^ 2 - 1 / 2 := rfl

/-- C2: the flat remainder `ℛ_ℓ^𝔞 = ℬ_ℓ^𝔞 - ½ 𝒯_ℓ^𝔞 D²`. -/
theorem flatRemainder (ℓ 𝔞 : ℝ) (z : ℝ → ℂ) (s : ℝ) : GPFilament.flatRemainder ℓ 𝔞 z s =
    GPFilament.flatOperator ℓ 𝔞 z s - GPFilament.logOperator ℓ 𝔞 (GPFilament.covDeriv 𝔞 (GPFilament.covDeriv 𝔞 z)) s / 2 := rfl

/-- C2: the multiplier of the flat remainder. -/
theorem flat_multiplier {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 ξ : ℝ) (s : ℝ) :
    GPFilament.flatRemainder ℓ 𝔞 (fun s ↦ Complex.exp (Complex.I * ξ * s)) s =
      (((ξ + 𝔞) ^ 2 * GPFilament.flatRho (ℓ * |ξ + 𝔞| / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ξ * s) :=
  GPFilament.flat_multiplier hℓ 𝔞 ξ s

/-- C2: the principal value of the flat operator. -/
theorem tendsto_flatOperator {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 : ℝ) {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) (s : ℝ) :
    Tendsto (fun δ ↦ (∫ h in δ..ℓ / 2, ((|h| ^ 3 : ℝ) : ℂ)⁻¹ * GPFilament.flatNumerator 𝔞 z s h)
      + ∫ h in -(ℓ / 2)..-δ, ((|h| ^ 3 : ℝ) : ℂ)⁻¹ * GPFilament.flatNumerator 𝔞 z s h) (𝓝[>] 0) (𝓝 (GPFilament.flatOperator ℓ 𝔞 z s)) :=
  GPFilament.tendsto_flatOperator hℓ 𝔞 hz s

/-- C2: the flat remainder is symmetric and has order two. -/
theorem flatRemainder_symm {ℓ : ℝ} (hℓ : 0 < ℓ) (𝔞 : ℝ) {z y : ℝ → ℂ} (hz : GPFilament.IsSmoothPeriodic ℓ z)
    (hy : GPFilament.IsSmoothPeriodic ℓ y) :
    ∫ s in (0 : ℝ)..ℓ, (conj (GPFilament.flatRemainder ℓ 𝔞 z s) * y s) = ∫ s in (0 : ℝ)..ℓ, (conj (z s) * GPFilament.flatRemainder ℓ 𝔞 y s) :=
  GPFilament.flatRemainder_symm hℓ 𝔞 hz hy

/-- C9: the right side of the linear system on the side of Fourier coefficients. -/
theorem CurveSystem.apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (𝒮 : GPFilament.CurveSystem F) (Λ t : ℝ) (V : ℤ → F) (n : ℤ) :
    𝒮.apply Λ t V n = 𝒮.P t n (V n) + ∑' k, (𝒮.A t (n - k) ((2 * Real.pi * Complex.I * k) • V k)
      + (Λ⁻¹ * Real.log (GPFilament.freqWeight k)) • 𝒮.M t (n - k) (V k) + 𝒮.Q t (n - k) k (V k)) := rfl

/-- C9: the linear system has a unique solution, with the loss of one derivative and constants that do not depend on `Λ`. -/
theorem linear_curve_energy {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {T K B : ℝ} (hT : 0 < T) :
    ∃ C : ℕ → ℝ, ∀ {Λ : ℝ} {𝒮 : GPFilament.CurveSystem F} {c κ : ℤ → ℝ} {h : ℝ → ℤ → F} {V₀ : ℤ → F} {D : ℕ → ℝ},
      2 ≤ Λ → (K + 1) * T ≤ Λ → 𝒮.IsAdmissible T K B c κ → GPFilament.IsRapid V₀ → (∀ t ∈ Icc 0 T, GPFilament.IsRapid (h t)) →
      (∀ n, ContinuousOn (h · n) (Icc 0 T)) → (∀ m : ℕ, GPFilament.seqNorm m V₀ ≤ D m ∧ ∀ t ∈ Icc 0 T, GPFilament.seqNorm m (h t) ≤ D m) →
      ∃ V, 𝒮.IsSolution Λ T h V₀ V ∧ (∀ V', 𝒮.IsSolution Λ T h V₀ V' → ∀ t ∈ Icc 0 T, V' t = V t) ∧
        ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Icc 0 T,
          GPFilament.seqNorm m (V t) ≤ C m * (D (m + 1) + (∑' j, GPFilament.freqWeight j ^ ((m : ℝ) + 1) * c j) * D 2) :=
  GPFilament.linear_curve_energy hT

/-- P6: the limit of the core constant. -/
theorem coreLimit (w : ℝ → ℝ) : GPFilament.coreLimit w = (∫ r in Ioi (0 : ℝ), GPFilament.coreIntegrand w r) - 1 / 2 := rfl

/-- P6: the integrand of the core constant is integrable. -/
theorem integrableOn_coreIntegrand {w : ℝ → ℝ} (hw : IsVortexProfile w) : IntegrableOn (GPFilament.coreIntegrand w) (Ioi 0) :=
  GPFilament.integrableOn_coreIntegrand hw

/-- P6: the core constant converges with the rate `log R / R²`. -/
theorem coreConstant_limit {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |GPFilament.coreConstant w R - GPFilament.coreLimit w| ≤ C * (Real.log R / R ^ 2) :=
  GPFilament.coreConstant_limit hw

/-- P6: the core constant is bounded. -/
theorem coreConstant_bounded {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → |GPFilament.coreConstant w R| ≤ C :=
  GPFilament.coreConstant_bounded hw

/-- S5: the translates of a path evaluated by a smooth map on `C⁰` satisfy tame bounds in all derivatives in `(s, t)`. -/
theorem translate_tame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {L T : ℝ} [Fact (0 < L)]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hL : 0 < L) (hT : 0 < T) {U K : Set C(AddCircle L, E)}
    (hU : IsOpen U) {𝔽 : C(AddCircle L, E) → Y} (h𝔽 : ContDiffOn ℝ ∞ 𝔽 U) (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ) {m : ℕ} (hm : Even m) :
    ∃ C : ℝ, ∀ (z : GPFilament.pathSpace L T E) (v : Fin q → GPFilament.pathSpace L T E),
      (∀ t ∈ Icc 0 T, ∀ a, GPFilament.translateCircle a (GPFilament.toCircle L ((z : ℝ → ℝ → E) · t)) ∈ K) →
      let g : ℝ → ℝ → Y := fun s t ↦ iteratedFDeriv ℝ q 𝔽 (GPFilament.translateCircle s (GPFilament.toCircle L ((z : ℝ → ℝ → E) · t)))
        fun i ↦ GPFilament.translateCircle s (GPFilament.toCircle L ((v i : ℝ → ℝ → E) · t))
      ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ Icc 0 T) ∧
        ∀ j p, 2 * j + p ≤ m → ∀ s, ∀ t ∈ Icc 0 T,
          ‖iteratedDerivWithin j (fun t ↦ iteratedDeriv p (g · t) s) (Icc 0 T) t‖ ≤
            C * ((1 + GPFilament.pathSeminorm hL hT (m + 2) z) * ∏ i, GPFilament.pathSeminorm hL hT 2 (v i)
              + ∑ i, GPFilament.pathSeminorm hL hT (m + 2) (v i) * ∏ j ∈ Finset.univ.erase i, GPFilament.pathSeminorm hL hT 2 (v j)) :=
  GPFilament.translate_tame hL hT hU h𝔽 hK hKU q hm

/-- S5: a smooth map of `C⁰` that commutes with translations is tame, together with its derivatives. -/
theorem equivariant_tame {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {L T : ℝ} [Fact (0 < L)]
    (hL : 0 < L) (hT : 0 < T) {U K : Set C(AddCircle L, E)} (hU : IsOpen U) {𝔽 : C(AddCircle L, E) → C(AddCircle L, F)}
    (h𝔽 : ContDiffOn ℝ ∞ 𝔽 U) (he : GPFilament.TranslationEquivariant U 𝔽) (hK : IsCompact K) (hKU : K ⊆ U) (q : ℕ) {m : ℕ} (hm : Even m) :
    ∃ C : ℝ, ∀ (z : GPFilament.pathSpace L T E) (v : Fin q → GPFilament.pathSpace L T E),
      (∀ t ∈ Icc 0 T, ∀ a, GPFilament.translateCircle a (GPFilament.toCircle L ((z : ℝ → ℝ → E) · t)) ∈ K) →
      ∃ y : GPFilament.pathSpace L T F,
        (∀ t ∈ Icc 0 T, GPFilament.toCircle L ((y : ℝ → ℝ → F) · t) =
          iteratedFDeriv ℝ q 𝔽 (GPFilament.toCircle L ((z : ℝ → ℝ → E) · t)) fun i ↦ GPFilament.toCircle L ((v i : ℝ → ℝ → E) · t)) ∧
        GPFilament.pathSeminorm hL hT m y ≤ C * ((1 + GPFilament.pathSeminorm hL hT (m + 2) z) * ∏ i, GPFilament.pathSeminorm hL hT 2 (v i)
          + ∑ i, GPFilament.pathSeminorm hL hT (m + 2) (v i) * ∏ j ∈ Finset.univ.erase i, GPFilament.pathSeminorm hL hT 2 (v j)) :=
  GPFilament.equivariant_tame hL hT hU h𝔽 he hK hKU q hm

/-- C5: the action of a matrix on Fourier coefficients. -/
theorem OpMatrix.apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (R : GPFilament.OpMatrix F) (w : ℤ → F) (n : ℤ) :
    R.apply w n = ∑' j, R j (n - j) (w (n - j)) := rfl

/-- C5: the matrix of an operator on smooth periodic functions. -/
theorem OpMatrix.Represents {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {L : ℝ} [Fact (0 < L)]
    (R : GPFilament.OpMatrix F) (𝒯 : C(AddCircle L, F) → C(AddCircle L, F)) :
    R.Represents 𝒯 = ∀ {w : ℝ → F}, ContDiff ℝ ∞ w → Function.Periodic w L → ∀ n,
      AddCircle.fourierCoeff (𝒯 (GPFilament.toCircle L w)) n = R.apply (AddCircle.fourierCoeff (GPFilament.toCircle L w)) n := rfl

/-- C5: the conjugation with a translation. -/
theorem OpMatrix.IsTranslate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (L a : ℝ) (R R' : GPFilament.OpMatrix F) :
    GPFilament.OpMatrix.IsTranslate L a R R' = ∀ j k, R' j k = Complex.exp (2 * Real.pi * Complex.I * j * a / L) • R j k := rfl

/-- C5: the estimate in every Sobolev norm. -/
theorem OpMatrix.seqNorm_apply_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, ∀ (R : GPFilament.OpMatrix F) {w : ℤ → F}, GPFilament.IsRapid (fun j ↦ R j) → GPFilament.IsRapid w → GPFilament.IsRapid (R.apply w) ∧
      GPFilament.seqNorm s (R.apply w) ≤ C * (‖R‖ * GPFilament.seqNorm s w + (∑' j, GPFilament.freqWeight j ^ s * ‖R j‖) * GPFilament.seqNorm 0 w) :=
  GPFilament.OpMatrix.seqNorm_apply_le s hs

/-- C5: products of matrices. -/
theorem OpMatrix.exists_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] :
    ∃ m : GPFilament.OpMatrix F →L[ℂ] GPFilament.OpMatrix F →L[ℂ] GPFilament.OpMatrix F, (∀ R S j k, m R S j k = ∑' i, R (j - i) (k + i) ∘L S i k) ∧
    (∀ R S, ‖m R S‖ ≤ ‖R‖ * ‖S‖) ∧ (∀ R S {w : ℤ → F}, GPFilament.IsRapid w → (m R S).apply w = R.apply (S.apply w)) ∧
    ∀ (L a : ℝ) {R S R' S'}, GPFilament.OpMatrix.IsTranslate L a R R' → GPFilament.OpMatrix.IsTranslate L a S S' →
      GPFilament.OpMatrix.IsTranslate L a (m R S) (m R' S') :=
  GPFilament.OpMatrix.exists_mul

/-- C5: multiplication by a function. -/
theorem OpMatrix.exists_multiplication {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {L : ℝ} [Fact (0 < L)] :
    ∃ m : C(AddCircle L, (F →L[ℂ] F) × (F →L[ℂ] F)) →L[ℝ] GPFilament.OpMatrix F,
    (∀ a u, GPFilament.OpMatrix.IsTranslate L a (m u) (m (GPFilament.translateCircle a u))) ∧
    ∀ {c : ℝ → F →L[ℂ] F}, ContDiff ℝ 1 c → Function.Periodic c L →
      (∀ j k, m (GPFilament.toCircle L fun s ↦ (c s, deriv c s)) j k = AddCircle.fourierCoeff (GPFilament.toCircle L c) j) ∧
      ∀ 𝒯 : C(AddCircle L, F) → C(AddCircle L, F), (∀ u x, 𝒯 u x = GPFilament.toCircle L c x (u x)) →
        (m (GPFilament.toCircle L fun s ↦ (c s, deriv c s))).Represents 𝒯 :=
  GPFilament.OpMatrix.exists_multiplication

/-- C5: integral operators with an integrable weight. -/
theorem OpMatrix.exists_integralOperator {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {L : ℝ} [Fact (0 < L)]
    {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L / 2)) (L / 2)) :
    ∃ m : C(AddCircle L × Icc (-(L / 2)) (L / 2), (F →L[ℂ] F) × (F →L[ℂ] F)) →L[ℝ] GPFilament.OpMatrix F,
    (∀ a u u', (∀ p, u' p = u (p.1 + (a : AddCircle L), p.2)) → GPFilament.OpMatrix.IsTranslate L a (m u) (m u')) ∧
    ∀ (K : ℝ → ℝ → F →L[ℂ] F) (u : C(AddCircle L × Icc (-(L / 2)) (L / 2), (F →L[ℂ] F) × (F →L[ℂ] F))),
      (∀ h ∈ Icc (-(L / 2)) (L / 2), ContDiff ℝ 1 (K · h) ∧ Function.Periodic (K · h) L) →
      (∀ (s : ℝ) h, u ((s : AddCircle L), h) = (K s h, deriv (K · h) s)) →
      ∀ 𝒯 : C(AddCircle L, F) → C(AddCircle L, F),
        (∀ v (s : ℝ), 𝒯 v (s : AddCircle L) = ∫ h in (-(L / 2))..(L / 2), κ h • K s h (v ((s + h : ℝ) : AddCircle L))) →
        (m u).Represents 𝒯 :=
  GPFilament.OpMatrix.exists_integralOperator hκ

/-- C5: the symbol of the principal value convolution with `χ(h)/h` is bounded. -/
theorem cutoff_symbol_bounded {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : ∀ h, 1 / 4 ≤ |h| → χ h = 0) :
    ∃ C : ℝ, ∀ n : ℤ, |∫ h in (0 : ℝ)..(1 / 4), χ h * (Real.sin (2 * Real.pi * n * h) / h)| ≤ C :=
  GPFilament.cutoff_symbol_bounded hχ hs

/-- C5: the symbol of `log(1 - ∂²)^{1/2} ∂⁻¹ (1 - P₀)` is bounded. -/
theorem log_symbol_bounded (n : ℤ) (hn : n ≠ 0) : |Real.log (GPFilament.freqWeight n) / (2 * Real.pi * n)| ≤ 1 :=
  GPFilament.log_symbol_bounded n hn

/-- W3: Lemma 5.5. -/
theorem weighted_wave (m N : ℕ) (ρ : ℝ) : ∃ C : ℝ, ∀ {T M : ℝ} {F : ℝ³ → ℝ → ℝ} {S : Fin N → ℝ → Set ℝ³}, 0 < T →
    ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T) → (∀ ν, ∀ t ∈ Icc 0 T, S ν t ⊆ Metric.closedBall 0 ρ) →
    (∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry F) (univ ×ˢ Icc 0 T) (x, t)‖ ≤
      M * ((√(1 + ‖x‖ ^ 2) ^ 3)⁻¹ + ∑ ν, (S ν t).indicator 1 x)) →
    ∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤
      C * M * Real.log (2 + T) * (√(1 + ‖x‖ ^ 2))⁻¹ :=
  GPFilament.weighted_wave m N ρ

/-- L3: Lemma 8.3. -/
theorem radial_trace {w : ℝ → ℝ} (hw : IsVortexProfile w) {R c η : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hη : 0 < η) {f f' : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (hd : ∀ r ∈ Ioo 0 R, HasDerivAt f (f' r) r)
    (hi : IntervalIntegrable (fun r ↦ w r ^ 2 * f' r ^ 2 * r) volume 0 R) :
    c * ∫ r in (0 : ℝ)..R, w r ^ 2 / √(1 + r ^ 2) * f r ^ 2 * r ≤
      η * (∫ r in (0 : ℝ)..R, w r ^ 2 * f' r ^ 2 * r) + c ^ 2 / η * (∫ r in (0 : ℝ)..R, w r ^ 2 * f r ^ 2 * r)
        + c * (R * w R ^ 2 * f R ^ 2) :=
  GPFilament.radial_trace hw hR hc hη hf hd hi

/-- C1: the normal components of the derivative of the curve. -/
theorem chartNormal (u : GPFilament.ChartJet) (φ : ℝ) :
    GPFilament.chartNormal u φ = (u 2 - u 7 * u 1 + u 5 * φ, u 3 + u 7 * u 0 + u 6 * φ) := rfl

/-- C1: the right side of the constant-speed constraint. -/
theorem chartSpeedRhs (u : GPFilament.ChartJet) (φ lam : ℝ) :
    GPFilament.chartSpeedRhs u φ lam = u 5 * u 0 + u 6 * u 1 - 1
      + √(lam ^ 2 - (GPFilament.chartNormal u φ).1 ^ 2 - (GPFilament.chartNormal u φ).2 ^ 2) := rfl

/-- C1: the jets with small graph components and bounded background. -/
theorem chartDomain (L ρ R : ℝ) : GPFilament.chartDomain L ρ R =
    {u | ∀ x, (∀ i : Fin 8, i.val < 5 → |u x i| < ρ) ∧ ∀ i : Fin 8, 5 ≤ i.val → |u x i| < R} := rfl

/-- C1: the constant-speed constraint determines `f₃` and `λ`, as smooth maps in `C⁰` that commute with translations. -/
theorem constant_speed_chart {L R : ℝ} [Fact (0 < L)] (hR : 0 < R) :
    ∃ ρ₁ > 0, ∃ ρ > 0, ∃ C : ℝ, ∃ (φ : C(AddCircle L, GPFilament.ChartJet) → C(AddCircle L, ℝ)) (lam : C(AddCircle L, GPFilament.ChartJet) → ℝ),
      ContDiffOn ℝ ∞ φ (GPFilament.chartDomain L ρ R) ∧ ContDiffOn ℝ ∞ lam (GPFilament.chartDomain L ρ R) ∧
      GPFilament.TranslationEquivariant (GPFilament.chartDomain L ρ R) φ ∧ (∀ a, ∀ u ∈ GPFilament.chartDomain L ρ R, lam (GPFilament.translateCircle a u) = lam u) ∧
      ∀ u ∈ GPFilament.chartDomain L ρ R,
        (‖φ u‖ ≤ ρ₁ ∧ |lam u - 1| ≤ ρ₁) ∧
        (∀ x, (GPFilament.chartNormal (u x) (φ u x)).1 ^ 2 + (GPFilament.chartNormal (u x) (φ u x)).2 ^ 2 ≤ 1 / 4 ∧ 1 / 2 < lam u) ∧
        (∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ φ u s) (GPFilament.chartSpeedRhs (u s) (φ u s) (lam u)) s) ∧
        GPFilament.circleMean L (fun s ↦ φ u s) = GPFilament.circleMean L (fun s ↦ u s 4) ∧
        (∀ δ : ℝ, (∀ x, ∀ i : Fin 8, i.val < 5 → |u x i| ≤ δ) → ‖φ u‖ ≤ C * δ ∧ |lam u - 1| ≤ C * δ) ∧
        ∀ (φ' : C(AddCircle L, ℝ)) (lam' : ℝ), ‖φ'‖ ≤ ρ₁ → |lam' - 1| ≤ ρ₁ →
          (∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ φ' s) (GPFilament.chartSpeedRhs (u s) (φ' s) lam') s) →
          GPFilament.circleMean L (fun s ↦ φ' s) = GPFilament.circleMean L (fun s ↦ u s 4) → φ' = φ u ∧ lam' = lam u :=
  GPFilament.constant_speed_chart hR

/-- M1–M4: a radial source for one angular mode. -/
theorem isModeSource (p q A : ℝ) (f : ℝ → ℝ²) : GPFilament.IsModeSource p q A f ↔
    ContinuousOn f (Ioi 0) ∧ (∀ r ∈ Ioc (0 : ℝ) 1, ‖f r‖ ≤ A / r) ∧
      (∀ r, 1 ≤ r → |f r 0| ≤ A * r ^ (p - 2) ∧ |f r 1| ≤ A * r ^ q) ∧ ∃ R, ∀ r, R ≤ r → f r = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- M1–M4: a mode of a solution that is regular at the origin and of at most linear growth. -/
theorem isRegularMode (w : ℝ → ℝ) (k : ℕ) (σ : ℝ) (f u u' : ℝ → ℝ²) : GPFilament.IsRegularMode w k σ f u u' ↔
    GLSolvability.IsModeSolution w k σ (Ioi 0) f u u' ∧ u =O[𝓝[>] 0] (fun r ↦ r⁻¹) ∧ u =O[atTop] fun r ↦ r :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- M1: mode zero. -/
theorem zero_green {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, GPFilament.IsModeSource p q A f → GPFilament.IsRegularMode w 0 1 f u u' →
      ∃ c : ℝ, ∀ r, 0 < r → |u r 0 - c| ≤ C * A * ((1 + r) ^ p * (1 + Real.log (1 + r)) ^ 2) ∧ |u r 1| ≤ C * A * (1 + r) ^ q :=
  GPFilament.zero_green hw hp

/-- M2: mode one. -/
theorem translation_green {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ p) :
    ∃ C : ℝ, ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, GPFilament.IsModeSource p q A f → GPFilament.IsRegularMode w 1 1 f u u' →
      (1 ≤ p ∨ ∫ s in Ioi (0 : ℝ), w s ^ 2 * s * ⟪f s, GLSolvability.translationSol w s⟫_ℝ = 0) →
      ∃ c : ℝ, ∀ r, 0 < r →
        |(u r - c • GLSolvability.translationSol w r) 0| ≤ C * A * ((1 + r) ^ p * (1 + Real.log (1 + r))) ∧
        |(u r - c • GLSolvability.translationSol w r) 1| ≤ C * A * ((1 + r) ^ max q (p - 2) * (1 + Real.log (1 + r))) :=
  GPFilament.translation_green hw hp hq

/-- M3: the coefficient of the growing algebraic field. -/
theorem growthCoeff (w : ℝ → ℝ) (z₀ f : ℝ → ℝ²) :
    GPFilament.growthCoeff w z₀ f = ∫ s in Ioi (1 : ℝ), w s ^ 2 * s * ⟪f s, z₀ s⟫_ℝ := rfl

/-- M3: the modes from two on. -/
theorem higher_green {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k) {z z' : Fin 4 → ℝ → ℝ²} (hz : GLSolvability.IsHighModeBasis w k z z')
    (hs : GLSolvability.IsSymplecticBasis w z z' 1) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ p) :
    ∃ C : ℝ, ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, GPFilament.IsModeSource p q A f → GPFilament.IsRegularMode w k 1 f u u' → ∀ r, 0 < r →
      |(u r - (if (k : ℝ) ≤ p then GPFilament.growthCoeff w (z 0) f else 0) • z 1 r) 0| ≤ C * A * ((1 + r) ^ p * (1 + Real.log (1 + r))) ∧
      |(u r - (if (k : ℝ) ≤ p then GPFilament.growthCoeff w (z 0) f else 0) • z 1 r) 1| ≤ C * A * ((1 + r) ^ max q (p - 2) * (1 + Real.log (1 + r))) :=
  GPFilament.higher_green hw hk hz hs hp hq

/-- W6: all derivatives through order `m` are square integrable at each time, with norm at most `A`. -/
theorem hasSobolevBound (T : ℝ) (m : ℕ) (A : ℝ) (F : ℝ³ → ℝ → ℝ) : GPFilament.HasSobolevBound T m A F =
    (0 ≤ A ∧ ∀ k ≤ m, ∀ t ∈ Icc 0 T,
      Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (Function.uncurry F) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2) ∧
      ∫ x, ‖iteratedFDerivWithin ℝ k (Function.uncurry F) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2 ≤ A ^ 2) := rfl

/-- W6: a function with compact support is bounded by the `L²` norms of its first and second derivatives. -/
theorem sup_le_energy : ∃ C : ℝ, ∀ {h : ℝ³ → ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → ∀ x,
    |h x| ≤ C * (√(∫ y, ‖fderiv ℝ h y‖ ^ 2) + √(∫ y, ‖iteratedFDeriv ℝ 2 h y‖ ^ 2)) :=
  GPFilament.sup_le_energy

/-- W6: Lemma 7.5. -/
theorem global_wave_energy (m : ℕ) : ∃ C : ℝ, ∀ {T A : ℝ} {F : ℝ³ → ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T) → GPFilament.HasSobolevBound T (m + 3) A F →
      (∀ k, 1 ≤ k → k ≤ m + 1 → ∀ t ∈ Icc 0 T,
        Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2) ∧
        ∫ x, ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2 ≤ (C * (1 + T) * A) ^ 2) ∧
      ∀ k, k + 2 ≤ m → ∀ x, ∀ t ∈ Icc 0 T,
        ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff F)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ C * (1 + T) * A :=
  GPFilament.global_wave_energy m

/-- M4: all large modes with one constant. -/
theorem uniform_high_tail {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hq : q ≤ p) :
    ∃ (K : ℕ) (C : ℝ), ∀ k : ℕ, K ≤ k → ∀ σ : ℝ, σ ^ 2 = 1 → ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, GPFilament.IsModeSource p q A f → GPFilament.IsRegularMode w k σ f u u' →
      ∀ r, 0 < r → |u r 0| ≤ C * A * (r * (1 + r) ^ (p - 1)) ∧
        |u r 1| ≤ C * A * (k * (r * (1 + r) ^ (p - 3)) + r * (1 + r) ^ (q - 1)) :=
  GPFilament.uniform_high_tail hw hq

/-- M5: the density of the form on the block of mode `k`. -/
theorem blockDensity (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) (r : ℝ) : GPFilament.blockDensity w k α β r =
  (deriv α r ^ 2 + deriv β r ^ 2 + ((k ^ 2 + 1) * (α r ^ 2 + β r ^ 2) - 4 * k * (α r * β r)) / r ^ 2
    - (1 - w r ^ 2) * (α r ^ 2 + β r ^ 2) + 2 * w r ^ 2 * β r ^ 2) * r := rfl

/-- M5: the sum of squares relative to the translation field. -/
theorem blockSquares (w : ℝ → ℝ) (α β : ℝ → ℝ) (r : ℝ) : GPFilament.blockSquares w α β r =
  (deriv α r - logDeriv (fun s ↦ w s / s) r * α r) ^ 2 * r + (deriv β r - logDeriv (deriv w) r * β r) ^ 2 * r
    + 2 * (deriv w r * α r - w r / r * β r) ^ 2 / (w r * deriv w r) := rfl

/-- M5: the form on a block is a sum of squares, a part of the higher modes and a boundary term. -/
theorem planar_kernel {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    {C : ℝ} (h1 : ∀ r ∈ Ioc 0 R, |α r - β r| ≤ C * r) (h2 : k ≠ 1 → ∀ r ∈ Ioc 0 R, |α r| ≤ C * r) :
    IntervalIntegrable (GPFilament.blockDensity w k α β) volume 0 R ∧ IntervalIntegrable (GPFilament.blockSquares w α β) volume 0 R ∧
      ∫ r in (0 : ℝ)..R, GPFilament.blockDensity w k α β r = (∫ r in (0 : ℝ)..R, GPFilament.blockSquares w α β r)
        + (∫ r in (0 : ℝ)..R, ((k ^ 2 - 1) * (α r ^ 2 + β r ^ 2) - 4 * (k - 1) * (α r * β r)) / r)
        + R * (logDeriv (fun s ↦ w s / s) R * α R ^ 2 + logDeriv (deriv w) R * β R ^ 2) :=
  GPFilament.planar_kernel hw hk hR hα hβ h1 h2

/-- M5: the part of the higher modes is positive. -/
theorem higher_block_pos {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    ((k : ℝ) - 1) ^ 2 * (a ^ 2 + b ^ 2) ≤ (k ^ 2 - 1) * (a ^ 2 + b ^ 2) - 4 * (k - 1) * (a * b) :=
  GPFilament.higher_block_pos hk a b

/-- M5: the squares vanish only for a multiple of the translation field. -/
theorem blockSquares_eq_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} {α β : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (h : ∀ r ∈ Ioo 0 R, GPFilament.blockSquares w α β r = 0) : ∃ c : ℝ, ∀ r ∈ Ioo 0 R, α r = c * (w r / r) ∧ β r = c * deriv w r :=
  GPFilament.blockSquares_eq_zero hw hα hβ h

/-- S1: a smooth function on the circle `ℝ / Lℤ`. -/
theorem isSmoothPeriodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ) (f : ℝ → E) :
    GPFilament.IsSmoothPeriodic L f ↔ ContDiff ℝ ∞ f ∧ Function.Periodic f L :=
  ⟨fun h ↦ ⟨h.smooth, h.periodic⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- S1: the norm of `H^m(ℝ / Lℤ)`. -/
theorem circleNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : ℝ) (m : ℕ) (f : ℝ → E) :
    GPFilament.circleNorm L m f =
      √(∑ q ∈ Finset.range (m + 1), ∫ s in (0 : ℝ)..L, ‖iteratedDeriv q f s‖ ^ 2) := rfl

/-- S2: the tame bound on the circle for a bilinear map applied pointwise. -/
theorem circleNorm_bilin {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, ∀ (B : E →L[ℝ] F →L[ℝ] G) {f : ℝ → E} {g : ℝ → F},
      GPFilament.IsSmoothPeriodic L f → GPFilament.IsSmoothPeriodic L g →
      GPFilament.circleNorm L m (fun s ↦ B (f s) (g s)) ≤
        C * ‖B‖ * (GPFilament.circleNorm L m f * GPFilament.circleNorm L 1 g +
          GPFilament.circleNorm L 1 f * GPFilament.circleNorm L m g) :=
  GPFilament.circleNorm_bilin hL hm

/-- S2: the tame bound on the circle for a composition. -/
theorem circleNorm_comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) (R : ℝ) :
    ∃ C : ℝ, ∀ {U K : Set E} {Θ : E → F} {A : ℝ} {f : ℝ → E}, IsOpen U → K ⊆ U →
      ContDiffOn ℝ ∞ Θ U → (∀ j ≤ m, ∀ y ∈ K, ‖iteratedFDeriv ℝ j Θ y‖ ≤ A) →
      GPFilament.IsSmoothPeriodic L f → (∀ s, f s ∈ K) → GPFilament.circleNorm L 1 f ≤ R →
      GPFilament.circleNorm L m (fun s ↦ Θ (f s)) ≤ C * A * (1 + GPFilament.circleNorm L m f) :=
  GPFilament.circleNorm_comp hL hm R

/-- S1: the norm of `H^m(ℝ³)` for smooth functions. -/
theorem hNorm (m : ℕ) (f : ℝ³ → ℂ) : GPFilament.hNorm m f =
    √(∑ k ∈ Finset.range (m + 1), ∫ x, ‖iteratedFDeriv ℝ k f x‖ ^ 2) := rfl

/-- S1: the class `H^∞(ℝ³)`: smooth functions with all derivatives in `L²`. -/
theorem isSobolevSmooth (f : ℝ³ → ℂ) : GPFilament.IsSobolevSmooth f =
    (ContDiff ℝ ∞ f ∧ ∀ k, Integrable fun x ↦ ‖iteratedFDeriv ℝ k f x‖ ^ 2) := rfl

/-- S1: the derivative of order `k` in `(x, t)` on the slab `ℝ³ × [0, T]`. -/
theorem slabJet (T : ℝ) (k : ℕ) (F : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : GPFilament.slabJet T k F x t =
    iteratedFDerivWithin ℝ k (Function.uncurry F) (univ ×ˢ Icc 0 T) (x, t) := rfl

/-- S1: the squared `L²` norm in `x` of all derivatives of order `k`, bounded by `A` at every time. -/
theorem slabBound (T : ℝ) (k : ℕ) (A : ℝ) (F : ℝ³ → ℝ → ℂ) : GPFilament.SlabBound T k A F =
    (∀ t ∈ Icc 0 T, Integrable (fun x ↦ ‖GPFilament.slabJet T k F x t‖ ^ 2) ∧ ∫ x, ‖GPFilament.slabJet T k F x t‖ ^ 2 ≤ A) := rfl

/-- S1: the class of smooth functions on the slab with all derivatives in `(x, t)` in `L²`, uniformly in time. -/
theorem isSlabSobolev (T : ℝ) (F : ℝ³ → ℝ → ℂ) : GPFilament.IsSlabSobolev T F =
    (ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T) ∧ ∀ k, ∃ A, GPFilament.SlabBound T k A F) := rfl

/-- S1: the class of coefficients: smooth on the slab, with all derivatives bounded. -/
theorem isSlabBounded (T : ℝ) (a : ℝ³ → ℝ → ℂ) : GPFilament.IsSlabBounded T a =
    (ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T) ∧ ∀ k, ∃ A, ∀ x, ∀ t ∈ Icc 0 T, ‖GPFilament.slabJet T k a x t‖ ≤ A) := rfl

/-- S1: the embedding of `H²` in the bounded functions. -/
theorem sobolev_sup : ∃ C : ℝ, ∀ {f : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth f → ∀ x, ‖f x‖ ≤ C * GPFilament.hNorm 2 f :=
  GPFilament.sobolev_sup

/-- S1: the smooth class on the slab is complete. -/
theorem sobolev_scale {T : ℝ} (hT : 0 < T) {F : ℕ → ℝ³ → ℝ → ℂ} (hF : ∀ n, GPFilament.IsSlabSobolev T (F n))
    (hc : ∀ k, ∀ η > 0, ∃ N, ∀ n ≥ N, ∀ n' ≥ N, GPFilament.SlabBound T k η (F n - F n')) :
    ∃ G, GPFilament.IsSlabSobolev T G ∧ (∀ k, ∀ η > 0, ∃ N, ∀ n ≥ N, GPFilament.SlabBound T k η (F n - G)) ∧
      ∀ x, ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ F n x t) atTop (𝓝 (G x t)) :=
  GPFilament.sobolev_scale hT hF hc

/-- S1: smooth functions with compact support are dense, in every norm. -/
theorem sobolev_dense {f : ℝ³ → ℂ} (hf : GPFilament.IsSobolevSmooth f) (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ g : ℝ³ → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ GPFilament.hNorm m (f - g) ≤ η :=
  GPFilament.sobolev_dense hf m hη

/-- S2: products, with one factor in the lower norm. -/
theorem tame_products {m : ℕ} (hm : 5 ≤ m) : ∃ C : ℝ, ∀ {f g : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth f → GPFilament.IsSobolevSmooth g →
    GPFilament.IsSobolevSmooth (f * g) ∧ GPFilament.hNorm m (f * g) ≤ C * (GPFilament.hNorm m f * GPFilament.hNorm (m - 1) g + GPFilament.hNorm (m - 1) f * GPFilament.hNorm m g) :=
  GPFilament.tame_products hm

/-- S2: `H^m` is an algebra for `m ≥ 3`. -/
theorem sobolev_algebra {m : ℕ} (hm : 3 ≤ m) : ∃ C : ℝ, ∀ {f g : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth f → GPFilament.IsSobolevSmooth g →
    GPFilament.hNorm m (f * g) ≤ C * (GPFilament.hNorm m f * GPFilament.hNorm m g) :=
  GPFilament.sobolev_algebra hm

/-- S2: bounded coefficients act on `H^m`. -/
theorem sobolev_multiplier (m : ℕ) : ∃ C : ℝ, ∀ {a f : ℝ³ → ℂ} {A : ℝ}, ContDiff ℝ ∞ a → (∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k a x‖ ≤ A) →
    GPFilament.IsSobolevSmooth f → GPFilament.hNorm m (a * f) ≤ C * (A * GPFilament.hNorm m f) :=
  GPFilament.sobolev_multiplier m

/-- S2: products on the slab. -/
theorem slab_products {T : ℝ} (hT : 0 < T) {a F G : ℝ³ → ℝ → ℂ} (ha : GPFilament.IsSlabBounded T a) (hF : GPFilament.IsSlabSobolev T F) (hG : GPFilament.IsSlabSobolev T G) :
    GPFilament.IsSlabSobolev T (a * F) ∧ GPFilament.IsSlabSobolev T (F * G) ∧ GPFilament.IsSlabSobolev T (fun x t ↦ conj (F x t)) ∧ GPFilament.IsSlabBounded T F :=
  GPFilament.slab_products hT ha hF hG

/-- S4: `Φ` solves `i c Φ_t + ΔΦ + a Φ + b Φ̄ = F` on `ℝ³ × [0, T]`. -/
theorem isSchrodingerSolution (c T : ℝ) (a b F Φ : ℝ³ → ℝ → ℂ) : GPFilament.IsSchrodingerSolution c T a b F Φ =
    (∀ x, ∀ t ∈ Icc 0 T, Complex.I * c * derivWithin (Φ x) (Icc 0 T) t + (Δ (Φ · t)) x + a x t * Φ x t + b x t * conj (Φ x t) = F x t) := rfl

/-- S4: the energy estimate of the free equation in `H^m`. -/
theorem free_energy (m : ℕ) : ∃ C : ℝ, ∀ {c T : ℝ} {F Φ : ℝ³ → ℝ → ℂ}, 0 < c → 0 < T → GPFilament.IsSlabSobolev T F → GPFilament.IsSlabSobolev T Φ →
    GPFilament.IsSchrodingerSolution c T 0 0 F Φ → ∀ t ∈ Icc 0 T,
      GPFilament.hNorm m (Φ · t) ≤ C * (GPFilament.hNorm m (Φ · 0) + c⁻¹ * ∫ s in (0 : ℝ)..t, GPFilament.hNorm m (F · s)) :=
  GPFilament.free_energy m

/-- S4: the free equation in the smooth class. -/
theorem free_schrodinger {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {F : ℝ³ → ℝ → ℂ} (hF : GPFilament.IsSlabSobolev T F) {f : ℝ³ → ℂ} (hf : GPFilament.IsSobolevSmooth f) :
    ∃ Φ, GPFilament.IsSlabSobolev T Φ ∧ (∀ x, Φ x 0 = f x) ∧ GPFilament.IsSchrodingerSolution c T 0 0 F Φ :=
  GPFilament.free_schrodinger hc hT hF hf

/-- S4: the equation with bounded coefficients has a unique solution in the smooth class. -/
theorem schrodinger_evolution {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {a b F : ℝ³ → ℝ → ℂ} (ha : GPFilament.IsSlabBounded T a) (hb : GPFilament.IsSlabBounded T b)
    (hF : GPFilament.IsSlabSobolev T F) {f : ℝ³ → ℂ} (hf : GPFilament.IsSobolevSmooth f) :
    ∃ Φ, GPFilament.IsSlabSobolev T Φ ∧ (∀ x, Φ x 0 = f x) ∧ GPFilament.IsSchrodingerSolution c T a b F Φ ∧
      ∀ Ψ, GPFilament.IsSlabSobolev T Ψ → (∀ x, Ψ x 0 = f x) → GPFilament.IsSchrodingerSolution c T a b F Ψ → ∀ x, ∀ t ∈ Icc 0 T, Ψ x t = Φ x t :=
  GPFilament.schrodinger_evolution hc hT ha hb hF hf

/-- W7: Kirchhoff's solution depends smoothly on parameters, and derivatives in the parameters fall on the source. -/
theorem kirchhoff_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} (hU : Convex ℝ U) (hd : UniqueDiffOn ℝ U) {T : ℝ} (hT : 0 < T)
    {F : P → ℝ³ → ℝ → ℝ} (hF : ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ F z.1 z.2.1 z.2.2) (U ×ˢ univ ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ GPFilament.kirchhoff (F z.1) z.2.1 z.2.2) (U ×ˢ univ ×ˢ Icc 0 T) ∧
      ∀ a ∈ U, ∀ v x, ∀ t ∈ Icc 0 T, fderivWithin ℝ (fun a ↦ GPFilament.kirchhoff (F a) x t) U a v =
        GPFilament.kirchhoff (fun x t ↦ fderivWithin ℝ (fun a ↦ F a x t) U a v) x t :=
  GPFilament.kirchhoff_family hU hd hT hF

/-- W7: Proposition 7.6 for one source, the sum of a part with cubic decay and a part in Sobolev spaces. -/
theorem mixed_wave (m : ℕ) : ∃ C : ℝ, ∀ {T A B : ℝ} {F G : ℝ³ → ℝ → ℝ}, 0 < T → ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T) →
    ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ Icc 0 T) → GPFilament.HasCubicDecay T (m + 3) A F → GPFilament.HasSobolevBound T (m + 3) B G →
      (∀ k, 1 ≤ k → k ≤ m + 1 → ∀ t ∈ Icc 0 T,
        Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff (F + G))) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2) ∧
        ∫ x, ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff (F + G))) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2 ≤
          (C * (√(1 + T) * Real.log (2 + T) * A + (1 + T) * B)) ^ 2) ∧
      ∀ k, k + 2 ≤ m → ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.kirchhoff (F + G))) (univ ×ˢ Icc 0 T) (x, t)‖ ≤
        C * (Real.log (2 + T) * A + (1 + T) * B) :=
  GPFilament.mixed_wave m

/-- W8: the Newtonian potential of a density. -/
theorem newtonPotential (η : ℝ³ → ℝ) (x : ℝ³) : GPFilament.newtonPotential η x = (4 * Real.pi)⁻¹ * ∫ y, η y / ‖x - y‖ := rfl

/-- W8: Lemma 7.7 for a dipole source. -/
theorem dipole_wave {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (j : Fin 3) (m : ℕ) : ∃ C : ℝ, ∀ {T A : ℝ} {c : ℝ → ℝ}, 0 < T →
    ContDiffOn ℝ ∞ c (Icc 0 T) → (∀ b ≤ m + 1, ∀ t ∈ Icc 0 T, |iteratedDerivWithin b c (Icc 0 T) t| ≤ A) →
      let ψ := GPFilament.kirchhoff fun x t ↦ c t * fderiv ℝ (GPFilament.newtonPotential η) x (EuclideanSpace.single j 1)
      (∀ k, 1 ≤ k → k ≤ m + 1 → ∀ t ∈ Icc 0 T,
        Integrable (fun x ↦ ‖iteratedFDerivWithin ℝ k (Function.uncurry ψ) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2) ∧
        ∫ x, ‖iteratedFDerivWithin ℝ k (Function.uncurry ψ) (univ ×ˢ Icc 0 T) (x, t)‖ ^ 2 ≤ (C * √(1 + T) * A) ^ 2) ∧
      ∀ k, k + 2 ≤ m → ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry ψ) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ C * √(1 + T) * A :=
  GPFilament.dipole_wave hη hs j m

/-- I5: the orders of a field with its derivatives. -/
theorem hasOrder (w : ℝ → ℝ) (n : ℕ) (A a b : ℝ) (L : ℕ) (h : ℝ² → ℂ) : GPFilament.HasOrder w n A a b L h ↔
    (∀ k ≤ n, ∀ y, ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ k h y‖ ≤ A) ∧
    (∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ k (fun y ↦ (GLSolvability.psi w h y).re) y‖ ≤ A * ‖y‖ ^ (a - k) * (1 + Real.log ‖y‖) ^ L) ∧
    (∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ → ‖iteratedFDeriv ℝ k (fun y ↦ (GLSolvability.psi w h y).im) y‖ ≤ A * ‖y‖ ^ (b - k) * (1 + Real.log ‖y‖) ^ L) :=
  ⟨fun H ↦ ⟨H.core, H.phase, H.amplitude⟩, fun H ↦ ⟨H.1, H.2.1, H.2.2⟩⟩

/-- I5: the growth of the solutions that GLSolvability provides. -/
theorem hasLowGrowth (w : ℝ → ℝ) (φ : ℝ² → ℂ) : GPFilament.HasLowGrowth w φ =
    (∃ M : ℝ, ∀ y, 1 ≤ ‖y‖ → |(GLSolvability.psi w φ y).re| ≤ M * ‖y‖ ∧ |(GLSolvability.psi w φ y).im| ≤ M) := rfl

/-- I5: the real span of `iW, ∂₁W, ∂₂W`. -/
theorem kernelField (w : ℝ → ℝ) (a : ℝ) (b : ℝ²) (y : ℝ²) : GPFilament.kernelField w a b y =
    a * (Complex.I * GLSolvability.vortex w y) + fderiv ℝ (GLSolvability.vortex w) y b := rfl

/-- I5: the orders of a solution of low growth, with derivatives, after removal of finitely many fields. -/
theorem mode_green {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) : ∃ (N : ℕ) (Z κ : Fin N → ℝ² → ℂ), (p ≤ 1 → N = 0) ∧
    (∀ i, ContDiff ℝ ∞ (Z i) ∧ (∀ y, GLSolvability.linearizedOp w (Z i) y = 0) ∧ LocallyIntegrable (κ i)) ∧
    ∀ q : ℝ, q ≤ p → ∀ m : ℕ, ∃ (C : ℝ) (L : ℕ), ∀ {h φ : ℝ² → ℂ} {A : ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → GPFilament.HasOrder w (4 * m + 20) A (p - 2) q 0 h →
      (1 ≤ p ∨ GLSolvability.SatisfiesOrthogonality w h) → ContDiff ℝ ∞ φ → (∀ y, GLSolvability.linearizedOp w φ y = h y) → GPFilament.HasLowGrowth w φ →
      ∃ (a : ℝ) (b : ℝ²), GPFilament.HasOrder w m (C * A) p (max q (p - 2)) L (fun y ↦ φ y - ∑ i, (∫ z, ⟪κ i z, h z⟫_ℝ) • Z i y - GPFilament.kernelField w a b y) :=
  GPFilament.mode_green hw p

/-- I5: a source `iW(i g(r))` has a solution of the same form and the same order. -/
theorem radial_green {w : ℝ → ℝ} (hw : IsVortexProfile w) (q : ℝ) (m : ℕ) : ∃ C : ℝ, ∀ {h : ℝ² → ℂ} {g : ℝ → ℝ} {A : ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h →
    (∀ y, h y = Complex.I * GLSolvability.vortex w y * (Complex.I * g ‖y‖)) → GPFilament.HasOrder w (4 * m + 20) A 0 q 0 h →
    ∃ (φ : ℝ² → ℂ) (g' : ℝ → ℝ), ContDiff ℝ ∞ φ ∧ (∀ y, GLSolvability.linearizedOp w φ y = h y) ∧ GPFilament.HasLowGrowth w φ ∧
      (∀ y, φ y = Complex.I * GLSolvability.vortex w y * (Complex.I * g' ‖y‖)) ∧ GPFilament.HasOrder w m (C * A) 0 q 0 φ :=
  GPFilament.radial_green hw q m

/-- F1: an estimate in `H^m` for smooth solutions of the linear equation with zero initial value. -/
theorem hasLinearBound (c T : ℝ) (a b : ℝ³ → ℝ → ℂ) (m : ℕ) (A : ℝ) : GPFilament.HasLinearBound c T a b m A =
    (∀ {F Φ : ℝ³ → ℝ → ℂ} {B : ℝ}, GPFilament.IsSlabSobolev T F → GPFilament.IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) → GPFilament.IsSchrodingerSolution c T a b F Φ →
    (∀ t ∈ Icc 0 T, GPFilament.hNorm m (F · t) ≤ B) → ∀ t ∈ Icc 0 T, GPFilament.hNorm m (Φ · t) ≤ A * B) := rfl

/-- F1: an estimate in `H¹` gives one in `H^m`. -/
theorem higher_linear {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, ∀ {c T K A : ℝ} {a b : ℝ³ → ℝ → ℂ}, 0 < c → 0 < T → GPFilament.IsSlabBounded T a → GPFilament.IsSlabBounded T b →
    1 ≤ K → (∀ k ≤ m, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ k (a · t) x‖ ≤ K ∧ ‖iteratedFDeriv ℝ k (b · t) x‖ ≤ K) →
    1 ≤ A → GPFilament.HasLinearBound c T a b 1 A → GPFilament.HasLinearBound c T a b m (C * K ^ (m - 1) * A ^ m) :=
  GPFilament.higher_linear hm

/-- F3: the residual of the rescaled equation. -/
theorem rescaledResidual (c T : ℝ) (v : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : GPFilament.rescaledResidual c T v x t =
    Complex.I * c * derivWithin (v x) (Icc 0 T) t + (Δ (v · t)) x + (1 - ‖v x t‖ ^ 2) • v x t := rfl

/-- F3: near an approximate solution with small residual there is an exact smooth solution with the same initial value. -/
theorem nonlinear_ball {m : ℕ} (hm : 4 ≤ m) : ∃ C : ℝ, ∀ {c T K A r ρ : ℝ} {V : ℝ³ → ℝ → ℂ}, 0 < c → 0 < T → GPFilament.IsSlabBounded T V →
    1 ≤ K → (∀ k ≤ m, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ k (V · t) x‖ ≤ K) →
    GPFilament.IsSlabSobolev T (GPFilament.rescaledResidual c T V) → (∀ t ∈ Icc 0 T, GPFilament.hNorm m (GPFilament.rescaledResidual c T V · t) ≤ r) →
    1 ≤ A → GPFilament.HasLinearBound c T (fun x t ↦ 1 - 2 * ‖V x t‖ ^ 2) (fun x t ↦ -V x t ^ 2) m A →
    ρ ≤ 1 → 2 * A * r ≤ ρ → C * K * A * ρ ≤ 1 →
    ∃ Φ, GPFilament.IsSlabSobolev T Φ ∧ (∀ x, Φ x 0 = 0) ∧ (∀ t ∈ Icc 0 T, GPFilament.hNorm m (Φ · t) ≤ ρ) ∧
      ∀ x, ∀ t ∈ Icc 0 T, GPFilament.rescaledResidual c T (V + Φ) x t = 0 :=
  GPFilament.nonlinear_ball hm

/-- I4: the sources are the smooth functions with compact support. -/
theorem planarSource (h : ℝ² → ℂ) : h ∈ GPFilament.planarSource ↔ ContDiff ℝ ∞ h ∧ HasCompactSupport h := Iff.rfl

/-- I4: Lemma 6.1, one linear right inverse for each degree, with its bounds and its smooth dependence on parameters. -/
theorem polynomial_inverse {w : ℝ → ℝ} (hw : GPFilament.IsVortexProfile w) (p : ℕ) : ∃ 𝒦 : GPFilament.planarSource →ₗ[ℝ] (ℝ² → ℂ),
    (∀ h, ContDiff ℝ ∞ (𝒦 h) ∧ (∀ y, GLSolvability.linearizedOp w (𝒦 h) y = (h : ℝ² → ℂ) y) ∧ 𝒦 h 0 = 0 ∧
      ∫ y in Metric.ball 0 2, ⟪𝒦 h y, Complex.I * GLSolvability.vortex w y⟫_ℝ = 0) ∧
    (∀ q : ℝ, q ≤ p → ∀ m : ℕ, ∃ (C : ℝ) (L : ℕ), ∀ (h : GPFilament.planarSource) (A : ℝ), GPFilament.HasOrder w (4 * m + 20) A (p - 2) q 0 h →
      (1 ≤ p ∨ GLSolvability.SatisfiesOrthogonality w h) → GPFilament.HasOrder w m (C * A) p (max q (p - 2)) L (𝒦 h)) ∧
    (∀ (q : ℝ) (m : ℕ), ∃ C : ℝ, ∀ (h : GPFilament.planarSource) (g : ℝ → ℝ) (A : ℝ), (∀ y, (h : ℝ² → ℂ) y = Complex.I * GLSolvability.vortex w y * (Complex.I * g ‖y‖)) →
      GPFilament.HasOrder w (4 * m + 20) A 0 q 0 h → GPFilament.HasOrder w m (C * A) 0 q 0 (𝒦 h) ∧
        ∃ g' : ℝ → ℝ, ∀ y, 𝒦 h y = Complex.I * GLSolvability.vortex w y * (Complex.I * g' ‖y‖)) ∧
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {R : ℝ} {H : P → GPFilament.planarSource}, Convex ℝ U → UniqueDiffOn ℝ U →
      ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ (H z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ) → (∀ a ∈ U, ∀ y, R ≤ ‖y‖ → (H a : ℝ² → ℂ) y = 0) →
      ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ 𝒦 (H z.1) z.2) (U ×ˢ univ) ∧
        ∀ a ∈ U, ∀ (v : P) (H' : GPFilament.planarSource), (∀ y, (H' : ℝ² → ℂ) y = fderivWithin ℝ (fun a ↦ (H a : ℝ² → ℂ) y) U a v) →
          ∀ y, fderivWithin ℝ (fun a ↦ 𝒦 (H a) y) U a v = 𝒦 H' y :=
  GPFilament.polynomial_inverse hw p

/-- S6: multiplication by a function on `L²(ℝ³)`; zero if the product is not in `L²`. -/
theorem mulL2 (g : ℝ³ → ℂ) (φ : Lp ℂ 2 (volume : Measure ℝ³)) : GPFilament.mulL2 g φ =
    open Classical in if h : MemLp (fun x ↦ g x * φ x) 2 volume then h.toLp else 0 := rfl

/-- S6: the Fourier multiplier with symbol `g` on `L²(ℝ³)`. -/
theorem fourierMul (g : ℝ³ → ℂ) (φ : Lp ℂ 2 (volume : Measure ℝ³)) :
    GPFilament.fourierMul g φ = 𝓕⁻ (GPFilament.mulL2 g (𝓕 φ)) := rfl

/-- S6: the inclusion of `H¹(ℝ³)` in `L²(ℝ³)`. -/
theorem sobolevToL2 (f : H^{1}(ℝ³)) : GPFilament.sobolevToL2 f =
    GPFilament.fourierMul (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) f.toLp := rfl

/-- S6: the group `e^{itΔ/c}` on `L²(ℝ³)`. -/
theorem schrodingerFlow (c t : ℝ) (φ : Lp ℂ 2 (volume : Measure ℝ³)) : GPFilament.schrodingerFlow c t φ =
    GPFilament.fourierMul (fun ξ ↦ Complex.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * t / c : ℝ) * Complex.I)) φ := rfl

/-- S6: Duhamel's formula for `i c Φ_t + ΔΦ + a Φ + b Φ̄ = F`, `Φ(0) = 0`. -/
theorem isMildSolution (c T : ℝ) (a b : ℝ³ → ℝ → ℂ) (F Φ : ℝ → H^{1}(ℝ³)) : GPFilament.IsMildSolution c T a b F Φ =
    (∀ t ∈ Icc 0 T, GPFilament.sobolevToL2 (Φ t) = ∫ s in 0..t, GPFilament.schrodingerFlow c (t - s) ((Complex.I / c : ℂ) •
    (GPFilament.mulL2 (a · s) (GPFilament.sobolevToL2 (Φ s)) + GPFilament.mulL2 (b · s) (star (GPFilament.sobolevToL2 (Φ s))) - GPFilament.sobolevToL2 (F s)))) := rfl

/-- The inclusion does not change the distribution. -/
theorem sobolevToL2_toDistr (f : H^{1}(ℝ³)) : (GPFilament.sobolevToL2 f : 𝓢'(ℝ³, ℂ)) = f.toDistr :=
  GPFilament.sobolevToL2_toDistr f

/-- S6: an integrated `H¹` estimate for smooth solutions extends to all forcings in `L¹(0, T; H¹)`, with a unique mild solution. -/
theorem rough_forcing {c T A K : ℝ} (hc : 0 < c) (hT : 0 < T) (hA : 0 ≤ A) {a b : ℝ³ → ℝ → ℂ} (ha : GPFilament.IsSlabBounded T a) (hb : GPFilament.IsSlabBounded T b)
    (h : ∀ {F Φ : ℝ³ → ℝ → ℂ}, GPFilament.IsSlabSobolev T F → GPFilament.IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) → GPFilament.IsSchrodingerSolution c T a b F Φ →
      ∀ t ∈ Icc 0 T, GPFilament.hNorm 1 (Φ · t) ≤ A * ∫ s in 0..t, Real.exp (K * (t - s)) * GPFilament.hNorm 1 (F · s))
    {F : ℝ → H^{1}(ℝ³)} (hF : IntervalIntegrable F volume 0 T) :
    ∃ Φ : ℝ → H^{1}(ℝ³), ContinuousOn Φ (Icc 0 T) ∧ GPFilament.IsMildSolution c T a b F Φ ∧
      (∀ t ∈ Icc 0 T, ‖Φ t‖ ≤ 2 * Real.pi * A * ∫ s in 0..t, Real.exp (K * (t - s)) * ‖F s‖) ∧
      ∀ Ψ : ℝ → H^{1}(ℝ³), ContinuousOn Ψ (Icc 0 T) → GPFilament.IsMildSolution c T a b F Ψ → EqOn Ψ Φ (Icc 0 T) :=
  GPFilament.rough_forcing hc hT hA ha hb h hF

/-- S6 for essentially bounded forcings. -/
theorem rough_forcing_sup {c T A K B : ℝ} (hc : 0 < c) (hT : 0 < T) (hA : 0 ≤ A) (hK : 0 ≤ K) {a b : ℝ³ → ℝ → ℂ} (ha : GPFilament.IsSlabBounded T a) (hb : GPFilament.IsSlabBounded T b)
    (h : ∀ {F Φ : ℝ³ → ℝ → ℂ}, GPFilament.IsSlabSobolev T F → GPFilament.IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) → GPFilament.IsSchrodingerSolution c T a b F Φ →
      ∀ t ∈ Icc 0 T, GPFilament.hNorm 1 (Φ · t) ≤ A * ∫ s in 0..t, Real.exp (K * (t - s)) * GPFilament.hNorm 1 (F · s))
    {F : ℝ → H^{1}(ℝ³)} (hF : AEStronglyMeasurable F (volume.restrict (Icc 0 T))) (hB : ∀ᵐ t ∂volume.restrict (Icc 0 T), ‖F t‖ ≤ B) :
    ∃ Φ : ℝ → H^{1}(ℝ³), ContinuousOn Φ (Icc 0 T) ∧ GPFilament.IsMildSolution c T a b F Φ ∧
      (∀ t ∈ Icc 0 T, ‖Φ t‖ ≤ 2 * Real.pi * A * T * Real.exp (K * T) * B) ∧
      ∀ Ψ : ℝ → H^{1}(ℝ³), ContinuousOn Ψ (Icc 0 T) → GPFilament.IsMildSolution c T a b F Ψ → EqOn Ψ Φ (Icc 0 T) :=
  GPFilament.rough_forcing_sup hc hT hA hK ha hb h hF hB

/-- F2: the classes of the slab are invariant under dilation in space. -/
theorem slab_scale {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {F : ℝ³ → ℝ → ℂ} :
    (GPFilament.IsSlabSobolev T F → GPFilament.IsSlabSobolev T (fun x t ↦ F (ε • x) t)) ∧ (GPFilament.IsSlabBounded T F → GPFilament.IsSlabBounded T (fun x t ↦ F (ε • x) t)) :=
  GPFilament.slab_scale hε hT

/-- F2: a derivative of order `k` scales in `L²` with `ε ^ (k - 3/2)`. -/
theorem scaled_jet {ε : ℝ} (hε : 0 < ε) {f : ℝ³ → ℂ} (hf : GPFilament.IsSobolevSmooth f) (k : ℕ) :
    √(∫ x, ‖iteratedFDeriv ℝ k (fun y ↦ f (ε • y)) x‖ ^ 2) = ε ^ ((k : ℝ) - 3 / 2) * √(∫ x, ‖iteratedFDeriv ℝ k f x‖ ^ 2) :=
  GPFilament.scaled_jet hε hf k

/-- F2: the residual of `V(X, t) = u(εX, t)` is the dilated residual of `u`, and its norm loses `ε ^ (-3/2)`. -/
theorem scaled_residual {ε T : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T) {u : ℝ³ → ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (univ ×ˢ Icc 0 T)) :
    (∀ x, ∀ t ∈ Icc 0 T, GPFilament.rescaledResidual (ε ^ 2 * |Real.log ε|) T (fun y s ↦ u (ε • y) s) x t = GPFilament.gpResidual ε T u (ε • x) t) ∧
      ∀ (m : ℕ), ∀ t ∈ Icc 0 T, GPFilament.IsSobolevSmooth (GPFilament.gpResidual ε T u · t) →
        GPFilament.hNorm m (GPFilament.rescaledResidual (ε ^ 2 * |Real.log ε|) T (fun y s ↦ u (ε • y) s) · t) ≤ ε ^ (-(3 / 2) : ℝ) * GPFilament.hNorm m (GPFilament.gpResidual ε T u · t) :=
  GPFilament.scaled_residual hε hε₁ hT hu

/-- C3: the unit vector in the direction of the normal part of `r`. -/
theorem normalPart (T r : ℝ³) : GPFilament.normalPart T r =
    ‖r - ⟪T, r⟫_ℝ • T‖⁻¹ • (r - ⟪T, r⟫_ℝ • T) := rfl

/-- C3: the connection `⟨∂_s ẽ, T × ẽ⟩` of the projected reference field `ẽ = normalPart T r`. -/
theorem projectedConnection (T r : ℝ → ℝ³) (s : ℝ) : GPFilament.projectedConnection T r s =
    ⟪deriv (fun s ↦ GPFilament.normalPart (T s) (r s)) s, T s ×ₑ GPFilament.normalPart (T s) (r s)⟫_ℝ := rfl

/-- C3: the first vector of the periodic frame with constant connection along `T`, with reference field `r`. -/
theorem periodicFrame₁ (L : ℝ) (T r : ℝ → ℝ³) (s : ℝ) : GPFilament.periodicFrame₁ L T r s =
    Real.cos (GPFilament.meanPrimitive L (GPFilament.projectedConnection T r) s) • GPFilament.normalPart (T s) (r s)
    - Real.sin (GPFilament.meanPrimitive L (GPFilament.projectedConnection T r) s) • (T s ×ₑ GPFilament.normalPart (T s) (r s)) := rfl

/-- C3: the second vector of the frame. -/
theorem periodicFrame₂ (L : ℝ) (T r : ℝ → ℝ³) (s : ℝ) : GPFilament.periodicFrame₂ L T r s =
    T s ×ₑ GPFilament.periodicFrame₁ L T r s := rfl

/-- C3: the frame is smooth, periodic, orthonormal and oriented, and its connection is constant. A reference field that already has
these properties is not changed. -/
theorem periodicFrame_spec {L : ℝ} (hL : 0 < L) {T r : ℝ → ℝ³} (hT : GPFilament.IsSmoothPeriodic L T) (hr : GPFilament.IsSmoothPeriodic L r)
    (hT1 : ∀ s, ‖T s‖ = 1) (hTr : ∀ s, T s ×ₑ r s ≠ 0) :
    GPFilament.IsSmoothPeriodic L (GPFilament.periodicFrame₁ L T r) ∧ GPFilament.IsSmoothPeriodic L (GPFilament.periodicFrame₂ L T r) ∧
      (∀ s, Orthonormal ℝ ![T s, GPFilament.periodicFrame₁ L T r s, GPFilament.periodicFrame₂ L T r s]) ∧
      (∀ s, GPFilament.periodicFrame₁ L T r s ×ₑ GPFilament.periodicFrame₂ L T r s = T s) ∧
      (∀ s, ⟪deriv (GPFilament.periodicFrame₁ L T r) s, GPFilament.periodicFrame₂ L T r s⟫_ℝ = GPFilament.circleMean L (GPFilament.projectedConnection T r)) ∧
      ((∀ s, ‖r s‖ = 1 ∧ ⟪T s, r s⟫_ℝ = 0) → (∀ s s', ⟪deriv r s, T s ×ₑ r s⟫_ℝ = ⟪deriv r s', T s' ×ₑ r s'⟫_ℝ) →
        GPFilament.periodicFrame₁ L T r = r) :=
  GPFilament.periodicFrame_spec hL hT hr hT1 hTr

/-- C3: the values `(T, ∂_s T, r, ∂_s r)` at a point. -/
theorem frameJetSpace : GPFilament.FrameJet = EuclideanSpace ℝ (Fin 4 × Fin 3) := rfl

/-- C3: the jet of two vector fields. -/
theorem frameJet (T r : ℝ → ℝ³) (s : ℝ) : GPFilament.frameJet T r s =
    WithLp.toLp 2 fun p ↦ ![T s, deriv T s, r s, deriv r s] p.1 p.2 := rfl

/-- C3: the part `(T, r)` of a jet spans a plane. -/
theorem frameDomain (L : ℝ) : GPFilament.frameDomain L =
    {u | ∀ x, (WithLp.toLp 2 fun i ↦ u x (0, i) : ℝ³) ×ₑ (WithLp.toLp 2 fun i ↦ u x (2, i)) ≠ 0} := rfl

/-- C3: the frame and its connection are smooth maps in `C⁰` of the jet and commute with translations; so S5 gives Lemma 4.2. -/
theorem tame_frame {L : ℝ} [Fact (0 < L)] :
    ∃ (𝔈 : C(AddCircle L, GPFilament.FrameJet) → C(AddCircle L, ℝ³)) (𝔠 : C(AddCircle L, GPFilament.FrameJet) → ℝ),
      ContDiffOn ℝ ∞ 𝔈 (GPFilament.frameDomain L) ∧ ContDiffOn ℝ ∞ 𝔠 (GPFilament.frameDomain L) ∧
      GPFilament.TranslationEquivariant (GPFilament.frameDomain L) 𝔈 ∧ (∀ a, ∀ u ∈ GPFilament.frameDomain L, 𝔠 (GPFilament.translateCircle a u) = 𝔠 u) ∧
      ∀ {T r : ℝ → ℝ³}, GPFilament.IsSmoothPeriodic L T → GPFilament.IsSmoothPeriodic L r → (∀ s, ‖T s‖ = 1) → (∀ s, T s ×ₑ r s ≠ 0) →
        GPFilament.toCircle L (GPFilament.frameJet T r) ∈ GPFilament.frameDomain L ∧ 𝔈 (GPFilament.toCircle L (GPFilament.frameJet T r)) = GPFilament.toCircle L (GPFilament.periodicFrame₁ L T r) ∧
          𝔠 (GPFilament.toCircle L (GPFilament.frameJet T r)) = GPFilament.circleMean L (GPFilament.projectedConnection T r) :=
  GPFilament.tame_frame

/-- C4: the divided difference `(c(s + h) - c(s)) / h`, written as an average of `c'`, so that it is defined at `h = 0` too. -/
theorem dividedDiff (c : ℝ → ℝ³) (s h : ℝ) : GPFilament.dividedDiff c s h =
    ∫ r in (0 : ℝ)..1, deriv c (s + r * h) := rfl

/-- C4: the derivative of `dividedDiff c s` in `h`. -/
theorem dividedDiffDeriv (c : ℝ → ℝ³) (s h : ℝ) : GPFilament.dividedDiffDeriv c s h =
    ∫ r in (0 : ℝ)..1, r • deriv (deriv c) (s + r * h) := rfl

/-- C4: the divided difference is a quotient. -/
theorem dividedDiff_eq {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) : h • GPFilament.dividedDiff c s h = c (s + h) - c s :=
  GPFilament.dividedDiff_eq hc s h

/-- C4: the derivative of the divided difference. -/
theorem hasDerivAt_dividedDiff {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (s h : ℝ) :
    HasDerivAt (GPFilament.dividedDiff c s) (GPFilament.dividedDiffDeriv c s h) h :=
  GPFilament.hasDerivAt_dividedDiff hc s h

/-- C4: the function `G = Q × Q_h / |Q|³` of the divided difference `Q` of a curve. -/
theorem fieldNumerator (c : ℝ → ℝ³) (s h : ℝ) : GPFilament.fieldNumerator c s h =
    (‖GPFilament.dividedDiff c s h‖ ^ 3)⁻¹ • (GPFilament.dividedDiff c s h ×ₑ GPFilament.dividedDiffDeriv c s h) := rfl

/-- C4: the variation `𝒥` of `G` in the direction `X`. -/
theorem fieldVariation (c X : ℝ → ℝ³) (s h : ℝ) : GPFilament.fieldVariation c X s h =
    (‖GPFilament.dividedDiff c s h‖ ^ 3)⁻¹ • (GPFilament.dividedDiff X s h ×ₑ GPFilament.dividedDiffDeriv c s h + GPFilament.dividedDiff c s h ×ₑ GPFilament.dividedDiffDeriv X s h)
    - (3 * ⟪GPFilament.dividedDiff c s h, GPFilament.dividedDiff X s h⟫_ℝ * (‖GPFilament.dividedDiff c s h‖ ^ 5)⁻¹) • (GPFilament.dividedDiff c s h ×ₑ GPFilament.dividedDiffDeriv c s h) := rfl

/-- C4: the integrand of the finite part in divided differences. It is bounded, so the finite part converges absolutely. -/
theorem finitePartIntegrand_eq {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³} (h : GPFilament.IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    (∀ r, r ≠ 0 → |r| ≤ L / 2 → GPFilament.finitePartIntegrand γ s t r = |r|⁻¹ • (GPFilament.fieldNumerator (γ · t) s r - GPFilament.fieldNumerator (γ · t) s 0)) ∧
      IntervalIntegrable (GPFilament.finitePartIntegrand γ s t) volume (-(L / 2)) (L / 2) :=
  GPFilament.finitePartIntegrand_eq hL h ht s

/-- C4: the values `(c', c'', c''')` of a curve at a point. -/
theorem fieldJetSpace : GPFilament.FieldJet = EuclideanSpace ℝ (Fin 3 × Fin 3) := rfl

/-- C4: the first three derivatives of a curve at a point. -/
theorem fieldJet (c : ℝ → ℝ³) (s : ℝ) : GPFilament.fieldJet c s =
    WithLp.toLp 2 fun p ↦ iteratedDeriv (p.1 + 1) c s p.2 := rfl

/-- C4: the jets whose divided differences do not vanish on half a period: an open condition in `C⁰`. -/
theorem fieldDomain (L : ℝ) : GPFilament.fieldDomain L =
    {u | ∀ (x : AddCircle L), ∀ h ∈ Icc (-(L / 2)) (L / 2),
    ∫ r in (0 : ℝ)..1, (WithLp.toLp 2 fun i ↦ u (x + ((r * h : ℝ) : AddCircle L)) (0, i) : ℝ³) ≠ 0} := rfl

/-- C4: the finite part is a smooth map in `C⁰` of three derivatives of the curve; it commutes with translations, and its derivative is
the differentiated integral. -/
theorem finite_part_variation {L : ℝ} [Fact (0 < L)] :
    ∃ 𝔑 : C(AddCircle L, GPFilament.FieldJet) → C(AddCircle L, ℝ³),
      IsOpen (GPFilament.fieldDomain L) ∧ ContDiffOn ℝ ∞ 𝔑 (GPFilament.fieldDomain L) ∧ GPFilament.TranslationEquivariant (GPFilament.fieldDomain L) 𝔑 ∧
      ∀ {c : ℝ → ℝ³}, GPFilament.IsSmoothPeriodic L c → (∀ s h, h ∈ Icc (-(L / 2)) (L / 2) → GPFilament.dividedDiff c s h ≠ 0) →
        GPFilament.toCircle L (GPFilament.fieldJet c) ∈ GPFilament.fieldDomain L ∧
        𝔑 (GPFilament.toCircle L (GPFilament.fieldJet c)) = GPFilament.toCircle L (fun s ↦ ∫ h in (-(L / 2))..(L / 2), |h|⁻¹ • (GPFilament.fieldNumerator c s h - GPFilament.fieldNumerator c s 0)) ∧
        ∀ {X : ℝ → ℝ³}, GPFilament.IsSmoothPeriodic L X → fderiv ℝ 𝔑 (GPFilament.toCircle L (GPFilament.fieldJet c)) (GPFilament.toCircle L (GPFilament.fieldJet X)) =
          GPFilament.toCircle L fun s ↦ ∫ h in (-(L / 2))..(L / 2), |h|⁻¹ • (GPFilament.fieldVariation c X s h - GPFilament.fieldVariation c X s 0) :=
  GPFilament.finite_part_variation

/-- C4: the integrand of the variation as the paper writes it (`exact-DN-formula`), for a variation that keeps the speed constant in `s`. -/
theorem fieldVariation_eq {L lam μ : ℝ} (hlam : 0 < lam) {c X : ℝ → ℝ³} (hc : GPFilament.IsSmoothPeriodic L c) (hX : GPFilament.IsSmoothPeriodic L X)
    (hs : ∀ s, ‖deriv c s‖ = lam) (hμ : ∀ s, ⟪lam⁻¹ • deriv c s, deriv X s⟫_ℝ = μ) (s : ℝ) {h : ℝ} (hh : c (s + h) ≠ c s) :
    let R := c s - c (s + h)
    let δX := X s - X (s + h)
    let τ := lam⁻¹ • deriv c s
    let K := (lam ^ 2)⁻¹ • deriv (deriv c) s
    let τ' := lam⁻¹ • (deriv X s - μ • τ)
    let K' := (lam ^ 2)⁻¹ • deriv (deriv X) s - (2 * μ / lam) • K
    |h|⁻¹ • (GPFilament.fieldVariation c X s h - GPFilament.fieldVariation c X s 0) =
      (‖R‖ ^ 3)⁻¹ • (deriv X (s + h) ×ₑ R) + (‖R‖ ^ 3)⁻¹ • (deriv c (s + h) ×ₑ δX)
        - (3 * ⟪R, δX⟫_ℝ * (‖R‖ ^ 5)⁻¹) • (deriv c (s + h) ×ₑ R) - (2 * |h|)⁻¹ • (τ' ×ₑ K + τ ×ₑ K') :=
  GPFilament.fieldVariation_eq hlam hc hX hs hμ s hh

/-- C7: a closed curve of constant speed with a periodic frame of constant connection. -/
theorem isFramedLoop (L lam 𝔞 : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) : GPFilament.IsFramedLoop L lam 𝔞 Γ e₁ e₂ ↔
    GPFilament.IsFramedCurve lam Γ e₁ e₂ ∧ Function.Periodic Γ L ∧ Function.Periodic e₁ L ∧ Function.Periodic e₂ L ∧
      ∀ s, GPFilament.frameConnection e₁ e₂ s = 𝔞 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- C7: the tangential component of the lift of a normal field that keeps the speed constant. -/
theorem liftComponent (L lam : ℝ) (Γ Y : ℝ → ℝ³) : GPFilament.liftComponent L lam Γ Y =
    GPFilament.meanPrimitive L fun s ↦ ⟪deriv (deriv Γ) s, Y s⟫_ℝ / lam := rfl

/-- C7: the constant-speed lift of a normal field. -/
theorem constantSpeedLift (L lam : ℝ) (Γ Y : ℝ → ℝ³) (s : ℝ) : GPFilament.constantSpeedLift L lam Γ Y s =
    Y s + (GPFilament.liftComponent L lam Γ Y s / lam) • deriv Γ s := rfl

/-- C7: the finite part of the Biot–Savart field of a loop. -/
theorem loopField (L : ℝ) (Γ : ℝ → ℝ³) (s : ℝ) : GPFilament.loopField L Γ s =
    ∫ h in (-(L / 2))..(L / 2), |h|⁻¹ • (GPFilament.fieldNumerator Γ s h - GPFilament.fieldNumerator Γ s 0) := rfl

/-- C7: its tangential component. -/
theorem tangentialField (L lam : ℝ) (Γ : ℝ → ℝ³) (s : ℝ) : GPFilament.tangentialField L lam Γ s =
    ⟪GPFilament.loopField L Γ s, lam⁻¹ • deriv Γ s⟫_ℝ := rfl

/-- C7: a background consists of the loop, its frame and their time derivatives. -/
theorem background (c e₁ e₂ c' e₁' e₂' : ℝ → ℝ³) (b : GPFilament.Background) :
    b = ⟨c, e₁, e₂, c', e₁', e₂'⟩ ↔ b.c = c ∧ b.e₁ = e₁ ∧ b.e₂ = e₂ ∧ b.c' = c' ∧ b.e₁' = e₁' ∧ b.e₂' = e₂' := by
  cases b; simp

/-- C7: smooth periodic backgrounds of unit speed with constant connection. -/
theorem Background.isSmooth (L 𝔞 : ℝ) (b : GPFilament.Background) : b.IsSmooth L 𝔞 ↔
    GPFilament.IsFramedLoop L 1 𝔞 b.c b.e₁ b.e₂ ∧ GPFilament.IsSmoothPeriodic L b.c' ∧ GPFilament.IsSmoothPeriodic L b.e₁' ∧
      GPFilament.IsSmoothPeriodic L b.e₂' :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- C7: the graph over the background. -/
theorem Background.graph (b : GPFilament.Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (s : ℝ) :
    b.graph f g s = b.c s + g s • deriv b.c s + f s 0 • b.e₁ s + f s 1 • b.e₂ s := rfl

/-- C7: the velocity of the graph that comes from the motion of the background. -/
theorem Background.drift (b : GPFilament.Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (s : ℝ) :
    b.drift f g s = b.c' s + g s • deriv b.c' s + f s 0 • b.e₁' s + f s 1 • b.e₂' s := rfl

/-- C7: the tangential component and the speed that belong to a normal graph. -/
theorem Background.isChart (L ρ₁ : ℝ) (b : GPFilament.Background) (f : ℝ → ℝ²) (β : ℝ) (g : ℝ → ℝ) (lam : ℝ) : b.IsChart L ρ₁ f β g lam ↔
    (ContDiff ℝ ∞ f ∧ Function.Periodic f L) ∧ GPFilament.IsSmoothPeriodic L g ∧ GPFilament.circleMean L g = β ∧
      ((∀ s, |g s| ≤ ρ₁) ∧ |lam - 1| ≤ ρ₁) ∧ ∀ s, ‖deriv (b.graph f g) s‖ = lam :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- C7: the normal velocity of a loop of constant speed. -/
theorem loopVelocity (L δ 𝔠 lam : ℝ) (Γ : ℝ → ℝ³) (s : ℝ) : GPFilament.loopVelocity L δ 𝔠 lam Γ s =
    ((1 + δ * (Real.log (L * lam) + 𝔠)) * (lam ^ 3)⁻¹) • (deriv Γ s ×ₑ deriv (deriv Γ) s)
      + δ • (GPFilament.loopField L Γ s - (GPFilament.tangentialField L lam Γ s / lam) • deriv Γ s) := rfl

/-- C7: the velocity relative to the background. -/
theorem relativeVelocity (L δ 𝔠 lam : ℝ) (b : GPFilament.Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (s : ℝ) :
    GPFilament.relativeVelocity L δ 𝔠 lam b f g s =
      GPFilament.constantSpeedLift L lam (b.graph f g) (GPFilament.loopVelocity L δ 𝔠 lam (b.graph f g)) s - b.drift f g s := rfl

/-- C7: the reduced vector field. -/
theorem reducedField (L δ 𝔠 lam : ℝ) (b : GPFilament.Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) : GPFilament.reducedField L δ 𝔠 lam b f g =
    (fun s ↦ !₂[⟪GPFilament.relativeVelocity L δ 𝔠 lam b f g s, b.e₁ s⟫_ℝ, ⟪GPFilament.relativeVelocity L δ 𝔠 lam b f g s, b.e₂ s⟫_ℝ],
      GPFilament.circleMean L fun s ↦ ⟪GPFilament.relativeVelocity L δ 𝔠 lam b f g s, deriv b.c s⟫_ℝ) := rfl

/-- C7: the first derivatives of a function at a point. -/
theorem derivs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (g : ℝ → E) (s : ℝ) :
    GPFilament.derivs n g s = fun i : Fin n ↦ iteratedDeriv i g s := rfl

/-- C7: the spaces of jets. -/
theorem jetSpaces : GPFilament.StateJet = ((Fin 9 → ℝ²) × ℝ) ∧ GPFilament.BackgroundJet = ((Fin 11 → Fin 6 → ℝ³) × ℝ × ℝ) := ⟨rfl, rfl⟩

/-- C7: the jet of the state. -/
theorem stateJet (f : ℝ → ℝ²) (β s : ℝ) : GPFilament.stateJet f β s = (GPFilament.derivs 9 f s, β) := rfl

/-- C7: the jet of the background. -/
theorem backgroundJet (b : GPFilament.Background) (δ 𝔠 s : ℝ) : GPFilament.backgroundJet b δ 𝔠 s =
    (fun i : Fin 11 ↦ ![iteratedDeriv i (deriv b.c) s, iteratedDeriv i b.e₁ s, iteratedDeriv i b.e₂ s, iteratedDeriv i b.c' s,
      iteratedDeriv i b.e₁' s, iteratedDeriv i b.e₂' s], δ, 𝔠) := rfl

/-- C7: the admissible backgrounds. -/
theorem Background.isBounded (L R δ 𝔠 : ℝ) (b : GPFilament.Background) : b.IsBounded L R δ 𝔠 =
    ((∀ s, ‖GPFilament.backgroundJet b δ 𝔠 s‖ < R) ∧ ∀ s, ∀ h ∈ Icc (-(L / 2)) (L / 2), R⁻¹ < ‖GPFilament.dividedDiff b.c s h‖) := rfl

/-- C7: what it means that a map of jets is the reduced vector field. -/
theorem isFieldMap (L R ρ ρ₁ : ℝ) [Fact (0 < L)] (U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet))
    (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾 ↔
    (0 < ρ ∧ 0 < ρ₁) ∧ IsOpen U ∧ ContDiffOn ℝ ∞ 𝔾 U ∧ GPFilament.TranslationEquivariant U 𝔾 ∧
      (∀ {𝔞 δ 𝔠 : ℝ} {b : GPFilament.Background}, b.IsSmooth L 𝔞 → b.IsBounded L R δ 𝔠 → ∀ {f : ℝ → ℝ²} {β : ℝ}, ContDiff ℝ ∞ f →
        Function.Periodic f L → (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ρ) → |β| < ρ →
          GPFilament.toCircle L (fun s ↦ (GPFilament.stateJet f β s, GPFilament.backgroundJet b δ 𝔠 s)) ∈ U ∧
            ∃! p : (ℝ → ℝ) × ℝ, b.IsChart L ρ₁ f β p.1 p.2) ∧
      (∃ F ⊆ U, IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, GPFilament.translateCircle a u ∈ F) ∧
        ∀ {𝔞 δ 𝔠 : ℝ} {b : GPFilament.Background}, b.IsSmooth L 𝔞 → b.IsBounded L R δ 𝔠 → ∀ {f : ℝ → ℝ²} {β : ℝ}, ContDiff ℝ ∞ f →
          Function.Periodic f L → (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ρ) → |β| < ρ →
            GPFilament.toCircle L (fun s ↦ (GPFilament.stateJet f β s, GPFilament.backgroundJet b δ 𝔠 s)) ∈ F) ∧
      ∀ {𝔞 δ 𝔠 : ℝ} {b : GPFilament.Background}, b.IsSmooth L 𝔞 → b.IsBounded L R δ 𝔠 → ∀ {f : ℝ → ℝ²} {β : ℝ} {g : ℝ → ℝ} {lam : ℝ},
        (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i f s‖ < ρ) → |β| < ρ → b.IsChart L ρ₁ f β g lam →
          𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet f β s, GPFilament.backgroundJet b δ 𝔠 s)) =
            GPFilament.toCircle L fun s ↦ ((GPFilament.reducedField L δ 𝔠 lam b f g).1 s, (GPFilament.reducedField L δ 𝔠 lam b f g).2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- C7: the reduced vector field is a smooth map of the jets in `C⁰` that commutes with translations, uniformly in `ε`. -/
theorem field_tame {L R : ℝ} [Fact (0 < L)] (hR : 0 < R) : ∃ ρ₁ > 0, ∃ ρ > 0, ∃ U 𝔾, GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾 :=
  GPFilament.field_tame hR

/-- P2: the Biot–Savart field of one closed curve. -/
theorem loopBiotSavart (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : GPFilament.loopBiotSavart L c x =
    (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..L, (‖x - c s‖ ^ 3)⁻¹ • (deriv c s ×ₑ (x - c s)) := rfl

/-- P2: the Biot–Savart field of the filament is that of the curve at the time `t`. -/
theorem biotSavart_eq_loop (L : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) :
    GPFilament.biotSavart L γ x t = GPFilament.loopBiotSavart L (γ · t) x := GPFilament.biotSavart_eq_loop L γ x t

/-- P3: the time derivative of the solid angle of a moving curve, as an integral over the curve. -/
theorem loopPhaseRate (L : ℝ) (c X : ℝ → ℝ³) (x : ℝ³) : GPFilament.loopPhaseRate L c X x =
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L, (‖x - c s‖ ^ 3)⁻¹ * ⟪X s ×ₑ (x - c s), deriv c s⟫_ℝ := rfl

/-- P2: the gradient of the polar angle. -/
theorem polarField (z : ℝ²) : GPFilament.polarField z = (‖z‖ ^ 2)⁻¹ • !₂[-z 1, z 0] := rfl

/-- P2: the quarter turn of the normal plane. -/
theorem rotPlane (k : ℝ²) : GPFilament.rotPlane k = !₂[-k 1, k 0] := rfl

/-- P2: the explicit terms of the Biot–Savart field near the curve. -/
theorem biotSavartMain (L lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : GPFilament.biotSavartMain L lam c e₁ e₂ s z =
    (let k := GPFilament.normalCurvature lam c e₁ e₂ s
     let a := (1 + ⟪k, z⟫_ℝ / 2) • GPFilament.polarField z + ((Real.log (L * lam / ‖z‖) - 1) / 2) • GPFilament.rotPlane k
     a 0 • e₁ s + a 1 • e₂ s + (1 / 2 : ℝ) • GPFilament.loopField L c s) := rfl

/-- P3: the explicit terms of the time derivative of the phase near the curve. -/
theorem phaseRateMain (lam : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : GPFilament.phaseRateMain lam c e₁ e₂ X s z =
    (let v : ℝ² := !₂[⟪X s, e₁ s⟫_ℝ, ⟪X s, e₂ s⟫_ℝ]
     ⟪v, GPFilament.rotPlane (GPFilament.normalCurvature lam c e₁ e₂ s)⟫_ℝ / 2 * Real.log ‖z‖ - ⟪GPFilament.polarField z, v⟫_ℝ) := rfl

/-- P2: smooth families with bounded derivatives. -/
theorem isBoundedFamily {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (M : ℕ → ℝ) (K : Set P) (g : ℝ → P → E) : GPFilament.IsBoundedFamily N M K g ↔
    ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ K) ∧
      ∀ n ≤ N, ∀ p ∈ univ ×ˢ K, ‖iteratedFDerivWithin ℝ n (Function.uncurry g) (univ ×ˢ K) p‖ ≤ M n :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- P2: bounded families of closed curves of constant speed with periodic normal frames. -/
theorem isTubeFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : ℝ) (N : ℕ) (M : ℕ → ℝ) (m : ℝ) (K : Set P)
    (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) : GPFilament.IsTubeFamily L N M m K lam γ e₁ e₂ ↔
    (∀ v ∈ K, GPFilament.IsFramedCurve (lam v) (γ · v) (e₁ · v) (e₂ · v)) ∧
      (∀ v ∈ K, Function.Periodic (γ · v) L ∧ Function.Periodic (e₁ · v) L ∧ Function.Periodic (e₂ · v) L) ∧
      (∀ v ∈ K, ∀ s h, |h| ≤ L / 2 → m * |h| ≤ ‖γ (s + h) v - γ s v‖) ∧
      GPFilament.IsBoundedFamily N M K γ ∧ GPFilament.IsBoundedFamily N M K e₁ ∧ GPFilament.IsBoundedFamily N M K e₂ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- P2: symbols on the punctured tube. -/
theorem isTubeSymbol {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (C ρ₀ : ℝ) (a : ℤ) (b : ℕ) (K : Set P) (f : ℝ → P → ℝ² → E) : GPFilament.IsTubeSymbol N C ρ₀ a b K f ↔
    ContDiffOn ℝ ∞ (fun p : (ℝ × P) × ℝ² ↦ f p.1.1 p.1.2 p.2) ((univ ×ˢ K) ×ˢ {z | 0 < ‖z‖ ∧ ‖z‖ < ρ₀}) ∧
      ∀ n k, n + k ≤ N → ∀ s, ∀ v ∈ K, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ →
        ‖iteratedFDerivWithin ℝ n (fun p : ℝ × P ↦ iteratedFDeriv ℝ k (f p.1 p.2) z) (univ ×ˢ K) (s, v)‖ ≤
          C * ‖z‖ ^ (a - k) * (1 + |Real.log ‖z‖|) ^ b :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- P2: the Biot–Savart field near the curve, with all derivatives, uniformly for bounded families (Lemma 3.2 of the paper). -/
theorem biot_savart_expansion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ₀ > 0, ∀ N, ∃ C, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsTubeFamily L (N + 5) M m K lam γ e₁ e₂ →
        (∀ s, ∀ v ∈ K, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ → ∀ σ, GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s z ≠ γ σ v) ∧
        GPFilament.IsTubeSymbol N C ρ₀ 1 1 K fun s v z ↦
          GPFilament.loopBiotSavart L (γ · v) (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) -
            GPFilament.biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z :=
  GPFilament.biot_savart_expansion hL hm M

/-- P3: the time derivative of the phase near the curve (Lemma 3.3 of the paper and its refinement). -/
theorem phase_time_expansion {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ₀ > 0, ∀ N, ∃ C, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³},
      Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsTubeFamily L (N + 5) M m K lam γ e₁ e₂ →
        GPFilament.IsBoundedFamily (N + 5) M K X → (∀ v ∈ K, Function.Periodic (X · v) L) →
          GPFilament.IsTubeSymbol N C ρ₀ 0 0 K fun s v z ↦
            GPFilament.loopPhaseRate L (γ · v) (X · v) (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) -
              GPFilament.phaseRateMain (lam v) (γ · v) (e₁ · v) (e₂ · v) (X · v) s z :=
  GPFilament.phase_time_expansion hL hm M

/-- C14: the vector area of a closed curve. -/
theorem vectorArea (L : ℝ) (γ : ℝ → ℝ³) : GPFilament.vectorArea L γ = (1 / 2 : ℝ) • ∫ s in (0 : ℝ)..L, γ s ×ₑ deriv γ s := rfl

/-- C14: the vector area changes by the normal velocity only. -/
theorem hasDerivWithinAt_vectorArea {L T : ℝ} (hT : 0 < T) {γ : ℝ → ℝ → ℝ³} (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Function.Periodic (γ · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ GPFilament.vectorArea L (γ · t)) (∫ s in (0 : ℝ)..L, derivWithin (γ s) (Icc 0 T) t ×ₑ deriv (γ · t) s) (Icc 0 T) t :=
  GPFilament.hasDerivWithinAt_vectorArea hT hγ hp ht

/-- C14: the finite-part field does not change the vector area of a loop of constant speed. -/
theorem integral_finitePart_cross {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³} (hγ : GPFilament.IsConstantSpeedFamily L T γ) {t : ℝ}
    (ht : t ∈ Icc 0 T) : ∫ s in (0 : ℝ)..L, GPFilament.finitePart L γ s t ×ₑ deriv (γ · t) s = 0 :=
  GPFilament.integral_finitePart_cross hL hγ ht

/-- C14: the corrected velocity of a loop of constant speed does not change the vector area. -/
theorem integral_correctedVelocity_cross {L T : ℝ} (hL : 0 < L) (δ ε : ℝ) (w : ℝ → ℝ) {γ : ℝ → ℝ → ℝ³}
    (hγ : GPFilament.IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..L, GPFilament.correctedVelocity L δ ε w γ s t ×ₑ deriv (γ · t) s = 0 :=
  GPFilament.integral_correctedVelocity_cross hL δ ε w hγ ht

/-- C14: the vector area of a solution of the refined law is constant (Lemma 4.10 of the paper). -/
theorem vector_area_constant {L T δ ε : ℝ} (hL : 0 < L) (hT : 0 < T) {w : ℝ → ℝ} {γ₀ γ : ℝ → ℝ → ℝ³} {a : ℝ → ℝ → ℝ}
    (h : GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ a) : ∀ t ∈ Icc 0 T, GPFilament.vectorArea L (γ · t) = GPFilament.vectorArea L (γ · 0) :=
  GPFilament.vector_area_constant hL hT h

/-- Shared by C3–C15: a smooth curve of constant speed with an oriented orthonormal normal frame. -/
theorem isFramedCurve (lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) : GPFilament.IsFramedCurve lam c e₁ e₂ ↔
    0 < lam ∧ ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ e₁ ∧ ContDiff ℝ ∞ e₂ ∧ (∀ s, ‖deriv c s‖ = lam) ∧
      (∀ s, Orthonormal ℝ ![e₁ s, e₂ s]) ∧ ∀ s, e₁ s ×ₑ e₂ s = lam⁻¹ • deriv c s :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- Shared: the curvature vector in the frame, for a curve of constant speed. -/
theorem normalCurvature (lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) : GPFilament.normalCurvature lam c e₁ e₂ s =
    !₂[⟪deriv (deriv c) s, e₁ s⟫_ℝ / lam ^ 2, ⟪deriv (deriv c) s, e₂ s⟫_ℝ / lam ^ 2] := rfl

/-- Shared: the connection of the frame. -/
theorem frameConnection (e₁ e₂ : ℝ → ℝ³) (s : ℝ) : GPFilament.frameConnection e₁ e₂ s = ⟪deriv e₁ s, e₂ s⟫_ℝ := rfl

/-- Shared: the regularised cosine integral. -/
theorem cosIntegral (r : ℝ) : GPFilament.cosIntegral r = ∫ q in (0 : ℝ)..r, (1 - Real.cos q) / q := rfl

/-- Shared: the weight of a frequency. -/
theorem freqWeight (n : ℤ) : GPFilament.freqWeight n = √(1 + (2 * Real.pi * n) ^ 2) := rfl

/-- Shared: a continuous periodic function on the circle. -/
theorem toCircle_apply {E : Type*} [NormedAddCommGroup E] {L : ℝ} {f : ℝ → E} (hf : Continuous f) (hp : Function.Periodic f L) (s : ℝ) :
    GPFilament.toCircle L f (s : AddCircle L) = f s := GPFilament.toCircle_apply hf hp s

/-- Shared: the translate of a function on the circle. -/
theorem translateCircle_apply {E : Type*} [NormedAddCommGroup E] {L : ℝ} (a : ℝ) (u : C(AddCircle L, E)) (x : AddCircle L) :
    GPFilament.translateCircle a u x = u (x + (a : AddCircle L)) := rfl

/-- Shared: the mean over a period. -/
theorem circleMean (L : ℝ) (g : ℝ → ℝ) : GPFilament.circleMean L g = L⁻¹ * ∫ s in (0 : ℝ)..L, g s := rfl

/-- Shared: the primitive with mean zero of a function minus its mean. -/
theorem meanPrimitive (L : ℝ) (g : ℝ → ℝ) (s : ℝ) : GPFilament.meanPrimitive L g s =
    (∫ r in (0 : ℝ)..s, (g r - GPFilament.circleMean L g)) -
      GPFilament.circleMean L fun s ↦ ∫ r in (0 : ℝ)..s, (g r - GPFilament.circleMean L g) := rfl

/-- C6: the normal field with given components in the frame. -/
theorem frameField (e₁ e₂ : ℝ → ℝ³) (y : ℝ → ℝ²) (s : ℝ) : GPFilament.frameField e₁ e₂ y s = y s 0 • e₁ s + y s 1 • e₂ s := rfl

/-- C6: the variation of the finite part of the field of a loop. -/
theorem loopFieldVariation (L : ℝ) (Γ X : ℝ → ℝ³) (s : ℝ) : GPFilament.loopFieldVariation L Γ X s =
    ∫ h in (-(L / 2))..(L / 2), |h|⁻¹ • (GPFilament.fieldVariation Γ X s h - GPFilament.fieldVariation Γ X s 0) := rfl

/-- C6: the variation of the normal field. -/
theorem normalFieldVariation (L lam : ℝ) (Γ X : ℝ → ℝ³) (s : ℝ) : GPFilament.normalFieldVariation L lam Γ X s =
    GPFilament.loopFieldVariation L Γ X s - GPFilament.tangentialField L lam Γ s •
      lam⁻¹ • (deriv X s - ⟪deriv X s, lam⁻¹ • deriv Γ s⟫_ℝ • lam⁻¹ • deriv Γ s) := rfl

/-- C6: the components of a field in the frame, as a complex vector. -/
theorem frameComponents (e₁ e₂ V : ℝ → ℝ³) (s : ℝ) : GPFilament.frameComponents e₁ e₂ V s = !₂[(⟪V s, e₁ s⟫_ℝ : ℂ), (⟪V s, e₂ s⟫_ℝ : ℂ)] := rfl

/-- C6: the rotation by a right angle on complex vectors. -/
theorem rotC : GPFilament.rotC = (Matrix.toEuclideanLin !![0, -1; 1, 0]).toContinuousLinearMap := rfl

/-- C6: the operator that is `i p` on `y₁ + i y₂` and `-i q` on `y₁ - i y₂`. -/
theorem rotSymbol (p q : ℝ) : GPFilament.rotSymbol p q =
    (((p + q) / 2 : ℝ) : ℂ) • GPFilament.rotC + ((((p - q) / 2 : ℝ) : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := rfl

/-- C6: the matrix `J (½ k kᵀ - ¾ |k|²)` of the logarithmic term. -/
theorem curvatureLog (k : ℝ²) : GPFilament.curvatureLog k =
    (Matrix.toEuclideanLin ((!![0, -1; 1, 0] * ((1 / 2 : ℝ) • Matrix.vecMulVec k k - (3 / 4 * ‖k‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun x : ℝ ↦ (x : ℂ)))).toContinuousLinearMap := rfl

/-- C6: the multiplier of the flat operator. -/
theorem flatSymbol (ℓ ϑ : ℝ) (n : ℤ) : GPFilament.flatSymbol ℓ ϑ n = ((2 * Real.pi * n + ϑ) / ℓ) ^ 2 *
    (GPFilament.cosIntegral (|2 * Real.pi * n + ϑ| / 2) + GPFilament.flatRho (|2 * Real.pi * n + ϑ| / 2)) := rfl

/-- C6: six derivatives of the curve, the first frame vector and the connection. -/
theorem symbolJet (𝔞 : ℝ) (Γ e₁ : ℝ → ℝ³) (s : ℝ) : GPFilament.symbolJet 𝔞 Γ e₁ s =
    ((WithLp.toLp 2 fun p ↦ if (p.1 : ℕ) < 6 then iteratedDeriv (p.1 + 1) Γ s p.2 else e₁ s p.2, 𝔞) :
      EuclideanSpace ℝ (Fin 7 × Fin 3) × ℝ) := rfl

/-- C6: the jets whose divided differences do not vanish on half a period. -/
theorem symbolDomain (L : ℝ) : GPFilament.symbolDomain L =
    {u : C(AddCircle L, EuclideanSpace ℝ (Fin 7 × Fin 3) × ℝ) | ∀ (x : AddCircle L), ∀ h ∈ Icc (-(L / 2)) (L / 2),
      ∫ r in (0 : ℝ)..1, (WithLp.toLp 2 fun i ↦ (u (x + ((r * h : ℝ) : AddCircle L))).1 (0, i) : ℝ³) ≠ 0} := rfl

/-- C6: the linearised normal field on the side of Fourier coefficients (Proposition 4.5 of the paper). -/
theorem curvature_log {L : ℝ} [Fact (0 < L)] : IsOpen (GPFilament.symbolDomain L) ∧
    ∃ ℛ : C(AddCircle L, GPFilament.SymbolJet) → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 2)),
    ContDiffOn ℝ ∞ ℛ (GPFilament.symbolDomain L) ∧
    (∀ a : ℝ, ∀ u ∈ GPFilament.symbolDomain L, GPFilament.translateCircle a u ∈ GPFilament.symbolDomain L ∧
      GPFilament.OpMatrix.IsTranslate L a (ℛ u) (ℛ (GPFilament.translateCircle a u))) ∧
    ∀ {lam 𝔞 : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}, GPFilament.IsFramedLoop L lam 𝔞 Γ e₁ e₂ →
      (∀ s h, h ∈ Icc (-(L / 2)) (L / 2) → GPFilament.dividedDiff Γ s h ≠ 0) →
      GPFilament.toCircle L (GPFilament.symbolJet 𝔞 Γ e₁) ∈ GPFilament.symbolDomain L ∧
      ∀ {y : ℝ → ℝ²}, ContDiff ℝ ∞ y → Function.Periodic y L → ∀ n : ℤ,
        let Y := GPFilament.frameField e₁ e₂ y
        let ŷ := AddCircle.fourierCoeff (GPFilament.toCircle L (GPFilament.frameComponents e₁ e₂ Y))
        AddCircle.fourierCoeff (GPFilament.toCircle L (GPFilament.frameComponents e₁ e₂
          (GPFilament.normalFieldVariation L lam Γ (GPFilament.constantSpeedLift L lam Γ Y)))) n =
          GPFilament.rotSymbol (GPFilament.flatSymbol (L * lam) (L * 𝔞) n) (GPFilament.flatSymbol (L * lam) (-(L * 𝔞)) n) (ŷ n)
          + ∑' k : ℤ, (AddCircle.fourierCoeff (GPFilament.toCircle L fun s ↦
                ((-(GPFilament.tangentialField L lam Γ s / (L * lam)) : ℝ) : ℂ)) (n - k) • (2 * Real.pi * Complex.I * k) • ŷ k
              + (Real.log (GPFilament.freqWeight k) : ℂ) • AddCircle.fourierCoeff (GPFilament.toCircle L fun s ↦
                  GPFilament.curvatureLog (GPFilament.normalCurvature lam Γ e₁ e₂ s)) (n - k) (ŷ k))
          + (ℛ (GPFilament.toCircle L (GPFilament.symbolJet 𝔞 Γ e₁))).apply ŷ n :=
  GPFilament.curvature_log

/-- C6: the symmetric part of the logarithmic matrix is bounded by a quarter of the squared curvature. -/
theorem curvatureLog_symm (k : ℝ²) (x : EuclideanSpace ℂ (Fin 2)) :
    |(⟪x, GPFilament.curvatureLog k x⟫_ℂ).re| ≤ ‖k‖ ^ 2 / 4 * ‖x‖ ^ 2 := GPFilament.curvatureLog_symm k x

/-- Shared by S3, S5 and §4: smooth periodic paths on `[0, T]`, zero outside. -/
theorem mem_pathSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L T : ℝ) (f : ℝ → ℝ → E) : f ∈ GPFilament.pathSpace L T E ↔
    ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T) ∧ (∀ t, Function.Periodic (f · t) L) ∧ ∀ t ∉ Icc 0 T, ∀ s, f s t = 0 := Iff.rfl

/-- Shared by S3, S5 and §4: the `L²` norm over a period. -/
theorem circleL2 {E : Type*} [NormedAddCommGroup E] (L : ℝ) (f : ℝ → E) : GPFilament.circleL2 L f = √(∫ s in (0 : ℝ)..L, ‖f s‖ ^ 2) := rfl

/-- Shared by S3, S5 and §4: the norm `Σ_{2j+q ≤ m} sup_t ‖∂_t^j ∂_s^q f‖_{L²}` of a path. -/
theorem pathSeminorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (m : ℕ)
    (f : GPFilament.pathSpace L T E) : GPFilament.pathSeminorm hL hT m f =
      ∑ p ∈ ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter fun p ↦ 2 * p.1 + p.2 ≤ m,
        ⨆ t : Icc 0 T, GPFilament.circleL2 L (GPFilament.mixedDeriv T p.1 p.2 (f : ℝ → ℝ → E) · t) := rfl

/-- C15: a smooth path of admissible backgrounds, whose rates are the time derivatives. -/
theorem isBackgroundPath (L T R 𝔞 δ 𝔠 : ℝ) (b : ℝ → GPFilament.Background) : GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b ↔
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((b p.2).c p.1, (b p.2).e₁ p.1, (b p.2).e₂ p.1)) (univ ×ˢ Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, (b t).IsSmooth L 𝔞 ∧ (b t).IsBounded L R δ 𝔠) ∧
    ∀ s, ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ ↦ ((b τ).c s, (b τ).e₁ s, (b τ).e₂ s)) ((b t).c' s, (b t).e₁' s, (b t).e₂' s) (Icc 0 T) t :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- C16: a smooth path of small graphs over the backgrounds. -/
theorem isGraphPath (L T ρ ρ₁ : ℝ) (b : ℝ → GPFilament.Background) (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) :
    GPFilament.IsGraphPath L T ρ ρ₁ b f β g lam ↔
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (f p.1 p.2, β p.2, g p.1 p.2, lam p.2)) (univ ×ˢ Icc 0 T) ∧
    (∀ t ∈ Icc 0 T, (b t).IsChart L ρ₁ (f · t) (β t) (g · t) (lam t)) ∧
    ∀ t ∈ Icc 0 T, (∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (f · t) s‖ < ρ) ∧ |β t| < ρ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- C15: the paths whose last component does not depend on the space variable. -/
theorem mem_graphSpace (L T : ℝ) (z : GPFilament.pathSpace L T (EuclideanSpace ℝ (Fin 3))) : z ∈ GPFilament.graphSpace L T ↔
    ∀ s s' t, (z : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) s t 2 = (z : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) s' t 2 := Iff.rfl

/-- C15: the initial values. -/
theorem mem_initialSpace (L : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin 3)) : y ∈ GPFilament.initialSpace L ↔
    GPFilament.IsSmoothPeriodic L y ∧ ∀ s s', y s 2 = y s' 2 := Iff.rfl

/-- C15: the normal graph at a time. -/
theorem graphOf {L T : ℝ} (z : GPFilament.graphSpace L T) (t s : ℝ) : GPFilament.graphOf z t s =
    !₂[(z.1 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) s t 0, (z.1 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) s t 1] := rfl

/-- C15: the mean at a time. -/
theorem meanOf {L T : ℝ} (z : GPFilament.graphSpace L T) (t : ℝ) : GPFilament.meanOf z t =
    (z.1 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) 0 t 2 := rfl

/-- C15: the time derivative at a time. -/
theorem rateOf {L T : ℝ} (z : GPFilament.graphSpace L T) (t s : ℝ) : GPFilament.rateOf z t s =
    (derivWithin (fun t ↦ GPFilament.graphOf z t s) (Icc 0 T) t, derivWithin (GPFilament.meanOf z) (Icc 0 T) t) := rfl

/-- C15: the jet at a time. -/
theorem jetOf {L T : ℝ} (z : GPFilament.graphSpace L T) (t s : ℝ) : GPFilament.jetOf z t s =
    GPFilament.stateJet (GPFilament.graphOf z t) (GPFilament.meanOf z t) s := rfl

/-- C15: the seminorms of the grades of the unknown. -/
theorem graphSeminorm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (n : ℕ) (z : GPFilament.graphSpace L T) :
    GPFilament.graphSeminorm hL hT n z = GPFilament.pathSeminorm hL hT (40 + 20 * n) z.1 := rfl

/-- C15: the seminorms of the grades of the data. -/
theorem isDataSeminorm {L T : ℝ} (hL : 0 < L) (hT : 0 < T) (M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L)) :
    GPFilament.IsDataSeminorm hL hT M ↔ ∀ n d, M n d = GPFilament.graphSeminorm hL hT n d.1 +
      GPFilament.circleNorm L (40 + 20 * n) (d.2 : ℝ → EuclideanSpace ℝ (Fin 3)) := Iff.rfl

/-- C15: the curve map. -/
theorem isCurveMap {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (δ 𝔠 r : ℝ)
    (b : ℝ → GPFilament.Background) (Φ : GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L) :
    GPFilament.IsCurveMap hT 𝔾 δ 𝔠 r b Φ ↔ ∀ z, GPFilament.graphSeminorm Fact.out hT 0 z ≤ r →
      (∀ s, ((Φ z).2 : ℝ → EuclideanSpace ℝ (Fin 3)) s = (z.1 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) s 0) ∧
      ∀ t ∈ Icc 0 T, GPFilament.toCircle L (GPFilament.rateOf z t) =
        𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.jetOf z t s, GPFilament.backgroundJet (b t) δ 𝔠 s))
        + GPFilament.toCircle L fun s ↦ (GPFilament.graphOf (Φ z).1 t s, GPFilament.meanOf (Φ z).1 t) := Iff.rfl

/-- C15: its derivative. -/
theorem isCurveDerivative {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (δ 𝔠 r : ℝ) (b : ℝ → GPFilament.Background)
    (D : GPFilament.graphSpace L T → GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L) :
    GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r b D ↔ ∀ z w, GPFilament.graphSeminorm Fact.out hT 0 z ≤ r →
      (∀ s, ((D z w).2 : ℝ → EuclideanSpace ℝ (Fin 3)) s = (w.1 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) s 0) ∧
      ∀ t ∈ Icc 0 T, GPFilament.toCircle L (GPFilament.rateOf w t) =
        fderiv ℝ 𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.jetOf z t s, GPFilament.backgroundJet (b t) δ 𝔠 s))
          (GPFilament.toCircle L fun s ↦ (GPFilament.jetOf w t s, 0))
        + GPFilament.toCircle L fun s ↦ (GPFilament.graphOf (D z w).1 t s, GPFilament.meanOf (D z w).1 t) := Iff.rfl

/-- C15: the estimates of a tame map and its two derivatives. -/
theorem isTameMap {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y] (C : ℕ → ℝ) (r : ℝ)
    (N : ℕ → Seminorm ℝ X) (M : ℕ → Seminorm ℝ Y) (Φ : X → Y) (D : X → X → Y) (Q : X → X → X → Y) :
    GPFilament.NashMoser.IsTameMap C r N M Φ D Q ↔ (∀ n, 1 ≤ C n) ∧ Monotone C ∧
    (∀ n u w, N 0 u ≤ r → N 0 (u + w) ≤ r → M n (Φ (u + w) - Φ u) ≤ C n * (N (n + 1) w + (1 + N (n + 1) u + N (n + 1) w) * N 0 w)) ∧
    (∀ n u w, N 0 u ≤ r → N 0 (u + w) ≤ r →
      M n (Φ (u + w) - Φ u - D u w) ≤ C n * (N (n + 1) w * N 0 w + (1 + N (n + 1) u + N (n + 1) w) * N 0 w ^ 2)) ∧
    (∀ u, N 0 u ≤ r → IsLinearMap ℝ (D u)) ∧ (∀ u w, N 0 u ≤ r → IsLinearMap ℝ fun h ↦ Q u h w) ∧
    (∀ u w, N 0 u ≤ r → IsLinearMap ℝ (Q u w)) ∧
    (∀ n u w h, N 0 u ≤ r → M n (Q u w h) ≤ C n * ((1 + N (n + 1) u) * (N (n + 1) w * N (n + 1) h))) ∧
    (∀ n u w h k, N 0 u ≤ r → N 0 (u + w) ≤ r →
      M n (Q (u + w) h k - Q u h k) ≤ C n * ((1 + N (n + 1) u + N (n + 1) w) * (N (n + 1) w * (N (n + 1) h * N (n + 1) k)))) ∧
    ∀ n u w h, N 0 u ≤ r → N 0 (u + w) ≤ r →
      M n (D (u + w) h - D u h - Q u w h) ≤ C n * ((1 + N (n + 1) u + N (n + 1) w) * (N (n + 1) w ^ 2 * N (n + 1) h)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩⟩

/-- C15: the curve map has two derivatives on a ball in the lowest grade, with tame bounds that do not depend on `ε`. -/
theorem curve_map_tame {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L), GPFilament.IsDataSeminorm Fact.out hT M ∧
      GPFilament.NashMoser.IsGraded (GPFilament.graphSeminorm (L := L) Fact.out hT) ∧ GPFilament.NashMoser.IsGradedComplete (GPFilament.graphSeminorm (L := L) Fact.out hT) ∧
      GPFilament.NashMoser.IsGraded (X := GPFilament.graphSpace L T × GPFilament.initialSpace L) M ∧
      ∃ r > 0, r ≤ 1 ∧ ∃ C : ℕ → ℝ, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → ∃ Φ D Q,
        GPFilament.NashMoser.IsTameMap (Y := GPFilament.graphSpace L T × GPFilament.initialSpace L) C r (GPFilament.graphSeminorm (L := L) Fact.out hT) M Φ D Q ∧
          GPFilament.IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r b D :=
  GPFilament.curve_map_tame hT h𝔾 hb

/-- C15: over a background that solves the binormal flow the residual at the origin is `O(δ)` in every grade. -/
theorem curve_map_origin {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ C : ℕ → ℝ, ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → ∀ {r : ℝ} {M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L)}
      {Φ : GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L}, 0 ≤ r → GPFilament.IsDataSeminorm Fact.out hT M → GPFilament.IsCurveMap hT 𝔾 δ 𝔠 r b Φ →
        ∀ n, M n (Φ 0) ≤ C n * δ :=
  GPFilament.curve_map_origin hT h𝔾 hb hflow

/-- C15: the smoothing operators act on the space of the unknown. -/
theorem graph_smoothing {L T : ℝ} (hL : 0 < L) (hT : 0 < T) :
    ∃ (S : ℝ → GPFilament.graphSpace L T → GPFilament.graphSpace L T) (C : ℕ → ℝ),
    ∀ θ a b v, 1 ≤ θ → a ≤ b → b ≤ a + 23 →
      GPFilament.graphSeminorm hL hT b (S θ v) ≤ C b * (θ ^ (b - a) * GPFilament.graphSeminorm hL hT a v) ∧
      θ ^ (b - a) * GPFilament.graphSeminorm hL hT a (S θ v - v) ≤ C b * GPFilament.graphSeminorm hL hT b v :=
  GPFilament.graph_smoothing hL hT

/-- The conclusion of C10 (Proposition 4.8): the derivative of the curve map has a tame inverse on a ball in the lowest grade. The ball and the constants
do not depend on `δ` and `𝔠`; the derivative need only be given on a smaller ball. -/
theorem hasLinearInverse {L T : ℝ} [Fact (0 < L)] (hT : 0 < T) (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ))
    (b : ℝ → GPFilament.Background) (c₀ : ℝ) :
    GPFilament.HasLinearInverse hT 𝔾 b c₀ ↔
    ∃ r > 0, ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 r' : ℝ} {M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L)}
      {D : GPFilament.graphSpace L T → GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L}, r' ≤ r → 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → GPFilament.IsDataSeminorm Fact.out hT M →
      GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r' b D → ∀ z, GPFilament.graphSeminorm Fact.out hT 0 z ≤ r' → ∀ d, ∃ w, D z w = d ∧
        (∀ w', D z w' = d → w' = w) ∧ ∀ n, GPFilament.graphSeminorm Fact.out hT n w ≤ C n * (M (n + 1) d + (1 + GPFilament.graphSeminorm Fact.out hT (n + 1) z) * M 1 d) := Iff.rfl

/-- C11 from C10: the curve equation is a smooth tame problem, with constants and a low ball that do not depend on `ε`. -/
theorem uniform_nash_moser_of_inverse {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hinv : GPFilament.HasLinearInverse hT 𝔾 b c₀) :
    ∃ M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L), GPFilament.IsDataSeminorm Fact.out hT M ∧
      GPFilament.NashMoser.IsGraded (GPFilament.graphSeminorm (L := L) Fact.out hT) ∧ GPFilament.NashMoser.IsGradedComplete (GPFilament.graphSeminorm (L := L) Fact.out hT) ∧ GPFilament.NashMoser.IsGraded (X := GPFilament.graphSpace L T × GPFilament.initialSpace L) M ∧
      ∃ r > 0, r ≤ 1 ∧ ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ}, 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ →
        ∃ Φ D Q Ψ S, GPFilament.NashMoser.IsSmoothTameProblem (Y := GPFilament.graphSpace L T × GPFilament.initialSpace L) C r (GPFilament.graphSeminorm (L := L) Fact.out hT) M Φ D Q Ψ S ∧
          GPFilament.IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r b D :=
  GPFilament.uniform_nash_moser_of_inverse hT h𝔾 hb hinv

/-- C13 from C10: Corollary 4.9 of the paper. -/
theorem forced_family_of_inverse {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hinv : GPFilament.HasLinearInverse hT 𝔾 b c₀) :
    ∃ M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L), GPFilament.IsDataSeminorm Fact.out hT M ∧
      ∃ r > 0, ∃ η > 0, η ≤ r ∧ ∃ κ > 0, ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ}, 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ →
        ∃ (Φ : GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L) (D : GPFilament.graphSpace L T → GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L),
          GPFilament.IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r b D ∧ (∀ n, M n (Φ 0) ≤ C n * δ) ∧
          (∀ d, M 24 d ≤ κ → ∃ z, Φ z = d ∧ GPFilament.graphSeminorm Fact.out hT 2 z ≤ η ∧
            (∀ z', GPFilament.graphSeminorm Fact.out hT 2 z' ≤ η → Φ z' = d → z' = z) ∧
            ∀ n, GPFilament.graphSeminorm Fact.out hT n z ≤ C n * (δ + M (n + 12) d)) ∧
          (∀ z z', GPFilament.graphSeminorm Fact.out hT 2 z ≤ η → GPFilament.graphSeminorm Fact.out hT 2 z' ≤ η → M 24 (Φ z) ≤ κ → M 24 (Φ z') ≤ κ →
            ∀ n, GPFilament.graphSeminorm Fact.out hT n (z - z') ≤ C n * (M (n + 12) (Φ z - Φ z')
              + (1 + M (n + 12) (Φ z) + M (n + 12) (Φ z')) * M 1 (Φ z - Φ z'))) ∧
          ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {d : P → GPFilament.graphSpace L T × GPFilament.initialSpace L}
            {d' : P → P →ₗ[ℝ] GPFilament.graphSpace L T × GPFilament.initialSpace L} {d'' : P → P →ₗ[ℝ] P →ₗ[ℝ] GPFilament.graphSpace L T × GPFilament.initialSpace L},
            IsOpen V → (∀ p ∈ V, M 24 (d p) ≤ κ) → (∀ n, ∀ p ∈ V, GPFilament.NashMoser.IsGradeC2 (M n) d d' d'' p) →
            ∃ (z : P → GPFilament.graphSpace L T) (z' : P → P →ₗ[ℝ] GPFilament.graphSpace L T) (z'' : P → P →ₗ[ℝ] P →ₗ[ℝ] GPFilament.graphSpace L T),
              (∀ p ∈ V, Φ (z p) = d p ∧ GPFilament.graphSeminorm Fact.out hT 2 (z p) ≤ η) ∧ (∀ p ∈ V, ∀ h, D (z p) (z' p h) = d' p h) ∧
              ∀ n, ∀ p ∈ V, GPFilament.NashMoser.IsGradeC2 (GPFilament.graphSeminorm Fact.out hT n) z z' z'' p :=
  GPFilament.forced_family_of_inverse hT h𝔾 hb hflow hinv

/-- C17: a path of sequences that is smooth in time, with all time derivatives rapidly decreasing, uniformly in time. -/
theorem isSmoothSeq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : ℝ) (V : ℝ → ℤ → G) : GPFilament.IsSmoothSeq T V ↔
    (∀ n, ContDiffOn ℝ ∞ (V · n) (Icc 0 T)) ∧ ∀ (j : ℕ) (s : ℝ), ∃ R, ∀ t ∈ Icc 0 T,
      GPFilament.IsRapid (fun n ↦ iteratedDerivWithin j (V · n) (Icc 0 T) t) ∧
        GPFilament.seqNorm s (fun n ↦ iteratedDerivWithin j (V · n) (Icc 0 T) t) ≤ R := Iff.rfl

/-- C17: the mass `Σ_l ⟨l⟩^q ‖R_l‖` of a matrix. -/
theorem opMatrix_mass {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (q : ℝ) (R : GPFilament.OpMatrix F) :
    R.mass q = ∑' l, GPFilament.freqWeight l ^ q * ‖R l‖ := rfl

/-- C17: a path of matrices that is smooth in time, with all time derivatives rapidly decreasing off the diagonal, uniformly in time. -/
theorem isSmoothMatrix {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (T : ℝ) (B : ℝ → GPFilament.OpMatrix F) : GPFilament.IsSmoothMatrix T B ↔
    ContDiffOn ℝ ∞ B (Icc 0 T) ∧ ∀ (j : ℕ) (q : ℝ), ∃ R, ∀ t ∈ Icc 0 T,
      GPFilament.IsRapid (fun l ↦ iteratedDerivWithin j B (Icc 0 T) t l) ∧ (iteratedDerivWithin j B (Icc 0 T) t).mass q ≤ R := Iff.rfl

/-- C17, products: a matrix whose derivatives of weight `2j + q` are at most `K μ^{2j+q}` keeps the scaled bounds of a sequence. -/
theorem apply_scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (K c α : ℝ) (hα : 2 ≤ α) : ∃ C ≥ 1, ∀ {T A μ : ℝ} {B : ℝ → GPFilament.OpMatrix F} {V : ℝ → ℤ → F}, 0 < T → 0 ≤ A → 1 ≤ μ →
    GPFilament.IsSmoothMatrix T B → GPFilament.IsSmoothSeq T V →
    (∀ (j : ℕ) (q : ℝ), 0 ≤ q → 2 * j + q ≤ c → ∀ t ∈ Icc 0 T, (iteratedDerivWithin j B (Icc 0 T) t).mass q ≤ K * μ ^ (2 * j + q)) →
    (∀ (j : ℕ) (q : ℝ), 0 ≤ q → α * j + q ≤ c → ∀ t ∈ Icc 0 T,
      GPFilament.seqNorm q (fun n ↦ iteratedDerivWithin j (V · n) (Icc 0 T) t) ≤ A * μ ^ (α * j + q)) →
    GPFilament.IsSmoothSeq T (fun t ↦ (B t).apply (V t)) ∧ ∀ (j : ℕ) (q : ℝ), 0 ≤ q → α * j + q ≤ c → ∀ t ∈ Icc 0 T,
      GPFilament.seqNorm q (fun n ↦ iteratedDerivWithin j (fun t ↦ (B t).apply (V t) n) (Icc 0 T) t) ≤ C * A * μ ^ (α * j + q) :=
  GPFilament.apply_scaled K c α hα

/-- C17, time derivatives: a solution of a linear system of order `α` in space inherits the scaled bounds in time from the scaled bounds in space. -/
theorem time_scaled {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (N : ℕ) (K c α : ℝ) (hα : 2 ≤ α) : ∃ C ≥ 1, ∀ {T A μ : ℝ} {B : Fin N → ℝ → GPFilament.OpMatrix F} {D : Fin N → ℤ → ℂ}
    {H W : ℝ → ℤ → F}, 0 < T → 0 ≤ A → 1 ≤ μ → (∀ i, GPFilament.IsSmoothMatrix T (B i)) → (∀ i n, ‖D i n‖ ≤ K * GPFilament.freqWeight n ^ α) → GPFilament.IsSmoothSeq T H →
    (∀ s : ℝ, ∃ R, ∀ t ∈ Icc 0 T, GPFilament.IsRapid (W t) ∧ GPFilament.seqNorm s (W t) ≤ R) →
    (∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (W · n) (∑ i, (B i t).apply (fun k ↦ D i k • W t k) n + H t n) (Icc 0 T) t) →
    (∀ i (j : ℕ) (q : ℝ), 0 ≤ q → 2 * j + q ≤ c → ∀ t ∈ Icc 0 T, (iteratedDerivWithin j (B i) (Icc 0 T) t).mass q ≤ K * μ ^ (2 * j + q)) →
    (∀ q : ℝ, 0 ≤ q → q ≤ c → ∀ t ∈ Icc 0 T, GPFilament.seqNorm q (W t) ≤ A * μ ^ q) →
    (∀ (j : ℕ) (q : ℝ), 0 ≤ q → 2 * j + q ≤ c → ∀ t ∈ Icc 0 T,
      GPFilament.seqNorm q (fun n ↦ iteratedDerivWithin j (H · n) (Icc 0 T) t) ≤ A * μ ^ (2 * j + q)) →
    GPFilament.IsSmoothSeq T W ∧ ∀ (j : ℕ) (q : ℝ), 0 ≤ q → α * j + q ≤ c → ∀ t ∈ Icc 0 T,
      GPFilament.seqNorm q (fun n ↦ iteratedDerivWithin j (W · n) (Icc 0 T) t) ≤ C * A * μ ^ (α * j + q) :=
  GPFilament.time_scaled N K c α hα

/-- C17, matrices: derivatives of the conjugates with translations control the mass off the diagonal, also after derivatives in time. -/
theorem mass_le_of_translate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {R : ℝ → GPFilament.OpMatrix F} {G : ℝ → ℝ → GPFilament.OpMatrix F}
    (hG : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ Icc 0 T)) (h : ∀ a, ∀ t ∈ Icc 0 T, GPFilament.OpMatrix.IsTranslate L a (R t) (G a t)) :
    GPFilament.IsSmoothMatrix T R ∧ ∀ (j p : ℕ), ∀ t ∈ Icc 0 T, (iteratedDerivWithin j R (Icc 0 T) t).mass p ≤
      2 ^ p * (‖iteratedDerivWithin j (fun t ↦ G 0 t) (Icc 0 T) t‖
        + L ^ p * ‖iteratedDerivWithin j (fun t ↦ iteratedDeriv p (G · t) 0) (Icc 0 T) t‖) :=
  GPFilament.mass_le_of_translate hL hT hG h

/-- C17, interpolation of masses. -/
theorem mass_interpolate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {R : GPFilament.OpMatrix F} (hR : GPFilament.IsRapid fun l ↦ R l) {a b θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    R.mass ((1 - θ) * a + θ * b) ≤ R.mass a ^ (1 - θ) * R.mass b ^ θ :=
  GPFilament.mass_interpolate hR hθ

/-- C17, interpolation of Sobolev norms. -/
theorem seqNorm_interpolate {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : ℤ → F} (hV : GPFilament.IsRapid V) {a b θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    GPFilament.seqNorm ((1 - θ) * a + θ * b) V ≤ GPFilament.seqNorm a V ^ (1 - θ) * GPFilament.seqNorm b V ^ θ :=
  GPFilament.seqNorm_interpolate hV hθ

/-- The conclusion of C16: two smooth paths of small graphs that solve the curve equation and agree at time zero are equal. The radius `ρ₂` does not
depend on the interval or on `ε`. -/
theorem hasPathUniqueness (L R ρ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) :
    GPFilament.HasPathUniqueness L R ρ ρ₁ 𝔾 ↔
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → GPFilament.Background} {f f' : ℝ → ℝ → ℝ²} {β β' : ℝ → ℝ} {g g' : ℝ → ℝ → ℝ} {lam lam' : ℝ → ℝ},
      0 < T → 0 < δ → δ ≤ 1 / 2 → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.IsGraphPath L T ρ₂ ρ₁ b f β g lam → GPFilament.IsGraphPath L T ρ₂ ρ₁ b f' β' g' lam' →
      (∀ t ∈ Icc 0 T, GPFilament.toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)) =
        𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (f · t) (β t) s, GPFilament.backgroundJet (b t) δ 𝔠 s))) →
      (∀ t ∈ Icc 0 T, GPFilament.toCircle L (fun s ↦ (derivWithin (f' s) (Icc 0 T) t, derivWithin β' (Icc 0 T) t)) =
        𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (f' · t) (β' t) s, GPFilament.backgroundJet (b t) δ 𝔠 s))) →
      (∀ s, f s 0 = f' s 0) → β 0 = β' 0 → ∀ t ∈ Icc 0 T, (∀ s, f s t = f' s t) ∧ β t = β' t := Iff.rfl

/-- C12 from C10 and C16: Theorem 2 of the paper. For small `ε` the refined motion law has a solution on `[0, T]` that starts at the prescribed curve; it is the only one,
and it is `O(1/|log ε|)`-close to the prescribed flow in every Sobolev norm, together with its time derivatives. -/
theorem corrected_curve_of_inverse {L T δ : ℝ} [Fact (0 < L)] {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : GPFilament.IsVortexProfile w) (hδ : 0 < δ)
    (hinv : ∀ {R ρ ρ₁ 𝔞 c₀ : ℝ} {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
      {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} {b : ℝ → GPFilament.Background}, GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾 →
      (∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b) → GPFilament.HasLinearInverse hγ₀.time_pos 𝔾 b c₀)
    (huniq : ∀ {R ρ ρ₁ : ℝ} {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)} {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)},
      GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾 → GPFilament.HasPathUniqueness L R ρ ρ₁ 𝔾) :
    ∃ ε₀ > 0, ε₀ < Real.exp (-2) ∧ ∃ C : ℕ → ℝ, ∀ ε ∈ Ioo 0 ε₀, ∃ (γ : ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ),
      GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ a ∧
      (∀ γ' a', GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ' a' → ∀ t ∈ Icc 0 T, ∀ s, γ' s t = γ s t) ∧
      ∀ t ∈ Icc 0 T, |GPFilament.speed γ t - 1| ≤ C 0 * |Real.log ε|⁻¹ ∧
        ∀ m j, GPFilament.circleNorm L m (fun s ↦ iteratedDerivWithin j (fun t ↦ γ s t - γ₀ s t) (Icc 0 T) t) ≤ C (m + 2 * j) * |Real.log ε|⁻¹ :=
  GPFilament.corrected_curve_of_inverse hγ₀ hw hδ hinv huniq

/-- C8, C18: the values of `z_t` and its first four derivatives in space. -/
theorem rateJet (T : ℝ) (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) (t s : ℝ) :
    (GPFilament.rateJet T f β t s : (Fin 5 → ℝ²) × ℝ) = (GPFilament.derivs 5 (fun s ↦ derivWithin (f s) (Icc 0 T) t) s, derivWithin β (Icc 0 T) t) := rfl

/-- C8, C18: all the values that enter the coefficients of the linear equation. -/
theorem linearJet (T δ 𝔠 : ℝ) (b : ℝ → GPFilament.Background) (f : ℝ → ℝ → ℝ²) (β : ℝ → ℝ) (t s : ℝ) :
    (GPFilament.linearJet T δ 𝔠 b f β t s : (GPFilament.StateJet × GPFilament.BackgroundJet) × (Fin 5 → ℝ²) × ℝ) =
      ((GPFilament.stateJet (f · t) (β t) s, GPFilament.backgroundJet (b t) δ 𝔠 s), GPFilament.rateJet T f β t s) := rfl

/-- C18: a smooth map of the jets of C8 with values in the matrices, compatible with translations, along a path over `z`. The masses of its time
derivatives are tame in `z`; the constants do not depend on `δ` and `𝔠`. -/
theorem matrix_along_path {L T R 𝔞 A : ℝ} [Fact (0 < L)] (hT : 0 < T) {b : ℝ → GPFilament.Background} {W F : Set C(AddCircle L, GPFilament.LinearJet)}
    {𝒬 : C(AddCircle L, GPFilament.LinearJet) → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 3))} (hW : IsOpen W) (hFW : F ⊆ W) (hF : IsClosed F) (hFt : ∀ a : ℝ, ∀ u ∈ F, GPFilament.translateCircle a u ∈ F)
    (h𝒬 : ContDiffOn ℝ ∞ 𝒬 W) (h𝒬t : ∀ a : ℝ, ∀ u ∈ W, GPFilament.OpMatrix.IsTranslate L a (𝒬 u) (𝒬 (GPFilament.translateCircle a u))) :
    ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ} {z : GPFilament.graphSpace L T}, GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.graphSeminorm Fact.out hT 0 z ≤ A →
      let u := fun t ↦ GPFilament.toCircle L (GPFilament.linearJet T δ 𝔠 b (fun s t ↦ GPFilament.graphOf z t s) (GPFilament.meanOf z) t)
      (∀ t ∈ Icc 0 T, u t ∈ F) →
      GPFilament.IsSmoothMatrix T (fun t ↦ 𝒬 (u t)) ∧ ∀ m, Even m → ∀ j p : ℕ, 2 * j + p ≤ m → ∀ t ∈ Icc 0 T,
        (iteratedDerivWithin j (fun t ↦ 𝒬 (u t)) (Icc 0 T) t).mass p ≤ C m * (1 + GPFilament.pathSeminorm Fact.out hT (m + 10) z.1) :=
  GPFilament.matrix_along_path hT hW hFW hF hFt h𝒬 h𝒬t

/-- C18: one rapidly decreasing majorant for all times. The loss is two in the weight. -/
theorem rapid_majorant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {T : ℝ} (hT : 0 < T) {B : ℝ → GPFilament.OpMatrix F}
    (hB : GPFilament.IsSmoothMatrix T B) : ∃ c : ℤ → ℝ, GPFilament.IsRapid c ∧ (∀ t ∈ Icc 0 T, ∀ l, ‖B t l‖ ≤ c l) ∧
      ∀ q R : ℝ, (∀ t ∈ Icc 0 T, (B t).mass (q + 2) ≤ R) → ∑' l, GPFilament.freqWeight l ^ q * c l ≤ (∑' l : ℤ, GPFilament.freqWeight l ^ (-2 : ℝ)) * R :=
  GPFilament.rapid_majorant hT hB

/-- C8: the first and second vector of the periodic frame of the graph, with the first background vector as reference. -/
theorem Background.loopFrame (L lam : ℝ) (b : GPFilament.Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) :
    b.loopFrame L lam f g =
      let T := fun s ↦ lam⁻¹ • deriv (b.graph f g) s
      (GPFilament.periodicFrame₁ L T b.e₁, GPFilament.periodicFrame₂ L T b.e₁) := rfl

/-- C8: the variation of the graph in the direction `(y, η)`. -/
theorem Background.variation (b : GPFilament.Background) (y : ℝ → ℝ²) (η : ℝ → ℝ) (s : ℝ) :
    b.variation y η s =
      η s • deriv b.c s + y s 0 • b.e₁ s + y s 1 • b.e₂ s := rfl

/-- C8: `η` is the variation of the tangential component for the direction `(y, β)`: the speed stays constant, and the mean is `β`. -/
theorem Background.IsChartVariation (L : ℝ) (b : GPFilament.Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (y : ℝ → ℝ²) (β : ℝ) (η : ℝ → ℝ) :
    b.IsChartVariation L f g y β η ↔
      GPFilament.IsSmoothPeriodic L η ∧ GPFilament.circleMean L η = β ∧
      ∃ μ : ℝ, ∀ s, ⟪deriv (b.graph f g) s, deriv (b.variation y η) s⟫_ℝ = μ := Iff.rfl

/-- C8: the coordinates `W = 𝒮_z Y` on the side of Fourier coefficients: the two normal components of the variation in the frame of the loop, and in the
frequency zero the mean of its tangential component. -/
theorem Background.loopCoeff (L lam : ℝ) [Fact (0 < L)] (b : GPFilament.Background) (f : ℝ → ℝ²) (g : ℝ → ℝ) (y : ℝ → ℝ²) (η : ℝ → ℝ) (n : ℤ) :
    b.loopCoeff L lam f g y η n =
      let X := b.variation y η
      let w := AddCircle.fourierCoeff (GPFilament.toCircle L (GPFilament.frameComponents (b.loopFrame L lam f g).1 (b.loopFrame L lam f g).2 X)) n
      !₂[w 0, w 1, if n = 0 then ((GPFilament.circleMean L fun s ↦ ⟪X s, lam⁻¹ • deriv (b.graph f g) s⟫_ℝ : ℝ) : ℂ) else 0] := rfl

/-- C8: the projection of `ℂ³` to the normal components, as a map to `ℂ²`, and the inclusion of `ℂ²`. -/
theorem normalProj :
    GPFilament.normalProj =
      (Matrix.toEuclideanLin !![1, 0, 0; 0, 1, 0]).toContinuousLinearMap := rfl

/-- C8: the inclusion of `ℂ²` into `ℂ³`. -/
theorem normalIncl :
    GPFilament.normalIncl =
      (Matrix.toEuclideanLin !![1, 0; 0, 1; 0, 0]).toContinuousLinearMap := rfl

/-- C8: the multiplier of the principal operator `ℋ_ε`: `-(1 + δ (log ℓ + 𝔠)) p²/ℓ² + δ b_n`, with `p = 2πn + ϑ`. -/
theorem principalSymbol (ℓ ϑ δ 𝔠 : ℝ) (n : ℤ) :
    GPFilament.principalSymbol ℓ ϑ δ 𝔠 n =
      -((1 + δ * (Real.log ℓ + 𝔠)) * ((2 * Real.pi * n + ϑ) / ℓ) ^ 2) + δ * GPFilament.flatSymbol ℓ ϑ n := rfl

/-- C8: the coefficients of the linear equation in the coordinates of the loop, with bounded part `Q` (paper, `exact-fixed-space-linear-system`). -/
theorem chartSystem (L δ 𝔠 : ℝ) [Fact (0 < L)] (b : ℝ → GPFilament.Background) (f : ℝ → ℝ → ℝ²) (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ) (Q : ℝ → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 3))) :
    (∀ t n, (GPFilament.chartSystem L δ 𝔠 b f g lam Q).P t n =
      let ϑ := L * GPFilament.frameConnection ((b t).loopFrame L (lam t) (f · t) (g · t)).1 ((b t).loopFrame L (lam t) (f · t) (g · t)).2 0
      GPFilament.normalIncl ∘L GPFilament.rotSymbol (GPFilament.principalSymbol (L * lam t) ϑ δ 𝔠 n) (GPFilament.principalSymbol (L * lam t) (-ϑ) δ 𝔠 n) ∘L GPFilament.normalProj) ∧
    (∀ t j, (GPFilament.chartSystem L δ 𝔠 b f g lam Q).A t j =
      let Γ := (b t).graph (f · t) (g · t)
      AddCircle.fourierCoeff (GPFilament.toCircle L fun s ↦ (((GPFilament.liftComponent L (lam t) Γ (GPFilament.loopVelocity L δ 𝔠 (lam t) Γ) s
        - δ * GPFilament.tangentialField L (lam t) Γ s) / (L * lam t) : ℝ) : ℂ)) j • (GPFilament.normalIncl ∘L GPFilament.normalProj)) ∧
    (∀ t j, (GPFilament.chartSystem L δ 𝔠 b f g lam Q).M t j =
      let Γ := (b t).graph (f · t) (g · t)
      let e := (b t).loopFrame L (lam t) (f · t) (g · t)
      GPFilament.normalIncl ∘L (AddCircle.fourierCoeff (GPFilament.toCircle L fun s ↦ GPFilament.curvatureLog (GPFilament.normalCurvature (lam t) Γ e.1 e.2 s)) j) ∘L GPFilament.normalProj) ∧
    (∀ t j k, (GPFilament.chartSystem L δ 𝔠 b f g lam Q).Q t j k = Q t j k) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- C8: the Fourier coefficients of a direction `(y, β)`. -/
theorem directionCoeff (L : ℝ) [Fact (0 < L)] (y : ℝ → ℝ²) (β : ℝ) (n : ℤ) :
    GPFilament.directionCoeff L y β n =
      !₂[AddCircle.fourierCoeff (GPFilament.toCircle L fun s ↦ (y s 0 : ℂ)) n, AddCircle.fourierCoeff (GPFilament.toCircle L fun s ↦ (y s 1 : ℂ)) n, if n = 0 then (β : ℂ) else 0] := rfl

/-- C8: the sequences whose last component has the frequency zero only. -/
theorem HasMeanMode (V : ℤ → (EuclideanSpace ℂ (Fin 3))) :
    GPFilament.HasMeanMode V ↔
      ∀ n ≠ 0, V n 2 = 0 := Iff.rfl

/-- C8: in the coordinates of the loop the linearised curve equation at an arbitrary path is a system of the form of C9. The coordinates and the bounded
part are smooth functions of the jets with values in the bounded operators, uniformly in `ε`. -/
theorem linear_chart_equation {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, GPFilament.LinearJet)) (𝒮 𝒮' 𝒬 : C(AddCircle L, GPFilament.LinearJet) → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 3))), IsOpen W ∧
      F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, GPFilament.translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒮 W ∧ ContDiffOn ℝ ∞ 𝒮' W ∧ ContDiffOn ℝ ∞ 𝒬 W ∧
      (∀ a : ℝ, ∀ u ∈ W, GPFilament.translateCircle a u ∈ W ∧ GPFilament.OpMatrix.IsTranslate L a (𝒮 u) (𝒮 (GPFilament.translateCircle a u)) ∧
        GPFilament.OpMatrix.IsTranslate L a (𝒮' u) (𝒮' (GPFilament.translateCircle a u)) ∧ GPFilament.OpMatrix.IsTranslate L a (𝒬 u) (𝒬 (GPFilament.translateCircle a u))) ∧
      (∀ u ∈ W, ∀ V : ℤ → (EuclideanSpace ℂ (Fin 3)), GPFilament.IsRapid V → GPFilament.HasMeanMode V → GPFilament.HasMeanMode ((𝒮 u).apply V) ∧ GPFilament.HasMeanMode ((𝒮' u).apply V) ∧
        GPFilament.HasMeanMode ((𝒬 u).apply V) ∧ (𝒮 u).apply ((𝒮' u).apply V) = V ∧ (𝒮' u).apply ((𝒮 u).apply V) = V) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → GPFilament.Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < δ →
        GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.IsGraphPath L T ρ₂ ρ₁ b f β g lam →
        let u := fun t ↦ GPFilament.toCircle L (GPFilament.linearJet T δ 𝔠 b f β t)
        (∀ t ∈ Icc 0 T, u t ∈ F ∧ ∀ {y : ℝ → ℝ²} {βy : ℝ} {η : ℝ → ℝ}, ContDiff ℝ ∞ y → Function.Periodic y L →
          (b t).IsChartVariation L (f · t) (g · t) y βy η →
          (b t).loopCoeff L (lam t) (f · t) (g · t) y η = (𝒮 (u t)).apply (GPFilament.directionCoeff L y βy)) ∧
        ∀ {y r : ℝ → ℝ → ℝ²} {βy βr : ℝ → ℝ}, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2, βy p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Function.Periodic (y · t) L) → ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (r p.1 p.2, βr p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Function.Periodic (r · t) L) →
          (∀ t ∈ Icc 0 T, GPFilament.toCircle L (fun s ↦ (derivWithin (y s) (Icc 0 T) t, derivWithin βy (Icc 0 T) t)) =
            fderiv ℝ 𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (f · t) (β t) s, GPFilament.backgroundJet (b t) δ 𝔠 s)) (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (y · t) (βy t) s, 0))
              + GPFilament.toCircle L fun s ↦ (r s t, βr t)) →
          ∀ t ∈ Icc 0 T, ∀ n : ℤ,
            HasDerivWithinAt (fun τ ↦ (𝒮 (u τ)).apply (GPFilament.directionCoeff L (y · τ) (βy τ)) n)
              ((GPFilament.chartSystem L δ 𝔠 b f g lam fun τ ↦ 𝒬 (u τ)).apply δ⁻¹ t ((𝒮 (u t)).apply (GPFilament.directionCoeff L (y · t) (βy t))) n
                + (𝒮 (u t)).apply (GPFilament.directionCoeff L (r · t) (βr t)) n) (Icc 0 T) t :=
  GPFilament.linear_chart_equation h𝔾

/-- The conclusion of C8, as the hypothesis of C10 and C16. -/
theorem hasChartEquation (L R ρ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) :
    GPFilament.HasChartEquation L R ρ ρ₁ 𝔾 ↔
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, GPFilament.LinearJet)) (𝒮 𝒮' 𝒬 : C(AddCircle L, GPFilament.LinearJet) → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 3))), IsOpen W ∧
      F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, GPFilament.translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒮 W ∧ ContDiffOn ℝ ∞ 𝒮' W ∧ ContDiffOn ℝ ∞ 𝒬 W ∧
      (∀ a : ℝ, ∀ u ∈ W, GPFilament.translateCircle a u ∈ W ∧ GPFilament.OpMatrix.IsTranslate L a (𝒮 u) (𝒮 (GPFilament.translateCircle a u)) ∧
        GPFilament.OpMatrix.IsTranslate L a (𝒮' u) (𝒮' (GPFilament.translateCircle a u)) ∧ GPFilament.OpMatrix.IsTranslate L a (𝒬 u) (𝒬 (GPFilament.translateCircle a u))) ∧
      (∀ u ∈ W, ∀ V : ℤ → (EuclideanSpace ℂ (Fin 3)), GPFilament.IsRapid V → GPFilament.HasMeanMode V → GPFilament.HasMeanMode ((𝒮 u).apply V) ∧ GPFilament.HasMeanMode ((𝒮' u).apply V) ∧
        GPFilament.HasMeanMode ((𝒬 u).apply V) ∧ (𝒮 u).apply ((𝒮' u).apply V) = V ∧ (𝒮' u).apply ((𝒮 u).apply V) = V) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → GPFilament.Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, 0 < T → 0 < δ →
        GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.IsGraphPath L T ρ₂ ρ₁ b f β g lam →
        let u := fun t ↦ GPFilament.toCircle L (GPFilament.linearJet T δ 𝔠 b f β t)
        (∀ t ∈ Icc 0 T, u t ∈ F ∧ ∀ {y : ℝ → ℝ²} {βy : ℝ} {η : ℝ → ℝ}, ContDiff ℝ ∞ y → Function.Periodic y L →
          (b t).IsChartVariation L (f · t) (g · t) y βy η →
          (b t).loopCoeff L (lam t) (f · t) (g · t) y η = (𝒮 (u t)).apply (GPFilament.directionCoeff L y βy)) ∧
        ∀ {y r : ℝ → ℝ → ℝ²} {βy βr : ℝ → ℝ}, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2, βy p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Function.Periodic (y · t) L) → ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (r p.1 p.2, βr p.2)) (univ ×ˢ Icc 0 T) →
          (∀ t ∈ Icc 0 T, Function.Periodic (r · t) L) →
          (∀ t ∈ Icc 0 T, GPFilament.toCircle L (fun s ↦ (derivWithin (y s) (Icc 0 T) t, derivWithin βy (Icc 0 T) t)) =
            fderiv ℝ 𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (f · t) (β t) s, GPFilament.backgroundJet (b t) δ 𝔠 s)) (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (y · t) (βy t) s, 0))
              + GPFilament.toCircle L fun s ↦ (r s t, βr t)) →
          ∀ t ∈ Icc 0 T, ∀ n : ℤ,
            HasDerivWithinAt (fun τ ↦ (𝒮 (u τ)).apply (GPFilament.directionCoeff L (y · τ) (βy τ)) n)
              ((GPFilament.chartSystem L δ 𝔠 b f g lam fun τ ↦ 𝒬 (u τ)).apply δ⁻¹ t ((𝒮 (u t)).apply (GPFilament.directionCoeff L (y · t) (βy t))) n
                + (𝒮 (u t)).apply (GPFilament.directionCoeff L (r · t) (βr t)) n) (Icc 0 T) t := Iff.rfl

/-- The conclusion of C19, as the hypothesis of C10 and C16. -/
theorem hasChartCoefficients (L R ρ ρ₁ : ℝ) [Fact (0 < L)] :
    GPFilament.HasChartCoefficients L R ρ ρ₁ ↔
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, GPFilament.LinearJet)) (𝒜 ℳ : C(AddCircle L, GPFilament.LinearJet) → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 3))) (ℓ ϑ : C(AddCircle L, GPFilament.LinearJet) → ℝ),
      IsOpen W ∧ F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, GPFilament.translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒜 W ∧ ContDiffOn ℝ ∞ ℳ W ∧ ContDiffOn ℝ ∞ ℓ W ∧ ContDiffOn ℝ ∞ ϑ W ∧ (∀ u ∈ W, 0 < ℓ u) ∧
      (∀ a : ℝ, ∀ u ∈ W, GPFilament.translateCircle a u ∈ W ∧ GPFilament.OpMatrix.IsTranslate L a (𝒜 u) (𝒜 (GPFilament.translateCircle a u)) ∧
        GPFilament.OpMatrix.IsTranslate L a (ℳ u) (ℳ (GPFilament.translateCircle a u)) ∧ ℓ (GPFilament.translateCircle a u) = ℓ u ∧ ϑ (GPFilament.translateCircle a u) = ϑ u) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → GPFilament.Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Q : ℝ → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 3))}, 0 < T → 0 < δ →
        GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.IsGraphPath L T ρ₂ ρ₁ b f β g lam → ∀ t ∈ Icc 0 T,
          let u := GPFilament.toCircle L (GPFilament.linearJet T δ 𝔠 b f β t)
          u ∈ F ∧ ℓ u = L * lam t ∧
          ϑ u = L * GPFilament.frameConnection ((b t).loopFrame L (lam t) (f · t) (g · t)).1 ((b t).loopFrame L (lam t) (f · t) (g · t)).2 0 ∧
          ∀ j k, 𝒜 u j k = (GPFilament.chartSystem L δ 𝔠 b f g lam Q).A t j ∧ ℳ u j k = (GPFilament.chartSystem L δ 𝔠 b f g lam Q).M t j := Iff.rfl

/-- C10 from C8 and C19: the linearised curve equation has a unique smooth solution, with the loss of 20 derivatives and with constants that do not
depend on `ε` (Proposition 4.8). -/
theorem linear_curve_inverse_of_chart {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (h₈ : GPFilament.HasChartEquation L R ρ ρ₁ 𝔾) (h₁₉ : GPFilament.HasChartCoefficients L R ρ ρ₁) : GPFilament.HasLinearInverse hT 𝔾 b c₀ :=
  GPFilament.linear_curve_inverse_of_chart hT h𝔾 hb h₈ h₁₉

/-- C19: the transport and the logarithmic coefficient of `chartSystem`, the length `ℓ = L λ` and the total connection `ϑ` are smooth functions of the
jets of C8, compatible with translations. The first two are matrices that do not depend on the column. -/
theorem chart_coefficients {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∃ (W F : Set C(AddCircle L, GPFilament.LinearJet)) (𝒜 ℳ : C(AddCircle L, GPFilament.LinearJet) → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 3))) (ℓ ϑ : C(AddCircle L, GPFilament.LinearJet) → ℝ),
      IsOpen W ∧ F ⊆ W ∧ IsClosed F ∧ (∀ a : ℝ, ∀ u ∈ F, GPFilament.translateCircle a u ∈ F) ∧
      ContDiffOn ℝ ∞ 𝒜 W ∧ ContDiffOn ℝ ∞ ℳ W ∧ ContDiffOn ℝ ∞ ℓ W ∧ ContDiffOn ℝ ∞ ϑ W ∧ (∀ u ∈ W, 0 < ℓ u) ∧
      (∀ a : ℝ, ∀ u ∈ W, GPFilament.translateCircle a u ∈ W ∧ GPFilament.OpMatrix.IsTranslate L a (𝒜 u) (𝒜 (GPFilament.translateCircle a u)) ∧
        GPFilament.OpMatrix.IsTranslate L a (ℳ u) (ℳ (GPFilament.translateCircle a u)) ∧ ℓ (GPFilament.translateCircle a u) = ℓ u ∧ ϑ (GPFilament.translateCircle a u) = ϑ u) ∧
      ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → GPFilament.Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Q : ℝ → GPFilament.OpMatrix (EuclideanSpace ℂ (Fin 3))}, 0 < T → 0 < δ →
        GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.IsGraphPath L T ρ₂ ρ₁ b f β g lam → ∀ t ∈ Icc 0 T,
          let u := GPFilament.toCircle L (GPFilament.linearJet T δ 𝔠 b f β t)
          u ∈ F ∧ ℓ u = L * lam t ∧
          ϑ u = L * GPFilament.frameConnection ((b t).loopFrame L (lam t) (f · t) (g · t)).1 ((b t).loopFrame L (lam t) (f · t) (g · t)).2 0 ∧
          ∀ j k, 𝒜 u j k = (GPFilament.chartSystem L δ 𝔠 b f g lam Q).A t j ∧ ℳ u j k = (GPFilament.chartSystem L δ 𝔠 b f g lam Q).M t j :=
  GPFilament.chart_coefficients h𝔾

/-- C10: the linearised curve equation has a unique smooth solution, with the loss of 20 derivatives and with constants that do not depend on `ε`
(Proposition 4.8). -/
theorem linear_curve_inverse {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r > 0, ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 r' : ℝ} {M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L)}
      {D : GPFilament.graphSpace L T → GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L}, r' ≤ r → 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → GPFilament.IsDataSeminorm Fact.out hT M →
      GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r' b D → ∀ z, GPFilament.graphSeminorm Fact.out hT 0 z ≤ r' → ∀ d, ∃ w, D z w = d ∧
        (∀ w', D z w' = d → w' = w) ∧ ∀ n, GPFilament.graphSeminorm Fact.out hT n w ≤ C n * (M (n + 1) d + (1 + GPFilament.graphSeminorm Fact.out hT (n + 1) z) * M 1 d) :=
  GPFilament.linear_curve_inverse hT h𝔾 hb

/-- C11: the curve equation is a smooth tame problem, with constants and a low ball that do not depend on `ε`. -/
theorem uniform_nash_moser {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L), GPFilament.IsDataSeminorm Fact.out hT M ∧
      GPFilament.NashMoser.IsGraded (GPFilament.graphSeminorm (L := L) Fact.out hT) ∧ GPFilament.NashMoser.IsGradedComplete (GPFilament.graphSeminorm (L := L) Fact.out hT) ∧ GPFilament.NashMoser.IsGraded (X := GPFilament.graphSpace L T × GPFilament.initialSpace L) M ∧
      ∃ r > 0, r ≤ 1 ∧ ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ}, 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ →
        ∃ Φ D Q Ψ S, GPFilament.NashMoser.IsSmoothTameProblem (Y := GPFilament.graphSpace L T × GPFilament.initialSpace L) C r (GPFilament.graphSeminorm (L := L) Fact.out hT) M Φ D Q Ψ S ∧
          GPFilament.IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r b D :=
  GPFilament.uniform_nash_moser hT h𝔾 hb

/-- C16: two smooth paths of small graphs that solve the curve equation and agree at time zero are equal. The radius `ρ₂` does not depend on the interval
or on `ε`. -/
theorem graph_path_unique {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ ρ₂ > 0, ρ₂ ≤ ρ ∧ ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → GPFilament.Background} {f f' : ℝ → ℝ → ℝ²} {β β' : ℝ → ℝ} {g g' : ℝ → ℝ → ℝ} {lam lam' : ℝ → ℝ},
      0 < T → 0 < δ → δ ≤ 1 / 2 → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.IsGraphPath L T ρ₂ ρ₁ b f β g lam → GPFilament.IsGraphPath L T ρ₂ ρ₁ b f' β' g' lam' →
      (∀ t ∈ Icc 0 T, GPFilament.toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)) =
        𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (f · t) (β t) s, GPFilament.backgroundJet (b t) δ 𝔠 s))) →
      (∀ t ∈ Icc 0 T, GPFilament.toCircle L (fun s ↦ (derivWithin (f' s) (Icc 0 T) t, derivWithin β' (Icc 0 T) t)) =
        𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (f' · t) (β' t) s, GPFilament.backgroundJet (b t) δ 𝔠 s))) →
      (∀ s, f s 0 = f' s 0) → β 0 = β' 0 → ∀ t ∈ Icc 0 T, (∀ s, f s t = f' s t) ∧ β t = β' t :=
  GPFilament.graph_path_unique h𝔾

/-- C13: Corollary 4.9 of the paper, over a background that solves the binormal flow. The residual at the origin is `O(δ)`. For small data there is a unique
solution in a fixed ball, with a tame estimate for differences, and a family of data that is `C²` in a parameter has a `C²` family of solutions. All
constants are independent of `ε`. -/
theorem forced_family {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hflow : ∀ t ∈ Icc 0 T, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s) :
    ∃ M : ℕ → Seminorm ℝ (GPFilament.graphSpace L T × GPFilament.initialSpace L), GPFilament.IsDataSeminorm Fact.out hT M ∧
      ∃ r > 0, ∃ η > 0, η ≤ r ∧ ∃ κ > 0, ∃ δ₀ > 0, ∃ C : ℕ → ℝ, ∀ {δ 𝔠 : ℝ}, 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ →
        ∃ (Φ : GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L) (D : GPFilament.graphSpace L T → GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L),
          GPFilament.IsCurveMap hT 𝔾 δ 𝔠 r b Φ ∧ GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r b D ∧ (∀ n, M n (Φ 0) ≤ C n * δ) ∧
          (∀ d, M 24 d ≤ κ → ∃ z, Φ z = d ∧ GPFilament.graphSeminorm Fact.out hT 2 z ≤ η ∧
            (∀ z', GPFilament.graphSeminorm Fact.out hT 2 z' ≤ η → Φ z' = d → z' = z) ∧
            ∀ n, GPFilament.graphSeminorm Fact.out hT n z ≤ C n * (δ + M (n + 12) d)) ∧
          (∀ z z', GPFilament.graphSeminorm Fact.out hT 2 z ≤ η → GPFilament.graphSeminorm Fact.out hT 2 z' ≤ η → M 24 (Φ z) ≤ κ → M 24 (Φ z') ≤ κ →
            ∀ n, GPFilament.graphSeminorm Fact.out hT n (z - z') ≤ C n * (M (n + 12) (Φ z - Φ z')
              + (1 + M (n + 12) (Φ z) + M (n + 12) (Φ z')) * M 1 (Φ z - Φ z'))) ∧
          ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P} {d : P → GPFilament.graphSpace L T × GPFilament.initialSpace L}
            {d' : P → P →ₗ[ℝ] GPFilament.graphSpace L T × GPFilament.initialSpace L} {d'' : P → P →ₗ[ℝ] P →ₗ[ℝ] GPFilament.graphSpace L T × GPFilament.initialSpace L},
            IsOpen V → (∀ p ∈ V, M 24 (d p) ≤ κ) → (∀ n, ∀ p ∈ V, GPFilament.NashMoser.IsGradeC2 (M n) d d' d'' p) →
            ∃ (z : P → GPFilament.graphSpace L T) (z' : P → P →ₗ[ℝ] GPFilament.graphSpace L T) (z'' : P → P →ₗ[ℝ] P →ₗ[ℝ] GPFilament.graphSpace L T),
              (∀ p ∈ V, Φ (z p) = d p ∧ GPFilament.graphSeminorm Fact.out hT 2 (z p) ≤ η) ∧ (∀ p ∈ V, ∀ h, D (z p) (z' p h) = d' p h) ∧
              ∀ n, ∀ p ∈ V, GPFilament.NashMoser.IsGradeC2 (GPFilament.graphSeminorm Fact.out hT n) z z' z'' p :=
  GPFilament.forced_family hT h𝔾 hb hflow

/-- C12: Theorem 2 of the paper. For small `ε` the refined motion law has a solution on `[0, T]` that starts at the prescribed curve; it is the only one,
and it is `O(1/|log ε|)`-close to the prescribed flow in every Sobolev norm, together with its time derivatives. -/
theorem corrected_curve {L T δ : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : GPFilament.IsVortexProfile w) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ε₀ < Real.exp (-2) ∧ ∃ C : ℕ → ℝ, ∀ ε ∈ Ioo 0 ε₀, ∃ (γ : ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ),
      GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ a ∧
      (∀ γ' a', GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ' a' → ∀ t ∈ Icc 0 T, ∀ s, γ' s t = γ s t) ∧
      ∀ t ∈ Icc 0 T, |GPFilament.speed γ t - 1| ≤ C 0 * |Real.log ε|⁻¹ ∧
        ∀ m j, GPFilament.circleNorm L m (fun s ↦ iteratedDerivWithin j (fun t ↦ γ s t - γ₀ s t) (Icc 0 T) t) ≤ C (m + 2 * j) * |Real.log ε|⁻¹ :=
  GPFilament.corrected_curve hγ₀ hw hδ

/-- P1: the ray from `x` in the direction `e` does not meet the curve. -/
theorem isFreeRay (c : ℝ → ℝ³) (x e : ℝ³) : GPFilament.IsFreeRay c x e ↔ ‖e‖ = 1 ∧ ∀ s, 0 < ‖x - c s‖ + ⟪x - c s, e⟫_ℝ := Iff.rfl

/-- P1: the integral of the Biot–Savart field along a ray from infinity, in closed form. -/
theorem rayPhase (L : ℝ) (c : ℝ → ℝ³) (e x : ℝ³) : GPFilament.rayPhase L c e x =
    -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L, ⟪deriv c s ×ₑ (x - c s), e⟫_ℝ / (‖x - c s‖ * (‖x - c s‖ + ⟪x - c s, e⟫_ℝ)) := rfl

/-- P1: the unit phase `e^{iφ}` of a closed curve. -/
theorem loopPhase (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : GPFilament.loopPhase L c x =
    open Classical in if h : ∃ e, GPFilament.IsFreeRay c x e then Complex.exp (Complex.I * (GPFilament.rayPhase L c h.choose x : ℂ)) else 1 := rfl

/-- P1: the points outside the curves of a family. -/
theorem curveExterior {P : Type*} (K : Set P) (γ : ℝ → P → ℝ³) : GPFilament.curveExterior K γ = {p | p.2 ∈ K ∧ ∀ s, p.1 ≠ γ s p.2} := rfl

/-- P1: outside the curve there is a free ray. -/
theorem exists_freeRay {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hp : Function.Periodic c L) {x : ℝ³} (hx : ∀ s, x ≠ c s) :
    ∃ e, GPFilament.IsFreeRay c x e :=
  GPFilament.exists_freeRay hL hc hp hx

/-- P1: the phase does not depend on the ray. -/
theorem loopPhase_eq {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hp : Function.Periodic c L) {x e : ℝ³} (he : GPFilament.IsFreeRay c x e) :
    GPFilament.loopPhase L c x = Complex.exp (Complex.I * (GPFilament.rayPhase L c e x : ℂ)) :=
  GPFilament.loopPhase_eq hL hc hp he

/-- P1 (Lemma 3.1 and `phasetexact`): the phase is smooth in the point and in the parameters. Its derivative in the point is the Biot–Savart field,
and its derivative in the parameters is the integral `loopPhaseRate` for the velocity of the curve. -/
theorem solid_angle_phase {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L : ℝ} (hL : 0 < L) {K : Set P} (hconv : Convex ℝ K) (hK : UniqueDiffOn ℝ K) {γ : ℝ → P → ℝ³} (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (univ ×ˢ K))
    (hp : ∀ v ∈ K, Function.Periodic (γ · v) L) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × P ↦ GPFilament.loopPhase L (γ · p.2) p.1) (GPFilament.curveExterior K γ) ∧
      ∀ p ∈ GPFilament.curveExterior K γ, ‖GPFilament.loopPhase L (γ · p.2) p.1‖ = 1 ∧ ∀ w : ℝ³ × P,
        fderivWithin ℝ (fun p : ℝ³ × P ↦ GPFilament.loopPhase L (γ · p.2) p.1) (GPFilament.curveExterior K γ) p w =
          Complex.I * ((⟪GPFilament.loopBiotSavart L (γ · p.2) p.1, w.1⟫_ℝ + GPFilament.loopPhaseRate L (γ · p.2) (fun s ↦ fderivWithin ℝ (γ s) K p.2 w.2) p.1 : ℝ) : ℂ)
            * GPFilament.loopPhase L (γ · p.2) p.1 :=
  GPFilament.solid_angle_phase hL hconv hK hγ hp

/-- P1, one curve: the phase gradient is the Biot–Savart field, and the phase is harmonic. -/
theorem loopPhase_curve {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hp : Function.Periodic c L) {x : ℝ³} (hx : ∀ s, x ≠ c s) :
    GPFilament.phaseGradient (GPFilament.loopPhase L c) x = GPFilament.loopBiotSavart L c x ∧
      Δ (GPFilament.loopPhase L c) x = -((‖GPFilament.loopBiotSavart L c x‖ ^ 2 : ℝ) : ℂ) * GPFilament.loopPhase L c x ∧
      ∑ j : Fin 3, fderiv ℝ (GPFilament.loopBiotSavart L c) x (EuclideanSpace.single j 1) j = 0 :=
  GPFilament.loopPhase_curve hL hc hp hx

/-- P1, a family on a time interval: the time derivative of the phase at a fixed point. -/
theorem loopPhase_time {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {γ : ℝ → ℝ → ℝ³} (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Function.Periodic (γ · t) L) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (hx : ∀ s, x ≠ γ s t) :
    derivWithin (fun t ↦ GPFilament.loopPhase L (γ · t) x) (Icc 0 T) t =
      Complex.I * (GPFilament.loopPhaseRate L (γ · t) (fun s ↦ derivWithin (γ s) (Icc 0 T) t) x : ℂ) * GPFilament.loopPhase L (γ · t) x :=
  GPFilament.loopPhase_time hL hT hγ hp ht hx

/-- P1: the phase is one at infinity. -/
theorem loopPhase_tendsto {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hp : Function.Periodic c L) :
    Tendsto (GPFilament.loopPhase L c) (Bornology.cobounded ℝ³) (𝓝 1) :=
  GPFilament.loopPhase_tendsto hL hc hp

/-- L1: The density of the energy norm `‖z‖²` of `𝓗_W` on the block of mode `k`, in the notation of `blockDensity`. -/
theorem blockEnergy (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) (r : ℝ) : GPFilament.blockEnergy w k α β r =
  (deriv α r ^ 2 + deriv β r ^ 2 + ((k ^ 2 + 1) * (α r ^ 2 + β r ^ 2) - 4 * k * (α r * β r)) / r ^ 2
    + (α r ^ 2 + β r ^ 2) / (1 + r ^ 2) + w r ^ 2 * β r ^ 2) * r := rfl

/-- L1: The form `p_R` of the paper on one block: the form on the disc of radius `R` without the boundary term of the modulus. -/
theorem discBlock (w : ℝ → ℝ) (k : ℕ) (α β : ℝ → ℝ) (R : ℝ) : GPFilament.discBlock w k α β R =
  (∫ r in (0 : ℝ)..R, GPFilament.blockDensity w k α β r) - R * logDeriv w R * (α R ^ 2 + β R ^ 2) := rfl

/-- L1: The measurement of the translation field on the block of mode one, with the weight `χ`. -/
theorem blockMoment (w χ : ℝ → ℝ) (α β : ℝ → ℝ) (R : ℝ) : GPFilament.blockMoment w χ α β R = ∫ r in (0 : ℝ)..R, χ r * (w r / r * α r + deriv w r * β r) * r := rfl

/-- L1: the form on large discs controls the energy, with constants that depend neither on the radius nor on the mode. On mode one the translation field is
measured by `χ`. -/
theorem planar_coercivity {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) :
    ∃ κ > 0, ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ k : ℕ, 1 ≤ k → ∀ {α β : ℝ → ℝ}, ContDiff ℝ 1 α → ContDiff ℝ 1 β →
      (∃ D, ∀ r ∈ Ioc 0 R, |α r - β r| ≤ D * r) → (k ≠ 1 → ∃ D, ∀ r ∈ Ioc 0 R, |α r| ≤ D * r) →
      IntervalIntegrable (GPFilament.blockEnergy w k α β) volume 0 R ∧
        κ * ∫ r in (0 : ℝ)..R, GPFilament.blockEnergy w k α β r ≤ GPFilament.discBlock w k α β R + if k = 1 then C * GPFilament.blockMoment w χ α β R ^ 2 else 0 :=
  GPFilament.planar_coercivity hw hχ hχ₀ hχ₁ hχ₂

/-- L1, the amplitude in mode zero: the field `a(r) i · i e^{iθ}` with `a = w g`, so `g = a / w`. -/
theorem amplitude_coercivity {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 3, ∀ {a : ℝ → ℝ}, ContDiff ℝ 1 a → a 0 = 0 →
    ∫ r in (0 : ℝ)..R, (deriv a r ^ 2 + a r ^ 2 / r ^ 2 + a r ^ 2 / w r ^ 2) * r ≤
      C * ∫ r in (0 : ℝ)..R, ((deriv a r - logDeriv w r * a r) ^ 2 + 2 * w r ^ 2 * a r ^ 2) * r :=
  GPFilament.amplitude_coercivity hw

/-- I3: The radial cutoff of the matching disc: it is `1` for `‖y‖ ≤ 7R/8` and `0` for `‖y‖ ≥ 15R/16`. -/
theorem matchingCutoff (R : ℝ) (y : ℝ²) : GPFilament.matchingCutoff R y = Real.smoothTransition ((225 - 256 * (‖y‖ / R) ^ 2) / 29) := rfl

/-- I3: The hypotheses (5.15) and (5.16) of Lemma 5.3 for a source on the disc of radius `R`, in the notation of `HasOrder`. -/
theorem isMatchingSource (w : ℝ → ℝ) (R : ℝ) (n : ℕ) (A : ℝ) (h : ℝ² → ℂ) : GPFilament.IsMatchingSource w R n A h ↔
    (ContDiffOn ℝ ∞ h (Metric.ball 0 R)) ∧
    (∀ k ≤ n, ∀ y, ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ k h y‖ ≤ A) ∧
    (∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ → ‖y‖ < R →
    ‖iteratedFDeriv ℝ k (fun y ↦ (GLSolvability.psi w h y).re) y‖ ≤ A * ‖y‖ ^ (-2 - k : ℝ) * (1 + Real.log ‖y‖) ^ 2) ∧
    (∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ → ‖y‖ < R →
    ‖iteratedFDeriv ℝ k (fun y ↦ (GLSolvability.psi w h y).im) y‖ ≤ A * ‖y‖ ^ (-1 - k : ℝ) * (1 + Real.log ‖y‖) ^ 2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- I3: The source of Lemma 5.3 after the cutoff. -/
theorem exists_matchingSource {R : ℝ} (hR : 0 < R) {h : ℝ² → ℂ} (hh : ContDiffOn ℝ ∞ h (Metric.ball 0 R)) :
    ∃ g : GPFilament.planarSource, ∀ y, (g : ℝ² → ℂ) y = -(GPFilament.matchingCutoff R y : ℂ) * h y :=
  GPFilament.exists_matchingSource hR hh

/-- I3 (Lemma 5.3): the normalised planar inverse solves the equation on the disc of radius `7R/8`, with bounds that depend on `R` only through a logarithm. The
bound holds on the whole plane, so no growing branch is present. -/
theorem matching_inverse {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) : ∃ (C : ℝ) (L : ℕ), ∀ {R A : ℝ} {h : ℝ² → ℂ} {g : GPFilament.planarSource}, 8 ≤ R →
    GPFilament.IsMatchingSource w R (4 * m + 20) A h → (∀ y, (g : ℝ² → ℂ) y = -(GPFilament.matchingCutoff R y : ℂ) * h y) → GLSolvability.SatisfiesOrthogonality w g →
      (∀ y, ‖y‖ ≤ 7 / 8 * R → GLSolvability.linearizedOp w (GPFilament.normalizedLowInverse hw g) y = -h y) ∧
      GPFilament.HasOrder w m (C * A * (1 + Real.log R) ^ 2) 0 (-1) L (GPFilament.normalizedLowInverse hw g) ∧
      ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j (GPFilament.normalizedLowInverse hw g) y‖ ≤
        C * A * (1 + Real.log R) ^ 2 * (1 + ‖y‖) ^ (-j : ℝ) * (1 + Real.log (1 + ‖y‖)) ^ L :=
  GPFilament.matching_inverse hw m

/-- I3: The inverse maps smooth families to smooth families and commutes with the derivatives in the parameters. -/
theorem normalizedLowInverse_family {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {R : ℝ}
    {H : P → GPFilament.planarSource} (hconv : Convex ℝ U) (hU : UniqueDiffOn ℝ U) (hH : ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ (H z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ))
    (hs : ∀ a ∈ U, ∀ y, R ≤ ‖y‖ → (H a : ℝ² → ℂ) y = 0) :
    ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ GPFilament.normalizedLowInverse hw (H z.1) z.2) (U ×ˢ univ) ∧
      ∀ a ∈ U, ∀ (v : P) (H' : GPFilament.planarSource), (∀ y, (H' : ℝ² → ℂ) y = fderivWithin ℝ (fun a ↦ (H a : ℝ² → ℂ) y) U a v) →
        ∀ y, fderivWithin ℝ (fun a ↦ GPFilament.normalizedLowInverse hw (H a) y) U a v = GPFilament.normalizedLowInverse hw H' y :=
  GPFilament.normalizedLowInverse_family hw hconv hU hH hs

/-- I3: The mean of the phase component of a source on the circle of radius `r`. -/
theorem phaseMean (w : ℝ → ℝ) (h : ℝ² → ℂ) (r : ℝ) : GPFilament.phaseMean w h r = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, (GLSolvability.psi w h (EuclideanSpace.polar r θ)).re := rfl

/-- I3: The projection of a source to the mean of its phase component. It keeps every order, with the same constant. -/
theorem exists_phaseMean_projection {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ Q : GPFilament.planarSource →ₗ[ℝ] GPFilament.planarSource,
    ∀ h : GPFilament.planarSource, (∀ y ≠ 0, (Q h : ℝ² → ℂ) y = Complex.I * GLSolvability.vortex w y * (GPFilament.phaseMean w h ‖y‖ : ℂ)) ∧
      GLSolvability.SatisfiesOrthogonality w (Q h) ∧ (∀ r > 0, GPFilament.phaseMean w (h - Q h : GPFilament.planarSource) r = 0) ∧
      ∀ (n : ℕ) (A a b c : ℝ), GPFilament.HasOrder w n A a b 0 h → GPFilament.HasOrder w n A a c 0 (Q h) :=
  GPFilament.exists_phaseMean_projection hw

/-- I3: The estimate behind (5.36): without a mean phase the source of order `-3`, `-1` gives a correction that decays like `1/r` in both components. -/
theorem decaying_inverse {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) : ∃ (C : ℝ) (L : ℕ), ∀ {h : GPFilament.planarSource} {A : ℝ},
    GPFilament.HasOrder w (4 * m + 32) A (-3) (-1) 0 h → GLSolvability.SatisfiesOrthogonality w h → (∀ r > 0, GPFilament.phaseMean w h r = 0) →
      GPFilament.HasOrder w m (C * A) (-1) (-1) L (GPFilament.normalizedLowInverse hw h) :=
  GPFilament.decaying_inverse hw m

/-- P5: The components of a vector in the normal frame. -/
theorem normalComponents (e₁ e₂ : ℝ → ℝ³) (s : ℝ) (x : ℝ³) : GPFilament.normalComponents e₁ e₂ s x = !₂[⟪x, e₁ s⟫_ℝ, ⟪x, e₂ s⟫_ℝ] := rfl

/-- P5: The drift `V_ε = -|log ε| X^⊥ + 2 ∇_z φ*` of the paper (line 1268) at the point `(s, z)` of the tube, for a curve that moves with the velocity `X`. The gradient of the relative
phase is the normal part of the Biot–Savart field without the gradient of the polar angle. -/
theorem firstDrift (L ε : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : GPFilament.firstDrift L ε c e₁ e₂ X s z =
  -|Real.log ε| • GPFilament.normalComponents e₁ e₂ s (X s) + (2 : ℝ) • (GPFilament.normalComponents e₁ e₂ s (GPFilament.loopBiotSavart L c (GPFilament.tubePoint c e₁ e₂ s z)) - GPFilament.polarField z) := rfl

/-- P5: The first inner source `H_ε⁽¹⁾ = i V_ε · ∇W - e^{iθ} w' κ · e_r` of the paper. -/
theorem firstSource (w : ℝ → ℝ) (L lam ε : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (y : ℝ²) : GPFilament.firstSource w L lam ε c e₁ e₂ X s y =
  Complex.I * fderiv ℝ (GLSolvability.vortex w) y (GPFilament.firstDrift L ε c e₁ e₂ X s (ε • y)) -
    (deriv w ‖y‖ * ⟪GPFilament.normalCurvature lam c e₁ e₂ s, y⟫_ℝ / ‖y‖ ^ 2 : ℝ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) := rfl

/-- P5: The two real translation moments of a source on the disc of radius `R`. -/
theorem translationMoment (w : ℝ → ℝ) (R : ℝ) (H : ℝ² → ℂ) : GPFilament.translationMoment w R H =
  !₂[∫ y in Metric.ball 0 R, ⟪H y, fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 0 1)⟫_ℝ,
    ∫ y in Metric.ball 0 R, ⟪H y, fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ] := rfl

/-- P5: The left side of the curve equation (3.39), in the normal frame. -/
theorem curveDefect (w : ℝ → ℝ) (L lam ε R : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) : GPFilament.curveDefect w L lam ε R c e₁ e₂ X s =
  -|Real.log ε| • GPFilament.normalComponents e₁ e₂ s (X s) + (Real.log (L * lam / ε) + GPFilament.coreConstant w R) • GPFilament.rotPlane (GPFilament.normalCurvature lam c e₁ e₂ s)
    + GPFilament.normalComponents e₁ e₂ s (GPFilament.loopField L c s) := rfl

/-- P5: the moments of the first inner source are `π w(R)² J` times the left side of the curve equation, up to `O(ε |log ε|)` with all derivatives, uniformly for bounded
families of curves. The remainder does not depend on `X`, so no bound of `X` is needed. -/
theorem moment_velocity {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ₀ > 0, ∀ N, ∃ C, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ X : ℝ → P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsTubeFamily L (N + 5) M m K lam γ e₁ e₂ →
      ∀ {δ ε : ℝ}, 0 < δ → δ < ρ₀ → 0 < ε → ε ≤ Real.exp (-1) → 2 * ε ≤ δ →
        let E := fun p : ℝ × P ↦ GPFilament.translationMoment w (δ / ε) (GPFilament.firstSource w L (lam p.2) ε (γ · p.2) (e₁ · p.2) (e₂ · p.2) (X · p.2) p.1) -
          (Real.pi * w (δ / ε) ^ 2) • GPFilament.rotPlane (GPFilament.curveDefect w L (lam p.2) ε (δ / ε) (γ · p.2) (e₁ · p.2) (e₂ · p.2) (X · p.2) p.1)
        ContDiffOn ℝ N E (univ ×ˢ K) ∧ ∀ n ≤ N, ∀ p ∈ univ ×ˢ K, ‖iteratedFDerivWithin ℝ n E (univ ×ˢ K) p‖ ≤ C * ε * |Real.log ε| :=
  GPFilament.moment_velocity hw hL hm M

/-- P4: The residual in the tube, for a function `g` of the parameter `s`, the inner variable `y = z / ε` and the time. -/
theorem tubeResidual (ε T : ℝ) (γ E₁ E₂ : ℝ → ℝ → ℝ³) (g : ℝ → ℝ² → ℝ → ℂ) (s : ℝ) (y : ℝ²) (t : ℝ) : GPFilament.tubeResidual ε T γ E₁ E₂ g s y t =
  let lam := GPFilament.speed γ t
  let h := fun σ y ↦ lam * GPFilament.tubeFactor lam (γ · t) (E₁ · t) (E₂ · t) σ (ε • y)
  let D := fun f : ℝ → ℝ² → ℂ ↦ GPFilament.horizontalDeriv (E₁ · t) (E₂ · t) f
  let X := derivWithin (γ s) (Icc 0 T) t
  let b := (h s y)⁻¹ * ⟪X + (ε * y 0) • derivWithin (E₁ s) (Icc 0 T) t + (ε * y 1) • derivWithin (E₂ s) (Icc 0 T) t, lam⁻¹ • deriv (γ · t) s⟫_ℝ
  (ε ^ 2 * |Real.log ε|) • (Complex.I * (derivWithin (g s y) (Icc 0 T) t - ⟪derivWithin (E₁ s) (Icc 0 T) t, E₂ s t⟫_ℝ • GPFilament.angularDeriv (g s · t) y
      - ε⁻¹ • fderiv ℝ (g s · t) y (GPFilament.normalComponents (E₁ · t) (E₂ · t) s X) - b • D (fun σ y ↦ g σ y t) s y))
    + (Δ (g s · t)) y - (ε * lam * (h s y)⁻¹) • fderiv ℝ (g s · t) y (GPFilament.normalCurvature lam (γ · t) (E₁ · t) (E₂ · t) s)
    + (ε ^ 2 * (h s y)⁻¹) • D (fun σ y ↦ (h σ y)⁻¹ • D (fun σ y ↦ g σ y t) σ y) s y + (1 - ‖g s y t‖ ^ 2) • g s y t := rfl

/-- P4: The residual of a function on space, computed in the tube at the scale `ε`. The point may lie on the axis. -/
theorem gpResidual_tube {L T ε : ℝ} (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) {γ E₁ E₂ : ℝ → ℝ → ℝ³} (h : GPFilament.IsConstantSpeedFamily L T γ)
    (he : IsOrientedNormalFrame L T γ E₁ E₂) {t : ℝ} (ht : t ∈ Icc 0 T) {s : ℝ} {y : ℝ²}
    (hh : 0 < GPFilament.tubeFactor (GPFilament.speed γ t) (γ · t) (E₁ · t) (E₂ · t) s (ε • y)) {u : ℝ³ → ℝ → ℂ} {g : ℝ → ℝ² → ℝ → ℂ}
    (hux : ContDiffAt ℝ 2 (u · t) (GPFilament.tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y)))
    (hut : DifferentiableWithinAt ℝ (Function.uncurry u) (univ ×ˢ Icc 0 T) (GPFilament.tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y), t))
    (hu : ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 T] ((s, y), t), u (GPFilament.tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 (ε • p.1.2)) p.2 = g p.1.1 p.1.2 p.2) :
    GPFilament.gpResidual ε T u (GPFilament.tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y)) t = GPFilament.tubeResidual ε T γ E₁ E₂ g s y t :=
  GPFilament.gpResidual_tube hL hT hε h he ht hh hux hut hu

/-- P4: The time derivative of the phase without the moving pole (`p_t` in the proof of Lemma 3.4). -/
theorem relativeRate (L : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : GPFilament.relativeRate L c e₁ e₂ X s z =
  GPFilament.loopPhaseRate L c X (GPFilament.tubePoint c e₁ e₂ s z) + ⟪GPFilament.polarField z, GPFilament.normalComponents e₁ e₂ s (X s)⟫_ℝ := rfl

/-- P4, the exact part (`exact-first-error-remainder-identity`): the residual of the first approximation `w(|y|) e^{iφ}` in the tube. -/
theorem first_residual {L T ε : ℝ} (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) {w : ℝ → ℝ} (hw : IsVortexProfile w) {γ E₁ E₂ : ℝ → ℝ → ℝ³}
    (h : GPFilament.IsConstantSpeedFamily L T γ) (he : IsOrientedNormalFrame L T γ E₁ E₂) {t : ℝ} (ht : t ∈ Icc 0 T) {s : ℝ} {y : ℝ²} (hy : y ≠ 0)
    (hh : 0 < GPFilament.tubeFactor (GPFilament.speed γ t) (γ · t) (E₁ · t) (E₂ · t) s (ε • y))
    (hx : ∀ σ, GPFilament.tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y) ≠ γ σ t) :
    let c := (γ · t)
    let e₁ := (E₁ · t)
    let e₂ := (E₂ · t)
    let X := fun σ ↦ derivWithin (γ σ) (Icc 0 T) t
    let Λ := |Real.log ε|
    let x := GPFilament.tubePoint c e₁ e₂ s (ε • y)
    let k := GPFilament.normalCurvature (GPFilament.speed γ t) c e₁ e₂ s
    let g := GPFilament.normalComponents e₁ e₂ s (GPFilament.loopBiotSavart L c x) - GPFilament.polarField (ε • y)
    let q := ⟪GPFilament.loopBiotSavart L c x, (GPFilament.speed γ t)⁻¹ • deriv c s⟫_ℝ
    let e := ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) / (‖y‖ : ℂ)
    GPFilament.tubeResidual ε T γ E₁ E₂ (fun s y t ↦ (w ‖y‖ : ℂ) * GPFilament.loopPhase L (γ · t) (GPFilament.tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y))) s y t =
      GPFilament.loopPhase L c x / e *
        ((ε : ℂ) * GPFilament.firstSource w L (GPFilament.speed γ t) ε c e₁ e₂ X s y
          - ((ε ^ 2 * (Λ * GPFilament.relativeRate L c e₁ e₂ X s (ε • y) + ‖g‖ ^ 2 + q ^ 2) : ℝ) : ℂ) * GLSolvability.vortex w y
          - ((ε * deriv w ‖y‖ * ((GPFilament.tubeFactor (GPFilament.speed γ t) c e₁ e₂ s (ε • y))⁻¹ - 1) * ⟪k, y⟫_ℝ / ‖y‖ : ℝ) : ℂ) * e) :=
  GPFilament.first_residual hL hT hε hw h he ht hy hh hx

/-- L2: The square of the gradient of a planar field. -/
theorem planarGradSq (z : ℝ² → ℂ) (y : ℝ²) : GPFilament.planarGradSq z y =
    ∑ i : Fin 2, ‖fderiv ℝ z y (EuclideanSpace.single i 1)‖ ^ 2 := rfl

/-- L2: The density of the form `B_W` (paper, `linear-eq-planarform`). -/
theorem planarFormDensity (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : GPFilament.planarFormDensity w z y =
    GPFilament.planarGradSq z y - (1 - w ‖y‖ ^ 2) * ‖z y‖ ^ 2 + 2 * ⟪GLSolvability.vortex w y, z y⟫_ℝ ^ 2 := rfl

/-- L2: The density of the squared norm of `𝓗_W`. -/
theorem planarEnergyDensity (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : GPFilament.planarEnergyDensity w z y =
    GPFilament.planarGradSq z y + ‖z y‖ ^ 2 / (1 + ‖y‖ ^ 2) + ⟪GLSolvability.vortex w y, z y⟫_ℝ ^ 2 := rfl

/-- L2: The form `p_R` on the disc of radius `R`, with the boundary term of the modulus removed (paper, `linear-eq-diskform`). -/
theorem discForm (w : ℝ → ℝ) (R : ℝ) (z : ℝ² → ℂ) : GPFilament.discForm w R z =
    (∫ y in Metric.ball (0 : ℝ²) R, GPFilament.planarFormDensity w z y) - logDeriv w R * (R * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖z (EuclideanSpace.polar R θ)‖ ^ 2) := rfl

/-- L2: The measurement of `z` against the translation field `∂_j W`, with the radial weight `χ`. -/
theorem cutoffMoment (w χ : ℝ → ℝ) (R : ℝ) (z : ℝ² → ℂ) (j : Fin 2) : GPFilament.cutoffMoment w χ R z j =
    ∫ y in Metric.ball (0 : ℝ²) R, χ ‖y‖ * ⟪fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1), z y⟫_ℝ := rfl

/-- L2: The angular mean of the phase of `z`: the function `f` in `z = i W (f + i g) + z¹ + z^{≥2}`. -/
theorem zeroPhase (w : ℝ → ℝ) (z : ℝ² → ℂ) (r : ℝ) : GPFilament.zeroPhase w z r =
    (2 * Real.pi * w r ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪GPFilament.phaseField w (EuclideanSpace.polar r θ), z (EuclideanSpace.polar r θ)⟫_ℝ := rfl

/-- L2: The field without its zero phase. -/
theorem withoutZeroPhase (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : GPFilament.withoutZeroPhase w z y =
    z y - GPFilament.zeroPhase w z ‖y‖ • GPFilament.phaseField w y := rfl

/-- L2 (Lemmas 8.1 and 8.2): on large discs the form controls the zero phase by its own energy and the rest of the field in the norm of `𝓗_W`, up to
the measurements of the two translations. The constants do not depend on the radius. -/
theorem disc_coercivity {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) :
    ∃ κ > 0, ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → Metric.closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
      2 * Real.pi * (∫ r in (0 : ℝ)..R, (w r * deriv (GPFilament.zeroPhase w z) r) ^ 2 * r) +
          κ * ∫ y in Metric.ball (0 : ℝ²) R, GPFilament.planarEnergyDensity w (GPFilament.withoutZeroPhase w z) y ≤
        GPFilament.discForm w R z + C * ∑ j, GPFilament.cutoffMoment w χ R z j ^ 2 :=
  GPFilament.disc_coercivity hw hχ hχ₀ hχ₁ hχ₂

/-- I6: The real phase at a point outside a ball that contains the curve: the ray goes from `x` to infinity in the direction of `x`. -/
theorem farPhase (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : GPFilament.farPhase L c x = GPFilament.rayPhase L c (‖x‖⁻¹ • x) x := rfl

/-- I6: The dipole `-½ A · x / |x|³` of the vector area `A` of the curve. -/
theorem phaseDipole (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : GPFilament.phaseDipole L c x = -(1 / 2 : ℝ) * ⟪GPFilament.vectorArea L c, x⟫_ℝ / ‖x‖ ^ 3 := rfl

/-- I6: outside a ball that contains the curves the phase is real and smooth, and its derivatives are the two integrals over the curve. -/
theorem farPhase_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L ϱ : ℝ} (hL : 0 < L) {K : Set P} {γ : ℝ → P → ℝ³}
    (hconv : Convex ℝ K) (hK : UniqueDiffOn ℝ K) (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (univ ×ˢ K)) (hp : ∀ v ∈ K, Function.Periodic (γ · v) L)
    (hb : ∀ v ∈ K, ∀ s, ‖γ s v‖ ≤ ϱ) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × P ↦ GPFilament.farPhase L (γ · p.2) p.1) ({x | ϱ < ‖x‖} ×ˢ K) ∧ ∀ v ∈ K, ∀ x, ϱ < ‖x‖ →
      GPFilament.loopPhase L (γ · v) x = Complex.exp (Complex.I * (GPFilament.farPhase L (γ · v) x : ℂ)) ∧
      (∀ h, fderiv ℝ (GPFilament.farPhase L (γ · v)) x h = ⟪GPFilament.loopBiotSavart L (γ · v) x, h⟫_ℝ) ∧
      ∀ w, fderivWithin ℝ (fun v ↦ GPFilament.farPhase L (γ · v) x) K v w = GPFilament.loopPhaseRate L (γ · v) (fun s ↦ fderivWithin ℝ (γ s) K v w) x :=
  GPFilament.farPhase_eq hL hconv hK hγ hp hb

/-- I6 (Lemma 5.4): far from the curves the phase is the dipole of the vector area up to `O(|x|⁻³)`, with all derivatives, uniformly for bounded
families. -/
theorem far_field {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L ϱ : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) (M : ℕ → ℝ) (N : ℕ) :
    ∃ C, ∀ {K : Set P} {γ : ℝ → P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsBoundedFamily (N + 2) M K γ → (∀ v ∈ K, Function.Periodic (γ · v) L) →
      (∀ v ∈ K, ∀ s, ‖γ s v‖ ≤ ϱ) → ∀ n k, n + k ≤ N → ∀ v ∈ K, ∀ x : ℝ³, 2 * ϱ ≤ ‖x‖ →
        ‖iteratedFDerivWithin ℝ n (fun v ↦ iteratedFDeriv ℝ k (GPFilament.farPhase L (γ · v) - GPFilament.phaseDipole L (γ · v)) x) K v‖ ≤ C * ‖x‖ ^ (-3 - k : ℤ) ∧
        ‖iteratedFDerivWithin ℝ n (fun v ↦ iteratedFDeriv ℝ k (GPFilament.phaseDipole L (γ · v)) x) K v‖ ≤ C * ‖x‖ ^ (-2 - k : ℤ) :=
  GPFilament.far_field hL hϱ M N

/-- I6: if the vector area is constant along the family, for example along a corrected curve (`vector_area_constant`), every derivative in the
parameters decays like `|x|⁻³`. -/
theorem far_field_constant_area {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L ϱ : ℝ} (hL : 0 < L) (hϱ : 0 < ϱ) (M : ℕ → ℝ) (N : ℕ) :
    ∃ C, ∀ {K : Set P} {γ : ℝ → P → ℝ³} {A : ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsBoundedFamily (N + 2) M K γ → (∀ v ∈ K, Function.Periodic (γ · v) L) →
      (∀ v ∈ K, ∀ s, ‖γ s v‖ ≤ ϱ) → (∀ v ∈ K, GPFilament.vectorArea L (γ · v) = A) → ∀ n k, 1 ≤ n → n + k ≤ N → ∀ v ∈ K, ∀ x : ℝ³, 2 * ϱ ≤ ‖x‖ →
        ‖iteratedFDerivWithin ℝ n (fun v ↦ iteratedFDeriv ℝ k (GPFilament.farPhase L (γ · v)) x) K v‖ ≤ C * ‖x‖ ^ (-3 - k : ℤ) :=
  GPFilament.far_field_constant_area hL hϱ M N

/-- F11: The integrand of the finite-part field (`nonlocalfieldintro`) of a closed curve `c` of length `ℓ`, parametrised by arclength. -/
theorem arclengthIntegrand (ℓ : ℝ) (c : ℝ → ℝ³) (σ σ' : ℝ) : GPFilament.arclengthIntegrand ℓ c σ σ' =
    (‖c σ - c σ'‖ ^ 3)⁻¹ • (deriv c σ' ×ₑ (c σ - c σ')) - (2 * ⨅ q : ℤ, |σ - σ' + q * ℓ|)⁻¹ • (deriv c σ ×ₑ deriv (deriv c) σ) := rfl

/-- F11: the finite part in the fixed parameter is the finite-part field of the paper after the change to arclength `σ = λ s`. -/
theorem finitePart_arclength {L T : ℝ} (hL : 0 < L) {γ : ℝ → ℝ → ℝ³} (h : GPFilament.IsConstantSpeedFamily L T γ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    let lam := GPFilament.speed γ t
    let c := fun σ ↦ γ (σ / lam) t
    (∀ σ, ‖deriv c σ‖ = 1) ∧ Function.Periodic c (L * lam) ∧ IntervalIntegrable (GPFilament.arclengthIntegrand (L * lam) c (lam * s)) volume 0 (L * lam) ∧
      ∫ σ' in (0 : ℝ)..(L * lam), GPFilament.arclengthIntegrand (L * lam) c (lam * s) σ' = GPFilament.finitePart L γ s t :=
  GPFilament.finitePart_arclength hL h ht s

/-- F11: a solution of the refined law solves the curve equation (3.39) in every oriented normal frame, with the same profile and the same matching radius. -/
theorem corrected_in_parameter {L T δ ε : ℝ} (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hε₁ : ε < 1) {w : ℝ → ℝ} {γ₀ γ : ℝ → ℝ → ℝ³} {a : ℝ → ℝ → ℝ}
    (h : GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ a) {e₁ e₂ : ℝ → ℝ → ℝ³} (he : IsOrientedNormalFrame L T γ e₁ e₂) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    GPFilament.curveDefect w L (GPFilament.speed γ t) ε (δ / ε) (γ · t) (e₁ · t) (e₂ · t) (fun s ↦ derivWithin (γ s) (Icc 0 T) t) s = 0 :=
  GPFilament.corrected_in_parameter hL hT hε hε₁ h he ht s

/-- I1: the explicit terms of the relative phase near the axis (paper, `phasejetfirstimprovement`), for a curve of constant speed `lam`. -/
theorem phaseJet (L lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : GPFilament.phaseJet L lam c e₁ e₂ s z =
    (1 / 2 : ℝ) * (⟪GPFilament.rotPlane (GPFilament.normalCurvature lam c e₁ e₂ s), z⟫_ℝ * Real.log (L * lam / ‖z‖)
      + ⟪GPFilament.loopField L c s, z 0 • e₁ s + z 1 • e₂ s⟫_ℝ) := rfl

/-- I1: the normal frame turned by the angle `-2π n s / L`. -/
theorem turnFrame (L : ℝ) (n : ℤ) (e₁ e₂ : ℝ → ℝ³) : GPFilament.turnFrame L n e₁ e₂ =
    let α := fun s : ℝ ↦ -(2 * Real.pi * n / L) * s
    (fun s ↦ Real.cos (α s) • e₁ s + Real.sin (α s) • e₂ s, fun s ↦ -Real.sin (α s) • e₁ s + Real.cos (α s) • e₂ s) := rfl

/-- I1: the turn changes the connection of the frame by a constant. -/
theorem turnFrame_connection {L lam : ℝ} (n : ℤ) {c e₁ e₂ : ℝ → ℝ³} (h : GPFilament.IsFramedCurve lam c e₁ e₂) (s : ℝ) :
    GPFilament.frameConnection (GPFilament.turnFrame L n e₁ e₂).1 (GPFilament.turnFrame L n e₁ e₂).2 s =
      GPFilament.frameConnection e₁ e₂ s - 2 * Real.pi * n / L :=
  GPFilament.turnFrame_connection n h s

/-- I1: `Φ` is a real relative phase of the curves in the tube of radius `ρ₀`, with the limit `β` at the axis: the phase of the curve is `θ + Φ`. -/
theorem isRelativePhase_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L ρ₀ : ℝ} {K : Set P} {γ e₁ e₂ : ℝ → P → ℝ³}
    {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ} : GPFilament.IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β ↔
      (∀ v ∈ K, ∀ s, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ →
        GPFilament.loopPhase L (γ · v) (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) =
          ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) / (‖z‖ : ℂ) * Complex.exp (Complex.I * (Φ s v z : ℂ))) ∧
      (∀ v ∈ K, ∀ s, β (s + L) v = β s v ∧ ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ → Φ (s + L) v z = Φ s v z) ∧
      ContDiffOn ℝ ∞ (Function.uncurry β) (univ ×ˢ K) :=
  ⟨fun h ↦ ⟨h.phase, h.periodic, h.smooth_axis⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- I1: the bounds of a relative phase up to the order `N`: the derivatives of `β`, and `Φ - β` without its explicit first terms. -/
theorem isPhaseBounded_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L ρ₀ : ℝ} {N : ℕ} {C : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ} : GPFilament.IsPhaseBounded L ρ₀ N C K lam γ e₁ e₂ Φ β ↔
      (∀ j, 1 ≤ j → j ≤ N → ∀ p ∈ univ ×ˢ K, ‖iteratedFDerivWithin ℝ j (Function.uncurry β) (univ ×ˢ K) p‖ ≤ C) ∧
      GPFilament.IsTubeSymbol N C ρ₀ 2 1 K fun s v z ↦ Φ s v z - β s v - GPFilament.phaseJet L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z :=
  ⟨fun h ↦ ⟨h.axis, h.rest⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- I1 (Lemma 5.1 and `phasejetfirstimprovement`): after a turn of the periodic frame the phase of the curve is `θ + Φ` in the tube, with a real function `Φ`
that is periodic in `s`. It has a limit `β` at the axis, and `Φ - β` has the explicit first terms. The frame and `Φ` do not depend on the order `N`, and all
bounds are uniform for bounded families. -/
theorem relative_phase {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ₀ > 0, ∃ M' C : ℕ → ℝ, ∀ {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³},
      K.Nonempty → Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsTubeFamily L 7 M m K lam γ e₁ e₂ →
      ∃ (n : ℤ) (Φ : ℝ → P → ℝ² → ℝ) (β : ℝ → P → ℝ),
        let f₁ := fun s v ↦ (GPFilament.turnFrame L n (e₁ · v) (e₂ · v)).1 s
        let f₂ := fun s v ↦ (GPFilament.turnFrame L n (e₁ · v) (e₂ · v)).2 s
        GPFilament.IsRelativePhase L ρ₀ K γ f₁ f₂ Φ β ∧
          ∀ N, GPFilament.IsTubeFamily L (N + 7) M m K lam γ e₁ e₂ → GPFilament.IsTubeFamily L (N + 7) M' m K lam γ f₁ f₂ ∧
            GPFilament.IsPhaseBounded L ρ₀ N (C N) K lam γ f₁ f₂ Φ β :=
  GPFilament.relative_phase hL hm M

/-- L4: the divergence of a vector field. -/
theorem fieldDivergence (Y : ℝ³ → ℝ³) (x : ℝ³) : GPFilament.fieldDivergence Y x =
    ∑ i, fderiv ℝ Y x (EuclideanSpace.single i 1) i := rfl

/-- L4: the density of the moving form (`linear-eq-eulerianform`), polarised. The current `Im (h̄ ∂h)` is written as `⟪i h, ∂h⟫`. -/
theorem movingDensity (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h k : ℝ³ → ℂ) (x : ℝ³) : GPFilament.movingDensity c V Y θ h k x =
    ∑ i, ⟪fderiv ℝ h x (EuclideanSpace.single i 1), fderiv ℝ k x (EuclideanSpace.single i 1)⟫_ℝ + (‖V x‖ ^ 2 - 1) * ⟪h x, k x⟫_ℝ + 2 * (⟪V x, h x⟫_ℝ * ⟪V x, k x⟫_ℝ)
    - c / 2 * (⟪Complex.I * h x, fderiv ℝ k x (Y x)⟫_ℝ + ⟪Complex.I * k x, fderiv ℝ h x (Y x)⟫_ℝ) + c * θ x * ⟪h x, k x⟫_ℝ := rfl

/-- L4: the moving form `𝔟[h, k]`. -/
theorem movingForm (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h k : ℝ³ → ℂ) : GPFilament.movingForm c V Y θ h k =
    ∫ x, GPFilament.movingDensity c V Y θ h k x := rfl

/-- L4: the skew-adjoint transport `Y · ∇h + ½ (div Y) h - i θ h`. -/
theorem transport (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : GPFilament.transport Y θ h x =
    fderiv ℝ h x (Y x) + ((GPFilament.fieldDivergence Y x / 2 : ℝ) : ℂ) * h x - Complex.I * θ x * h x := rfl

/-- L4: the operator of the moving form: the linearised operator and `i c` times the transport. -/
theorem movingOperator (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : GPFilament.movingOperator c V Y θ h x =
    -(Δ h) x + ((‖V x‖ ^ 2 - 1 : ℝ) : ℂ) * h x + ((2 * ⟪V x, h x⟫_ℝ : ℝ) : ℂ) * V x + Complex.I * c * GPFilament.transport Y θ h x := rfl

/-- L4: the derivative in time along the motion: `h_t` plus the transport. -/
theorem movingDeriv (T : ℝ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (h : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : GPFilament.movingDeriv T Y θ h x t =
    derivWithin (h x) (Icc 0 T) t + GPFilament.transport (Y · t) (θ · t) (h · t) x := rfl

/-- L4: the background defect `𝒱 = V_t + Y · ∇V - i θ V` of (`linear-eq-defects`). -/
theorem backgroundDefect (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.backgroundDefect T V Y θ x t =
    derivWithin (V x) (Icc 0 T) t + fderiv ℝ (V · t) x (Y x t) - Complex.I * θ x t * V x t := rfl

/-- L4: the density of the coefficient derivative (`linear-eq-exactderivative`), before the last integration by parts. -/
theorem rateDensity (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : GPFilament.rateDensity c T V Y θ t h x =
    -2 * ∑ i, ∑ j, fderiv ℝ (Y · t) x (EuclideanSpace.single i 1) j * ⟪fderiv ℝ h x (EuclideanSpace.single i 1), fderiv ℝ h x (EuclideanSpace.single j 1)⟫_ℝ
    - ∑ i, fderiv ℝ (GPFilament.fieldDivergence (Y · t)) x (EuclideanSpace.single i 1) * ⟪h x, fderiv ℝ h x (EuclideanSpace.single i 1)⟫_ℝ
    + (c * derivWithin (θ x) (Icc 0 T) t + 2 * ⟪V x t, GPFilament.backgroundDefect T V Y θ x t⟫_ℝ) * ‖h x‖ ^ 2
    + (2 * ∑ i, fderiv ℝ (θ · t) x (EuclideanSpace.single i 1) * ⟪Complex.I * h x, fderiv ℝ h x (EuclideanSpace.single i 1)⟫_ℝ
      - c * ⟪Complex.I * h x, fderiv ℝ h x (derivWithin (Y x) (Icc 0 T) t)⟫_ℝ)
    + 4 * (⟪V x t, h x⟫_ℝ * ⟪GPFilament.backgroundDefect T V Y θ x t, h x⟫_ℝ) := rfl

/-- L4: the coefficient derivative of the moving form at a fixed field. -/
theorem formRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ) (h : ℝ³ → ℂ) : GPFilament.formRate c T V Y θ t h =
    ∫ x, GPFilament.rateDensity c T V Y θ t h x := rfl

/-- L4: smooth and bounded coefficients of a moving form on `[0, T]`. -/
theorem isMovingData_iff {T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} : GPFilament.IsMovingData T V Y θ ↔
    GPFilament.IsSlabBounded T V ∧ (∀ i : Fin 3, GPFilament.IsSlabBounded T fun x t ↦ ((Y x t i : ℝ) : ℂ)) ∧
      GPFilament.IsSlabBounded T fun x t ↦ ((θ x t : ℝ) : ℂ) :=
  ⟨fun h ↦ ⟨h.field, h.velocity, h.phase⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- L4: the operator represents the form. -/
theorem movingForm_eq_operator {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : GPFilament.IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {h k : ℝ³ → ℂ} (hh : GPFilament.IsSobolevSmooth h) (hk : GPFilament.IsSobolevSmooth k) :
    Integrable (GPFilament.movingDensity c (V · t) (Y · t) (θ · t) h k) ∧ Integrable (fun x ↦ ⟪GPFilament.movingOperator c (V · t) (Y · t) (θ · t) h x, k x⟫_ℝ) ∧
      GPFilament.movingForm c (V · t) (Y · t) (θ · t) h k = ∫ x, ⟪GPFilament.movingOperator c (V · t) (Y · t) (θ · t) h x, k x⟫_ℝ :=
  GPFilament.movingForm_eq_operator hT H ht hh hk

/-- L4: the derivative of the form along a smooth path (`linear-eq-exactderivative`). -/
theorem movingForm_deriv {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : GPFilament.IsMovingData T V Y θ)
    {h : ℝ³ → ℝ → ℂ} (hh : GPFilament.IsSlabSobolev T h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (GPFilament.rateDensity c T V Y θ t (h · t)) ∧
      HasDerivWithinAt (fun t ↦ GPFilament.movingForm c (V · t) (Y · t) (θ · t) (h · t) (h · t))
        (GPFilament.formRate c T V Y θ t (h · t) + 2 * GPFilament.movingForm c (V · t) (Y · t) (θ · t) (h · t) (GPFilament.movingDeriv T Y θ h · t)) (Icc 0 T) t :=
  GPFilament.movingForm_deriv hT H hh ht

/-- L4: the form along the linearised equation, with its forcing. -/
theorem moving_energy {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : GPFilament.IsMovingData T V Y θ)
    {F Φ : ℝ³ → ℝ → ℂ} (hF : GPFilament.IsSlabSobolev T F) (hΦ : GPFilament.IsSlabSobolev T Φ)
    (hs : GPFilament.IsSchrodingerSolution c T (fun x t ↦ 1 - 2 * ‖V x t‖ ^ 2) (fun x t ↦ -V x t ^ 2) F Φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ GPFilament.movingForm c (V · t) (Y · t) (θ · t) (Φ · t) (Φ · t))
        (GPFilament.formRate c T V Y θ t (Φ · t) - 2 / c * GPFilament.movingForm c (V · t) (Y · t) (θ · t) (Φ · t) (fun x ↦ Complex.I * F x t)) (Icc 0 T) t ∧
      HasDerivWithinAt (fun t ↦ ∫ x, ‖Φ x t‖ ^ 2)
        (2 / c * (GPFilament.movingForm c (V · t) (Y · t) (θ · t) (Φ · t) (fun x ↦ Complex.I * Φ x t) + ∫ x, ⟪F x t, Complex.I * Φ x t⟫_ℝ)) (Icc 0 T) t :=
  GPFilament.moving_energy hc hT H hF hΦ hs ht

/-- I2: a radial cutoff: `0` for `‖y‖ ≤ 1` and `1` for `‖y‖ ≥ 2`. -/
theorem phaseCutoff (y : ℝ²) : GPFilament.phaseCutoff y =
    (Real.smoothTransition ((‖y‖ ^ 2 - 1) / 3)) := rfl

/-- I2: the first terms of the regularised relative phase, divided by `ε` (`phasejetfirstimprovement`, `core-phase-scaled-variables`). Here `k` is the normal
curvature and `b` is `log (ℓ/ε) J k` plus the normal part of the finite-part field. -/
theorem leadingPhase (k b y : ℝ²) : GPFilament.leadingPhase k b y =
    (GPFilament.phaseCutoff y * ((1 / 2 : ℝ) * (⟪b, y⟫_ℝ - ⟪GPFilament.rotPlane k, y⟫_ℝ * Real.log ‖y‖))) := rfl

/-- I2: the leading part of the source after core regularisation (`exact-core-source-expansion`), for a curve that satisfies the curve equation with the matching
radius `R`: then `|log ε|` times the normal velocity is `b + c_R J k`. -/
theorem leadingSource (w : ℝ → ℝ) (R : ℝ) (k b y : ℝ²) : GPFilament.leadingSource w R k b y =
    (GLSolvability.linearizedOp w (fun y ↦ Complex.I * (GPFilament.leadingPhase k b y : ℂ) * GLSolvability.vortex w y) y
    - Complex.I * fderiv ℝ (GLSolvability.vortex w) y (b + GPFilament.coreConstant w R • GPFilament.rotPlane k) - fderiv ℝ (GLSolvability.vortex w) y k) := rfl

/-- I2: the pure phase that contains the large logarithm of the core (`core-logarithm-splitting`). -/
theorem corePhase (w : ℝ → ℝ) (b y : ℝ²) : GPFilament.corePhase w b y =
    (Complex.I * (((GPFilament.phaseCutoff y - 1) * ((1 / 2 : ℝ) * ⟪b, y⟫_ℝ) : ℝ) : ℂ) * GLSolvability.vortex w y) := rfl

/-- I2: the compact weight of the dual sources: `1` for `‖y‖ ≤ 1` and `0` for `‖y‖ ≥ 2`. -/
theorem dualCutoff (y : ℝ²) : GPFilament.dualCutoff y =
    (1 - GPFilament.phaseCutoff y) := rfl

/-- I2: the diagonal entry of the Gram matrix `M_tr` of the two translation fields. -/
theorem dualMass (w : ℝ → ℝ) : GPFilament.dualMass w =
    (∫ y : ℝ², GPFilament.dualCutoff y * ‖fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 0 1)‖ ^ 2) := rfl

/-- I2: the coefficients `b_j` of a source on the disc of radius `R` (`translationdefectfirstimprovement`), with the smooth cutoff. -/
theorem dualCoefficients (w : ℝ → ℝ) (R : ℝ) (H : ℝ² → ℂ) : GPFilament.dualCoefficients w R H =
    ((GPFilament.dualMass w)⁻¹ • !₂[∫ y : ℝ², GPFilament.matchingCutoff R y * ⟪H y, fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 0 1)⟫_ℝ,
    ∫ y : ℝ², GPFilament.matchingCutoff R y * ⟪H y, fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ]) := rfl

/-- I2: the source without its translation moments. The sum of the paper is the derivative of `W` in the direction of the coefficients. -/
theorem solvableSource (w : ℝ → ℝ) (R : ℝ) (H : ℝ² → ℂ) (y : ℝ²) : GPFilament.solvableSource w R H y =
    (H y - (GPFilament.dualCutoff y : ℂ) * fderiv ℝ (GLSolvability.vortex w) y (GPFilament.dualCoefficients w R H)) := rfl

open Classical in
/-- I2: the normalised planar inverse as a map on all functions; it is `0` on functions that are not smooth with compact support. -/
theorem innerInverse {w : ℝ → ℝ} (hw : IsVortexProfile w) (f : ℝ² → ℂ) : GPFilament.innerInverse hw f =
    (if h : f ∈ GPFilament.planarSource then GPFilament.normalizedLowInverse hw ⟨f, h⟩ else 0) := rfl

/-- I2: the planar profile of the first correction for the curvature `k = e_i`. It depends on the matching radius only. -/
theorem firstProfile {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (i : Fin 2) : GPFilament.firstProfile hw R i =
    (GPFilament.innerInverse hw fun y ↦ -(GPFilament.matchingCutoff R y : ℂ) * GPFilament.solvableSource w R (GPFilament.leadingSource w R (EuclideanSpace.single i 1) 0) y) := rfl

/-- I2: the first inner correction `φ₁` for the leading source: the core phase and the curvature times fixed planar profiles. -/
theorem firstCorrection {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) (k b y : ℝ²) : GPFilament.firstCorrection hw R k b y =
    (-GPFilament.corePhase w b y + ∑ i, (k i : ℂ) * GPFilament.firstProfile hw R i y) := rfl

/-- I2: the leading source is smooth, linear in the curvature and in `b`, and its part with `b` is the image of the core phase. -/
theorem leadingSource_linear {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) :
    ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ GPFilament.leadingSource w R p.1.1 p.1.2 p.2) ∧
      ∀ k b y, GPFilament.leadingSource w R k b y = GLSolvability.linearizedOp w (GPFilament.corePhase w b) y + ∑ i, (k i : ℂ) * GPFilament.leadingSource w R (EuclideanSpace.single i 1) 0 y :=
  GPFilament.leadingSource_linear hw R

/-- I2 (Lemma 5.2, `regularisedsourceorthogonality`): after the subtraction both translation moments of a smooth source vanish. -/
theorem solvableSource_orthogonal {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) {H : ℝ² → ℂ} (hH : ContDiffOn ℝ ∞ H (Metric.ball 0 R)) :
    0 < GPFilament.dualMass w ∧ ∀ g : GPFilament.planarSource, (∀ y, (g : ℝ² → ℂ) y = -(GPFilament.matchingCutoff R y : ℂ) * GPFilament.solvableSource w R H y) → GLSolvability.SatisfiesOrthogonality w g :=
  GPFilament.solvableSource_orthogonal hw hR hH

/-- I2 (Lemma 5.2, `translationdefectboundfirstimprovement`): the curve equation makes the moments of the leading source on the disc of radius `R` vanish. With the
smooth cutoff they are of order `R⁻²` up to logarithms. -/
theorem leading_moments {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    (∀ R ≥ 2, ∀ k b, GPFilament.translationMoment w R (GPFilament.leadingSource w R k b) = 0) ∧
      ∃ (C : ℝ) (p : ℕ), ∀ R ≥ 8, ∀ k b, ‖GPFilament.dualCoefficients w R (GPFilament.leadingSource w R k b)‖ ≤ C * ‖k‖ * (1 + Real.log R) ^ p / R ^ 2 :=
  GPFilament.leading_moments hw

/-- I2: the first correction (`firstinnercorrectionequation`): it is smooth, vanishes on the axis and solves the planar equation on the disc of radius `7R/8`. -/
theorem firstCorrection_equation {w : ℝ → ℝ} (hw : IsVortexProfile w) {R : ℝ} (hR : 8 ≤ R) :
    ContDiff ℝ ∞ (fun p : (ℝ² × ℝ²) × ℝ² ↦ GPFilament.firstCorrection hw R p.1.1 p.1.2 p.2) ∧ (∀ k b, GPFilament.firstCorrection hw R k b 0 = 0) ∧
      (∀ k b, ∫ y in Metric.ball 0 2, ⟪GPFilament.firstCorrection hw R k b y, Complex.I * GLSolvability.vortex w y⟫_ℝ = 0) ∧
      ∀ k b y, ‖y‖ ≤ 7 / 8 * R → GLSolvability.linearizedOp w (GPFilament.firstCorrection hw R k b) y = -GPFilament.solvableSource w R (GPFilament.leadingSource w R k b) y :=
  GPFilament.firstCorrection_equation hw hR

/-- I2 (`first-tail-separated-logarithms`): the bounds of the planar profiles. The decay `1/r` carries only powers of `log r`; powers of `log R` come with the
factor `1/R`. -/
theorem firstProfile_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) : ∃ (C : ℝ) (p : ℕ), ∀ R ≥ 8, ∀ i, ∀ j ≤ m,
    (∀ y, ‖y‖ ≤ 5 → ‖iteratedFDeriv ℝ j (GPFilament.firstProfile hw R i) y‖ ≤ C) ∧ ∀ y, 1 ≤ ‖y‖ → ‖y‖ ≤ R →
      ‖iteratedFDeriv ℝ j (fun y ↦ (GLSolvability.psi w (GPFilament.firstProfile hw R i) y).re) y‖ ≤
        C * (‖y‖ ^ (-1 - j : ℝ) * (1 + Real.log ‖y‖) ^ p + R⁻¹ * (1 + Real.log R) ^ p * ‖y‖ ^ (-j : ℝ)) ∧
      ‖iteratedFDeriv ℝ j (fun y ↦ (GLSolvability.psi w (GPFilament.firstProfile hw R i) y).im) y‖ ≤ C * ‖y‖ ^ (-1 - j : ℝ) * (1 + Real.log ‖y‖) ^ p :=
  GPFilament.firstProfile_bounds hw m

/-- L7: a closed framed curve with a tube of radius `ρ` in which the curvature and the connection are controlled by `K`. All conditions are invariant under dilation. -/
theorem isControlledTube (K L ρ lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) : GPFilament.IsControlledTube K L ρ lam c e₁ e₂ ↔
    0 < L ∧ GPFilament.IsFramedCurve lam c e₁ e₂ ∧ (Function.Periodic c L ∧ Function.Periodic e₁ L ∧ Function.Periodic e₂ L) ∧ GPFilament.IsTubeRadius L c ρ ∧
      (∀ s, ρ * ‖GPFilament.normalCurvature lam c e₁ e₂ s‖ ≤ 1 / 2) ∧ ∀ s, ρ * |GPFilament.frameConnection e₁ e₂ s| ≤ K * lam :=
  ⟨fun h ↦ ⟨h.period, h.framed, h.periodic, h.radius, h.curvature, h.connection⟩, fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

/-- L7: the Sobolev inequality on `ℝ³` for `C¹` functions in `L²` with gradient in `L²`. -/
theorem sobolev_six : ∃ C : ℝ, ∀ {F : ℝ³ → ℝ}, ContDiff ℝ 1 F → Integrable (fun x ↦ F x ^ 2) → Integrable (fun x ↦ ‖fderiv ℝ F x‖ ^ 2) →
    Integrable (fun x ↦ F x ^ 6) ∧ ∫ x, F x ^ 6 ≤ C * (∫ x, ‖fderiv ℝ F x‖ ^ 2) ^ 3 :=
  GPFilament.sobolev_six

/-- L7: the Sobolev inequality outside a tube, with a constant that does not depend on the radius `r`, the length or the scale. -/
theorem sobolev_exterior (K : ℝ) : ∃ C : ℝ, ∀ {L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}, GPFilament.IsControlledTube K L ρ lam c e₁ e₂ → ∀ {r : ℝ}, 0 < r → 2 * r < ρ →
    ∀ {F : ℝ³ → ℝ}, ContDiffOn ℝ 1 F {x | r / 2 < Metric.infDist x (range c)} → IntegrableOn (fun x ↦ F x ^ 2) {x | r < Metric.infDist x (range c)} →
      IntegrableOn (fun x ↦ ‖fderiv ℝ F x‖ ^ 2) {x | r < Metric.infDist x (range c)} →
      IntegrableOn (fun x ↦ F x ^ 6) {x | 2 * r ≤ Metric.infDist x (range c)} ∧
        ∫ x in {x | 2 * r ≤ Metric.infDist x (range c)}, F x ^ 6 ≤ C * (∫ x in {x | r < Metric.infDist x (range c)}, ‖fderiv ℝ F x‖ ^ 2) ^ 3 :=
  GPFilament.sobolev_exterior K

/-- L7: the mean square of a phase on a shell of the tube (`linear-eq-exteriortrace` in the mean over the radius). -/
theorem exterior_shell (K : ℝ) : ∃ C : ℝ, ∀ {L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}, GPFilament.IsControlledTube K L ρ lam c e₁ e₂ → ∀ {r R : ℝ}, 0 < r → 4 * r ≤ R → R < ρ →
    ∀ {F : ℝ³ → ℝ}, ContDiffOn ℝ 1 F {x | r / 2 < Metric.infDist x (range c)} → IntegrableOn (fun x ↦ F x ^ 2) {x | r < Metric.infDist x (range c)} →
      IntegrableOn (fun x ↦ ‖fderiv ℝ F x‖ ^ 2) {x | r < Metric.infDist x (range c)} →
        ∫ x in {x | R / 2 < Metric.infDist x (range c) ∧ Metric.infDist x (range c) < R}, F x ^ 2 ≤
          C * (L * lam * R ^ 2) ^ (2 / 3 : ℝ) * ∫ x in {x | r < Metric.infDist x (range c)}, ‖fderiv ℝ F x‖ ^ 2 :=
  GPFilament.exterior_shell K

/-- L4: smooth real functions with bounded derivatives of all orders. -/
theorem IsBoundedSmooth (a : ℝ³ → ℝ) : GPFilament.IsBoundedSmooth a ↔
    (ContDiff ℝ ∞ a ∧ ∀ k, ∃ A, ∀ x, ‖iteratedFDeriv ℝ k a x‖ ≤ A) := Iff.rfl

/-- L4: the derivative of the phase of `V` in the direction `v`. -/
theorem phaseSlope (V : ℝ³ → ℂ) (x v : ℝ³) : GPFilament.phaseSlope V x v =
    (⟪Complex.I * V x, fderiv ℝ V x v⟫_ℝ / ‖V x‖ ^ 2) := rfl

/-- L4: the derivative of `log |V|` in the direction `v`. -/
theorem modulusSlope (V : ℝ³ → ℂ) (x v : ℝ³) : GPFilament.modulusSlope V x v =
    (⟪V x, fderiv ℝ V x v⟫_ℝ / ‖V x‖ ^ 2) := rfl

/-- L4: the drift `D = 2∇Θ - c Y`, as a function of the direction. -/
theorem phaseDrift (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (x v : ℝ³) : GPFilament.phaseDrift c V Y x v =
    (2 * GPFilament.phaseSlope V x v - c * ⟪Y x, v⟫_ℝ) := rfl

/-- L4: the motion of the phase correction, `D_t Θ - θ` (`D_t^mat α` in the paper). -/
theorem phaseMotion (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.phaseMotion T V Y θ x t =
    (⟪Complex.I * V x t, GPFilament.backgroundDefect T V Y θ x t⟫_ℝ / ‖V x t‖ ^ 2) := rfl

/-- L4: the change of the density, `k = D_t log ρ² + div Y`. -/
theorem densityMotion (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.densityMotion T V Y θ x t =
    (2 * ⟪V x t, GPFilament.backgroundDefect T V Y θ x t⟫_ℝ / ‖V x t‖ ^ 2 + GPFilament.fieldDivergence (Y · t) x) := rfl

/-- L4: the two components `r₁`, `r₂` of `𝓡/V`. -/
theorem residualReal (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : GPFilament.residualReal c T V x t =
    (⟪V x t, GPFilament.rescaledResidual c T V x t⟫_ℝ / ‖V x t‖ ^ 2) := rfl

/-- L4: the two components `r₁`, `r₂` of `𝓡/V`. -/
theorem residualImag (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : GPFilament.residualImag c T V x t =
    (⟪Complex.I * V x t, GPFilament.rescaledResidual c T V x t⟫_ℝ / ‖V x t‖ ^ 2) := rfl

/-- L4: the quotient `ψ = h/(i V)`. -/
theorem quotient (V h : ℝ³ → ℂ) (x : ℝ³) : GPFilament.quotient V h x =
    (h x / (Complex.I * V x)) := rfl

/-- L4: the density of the form in phase and amplitude (`linear-eq-fullphaseform`), with `e = -c D_tα - r₁` and `s = 2 r₂ - c k`. -/
theorem phaseDensity (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ) (ψ : ℝ³ → ℂ) (x : ℝ³) : GPFilament.phaseDensity c T V Y θ t ψ x =
    (‖V x t‖ ^ 2 * (∑ i, ‖fderiv ℝ ψ x (EuclideanSpace.single i 1)‖ ^ 2 - 2 * (∑ i, GPFilament.phaseDrift c (V · t) (Y · t) x (EuclideanSpace.single i 1) * (fderiv ℝ ψ x (EuclideanSpace.single i 1)).re) * (ψ x).im
    + 2 * ‖V x t‖ ^ 2 * (ψ x).im ^ 2 - (2 * GPFilament.residualImag c T V x t - c * GPFilament.densityMotion T V Y θ x t) * ((ψ x).re * (ψ x).im)
    + (-c * GPFilament.phaseMotion T V Y θ x t - GPFilament.residualReal c T V x t) * ‖ψ x‖ ^ 2)) := rfl

/-- L4: the derivative of a scalar along the motion. -/
theorem scalarMotion (T : ℝ) (Y : ℝ³ → ℝ → ℝ³) (g : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.scalarMotion T Y g x t =
    (derivWithin (g x) (Icc 0 T) t + fderiv ℝ (g · t) x (Y x t)) := rfl

/-- L4: the coefficient `F₀ = c Y_t - 2∇θ + 4 S(Y) ∇Θ`, as a function of the direction. -/
theorem driftRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) (v : ℝ³) : GPFilament.driftRate c T V Y θ x t v =
    (c * ⟪derivWithin (Y x) (Icc 0 T) t, v⟫_ℝ - 2 * fderiv ℝ (θ · t) x v
    + 2 * ∑ j, (fderiv ℝ (Y · t) x v j + ⟪fderiv ℝ (Y · t) x (EuclideanSpace.single j 1), v⟫_ℝ) * GPFilament.phaseSlope (V · t) x (EuclideanSpace.single j 1)) := rfl

/-- L4: the coefficients `L₀` and `E₀` in the form (`linear-eq-structuredcoefficients`). -/
theorem mixedRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.mixedRate c T V Y θ x t =
    (c * GPFilament.scalarMotion T Y (GPFilament.densityMotion T V Y θ) x t + ∑ i, GPFilament.phaseDrift c (V · t) (Y · t) x (EuclideanSpace.single i 1) * fderiv ℝ (GPFilament.densityMotion T V Y θ · t) x (EuclideanSpace.single i 1)
    - 2 * GPFilament.scalarMotion T Y (GPFilament.residualImag c T V) x t
    + 2 * ((Δ (GPFilament.phaseMotion T V Y θ · t)) x + 2 * ∑ i, GPFilament.modulusSlope (V · t) x (EuclideanSpace.single i 1) * fderiv ℝ (GPFilament.phaseMotion T V Y θ · t) x (EuclideanSpace.single i 1))
    - 4 * ‖V x t‖ ^ 2 * GPFilament.phaseMotion T V Y θ x t) := rfl

/-- L4: the coefficients `L₀` and `E₀` in the form (`linear-eq-structuredcoefficients`). -/
theorem potentialRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.potentialRate c T V Y θ x t =
    (-GPFilament.scalarMotion T Y (GPFilament.residualReal c T V) x t - c * GPFilament.scalarMotion T Y (GPFilament.phaseMotion T V Y θ) x t
    - ∑ i, GPFilament.phaseDrift c (V · t) (Y · t) x (EuclideanSpace.single i 1) * fderiv ℝ (GPFilament.phaseMotion T V Y θ · t) x (EuclideanSpace.single i 1)) := rfl

/-- L4: the six terms of the coefficient derivative (`linear-eq-sixterms`). -/
theorem phaseRateDensity (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (t : ℝ) (ψ : ℝ³ → ℂ) (x : ℝ³) : GPFilament.phaseRateDensity c T V Y θ t ψ x =
    (‖V x t‖ ^ 2 * (-2 * ∑ i, ∑ j, fderiv ℝ (Y · t) x (EuclideanSpace.single i 1) j * ⟪fderiv ℝ ψ x (EuclideanSpace.single i 1), fderiv ℝ ψ x (EuclideanSpace.single j 1)⟫_ℝ
    + 2 * (∑ i, GPFilament.driftRate c T V Y θ x t (EuclideanSpace.single i 1) * (fderiv ℝ ψ x (EuclideanSpace.single i 1)).re) * (ψ x).im + GPFilament.mixedRate c T V Y θ x t * ((ψ x).re * (ψ x).im)
    + GPFilament.potentialRate c T V Y θ x t * ‖ψ x‖ ^ 2 - ∑ i, fderiv ℝ (GPFilament.densityMotion T V Y θ · t) x (EuclideanSpace.single i 1) * ⟪ψ x, fderiv ℝ ψ x (EuclideanSpace.single i 1)⟫_ℝ
    + 2 * ‖V x t‖ ^ 2 * (GPFilament.densityMotion T V Y θ x t - GPFilament.fieldDivergence (Y · t) x) * (ψ x).im ^ 2)) := rfl

/-- L4: the form in phase and amplitude outside a core. The cutoff `a` is supported where `V` does not vanish. -/
theorem movingForm_phase {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : GPFilament.IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {a : ℝ³ → ℝ} (ha : GPFilament.IsBoundedSmooth a) {m : ℝ} (hm : 0 < m) (hV : ∀ x ∈ tsupport a, m ≤ ‖V x t‖)
    {h : ℝ³ → ℂ} (hh : GPFilament.IsSobolevSmooth h) :
    let ψ := GPFilament.quotient (V · t) h
    Integrable (fun x ↦ a x * GPFilament.phaseDensity c T V Y θ t ψ x) ∧
      GPFilament.movingForm c (V · t) (Y · t) (θ · t) h h = (∫ x, (1 - a x) * GPFilament.movingDensity c (V · t) (Y · t) (θ · t) h h x)
        + (∫ x, a x * GPFilament.phaseDensity c T V Y θ t ψ x)
        - ∫ x, ∑ i, fderiv ℝ a x (EuclideanSpace.single i 1) * (GPFilament.modulusSlope (V · t) x (EuclideanSpace.single i 1) * ‖h x‖ ^ 2
          + ‖V x t‖ ^ 2 * ((ψ x).re * (ψ x).im) * GPFilament.phaseDrift c (V · t) (Y · t) x (EuclideanSpace.single i 1)) :=
  GPFilament.movingForm_phase hT H ht ha hm hV hh

/-- L9: the coefficient derivative in phase and amplitude outside a core. -/
theorem formRate_phase {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : GPFilament.IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {a : ℝ³ → ℝ} (ha : GPFilament.IsBoundedSmooth a) {m : ℝ} (hm : 0 < m) (hV : ∀ x ∈ tsupport a, m ≤ ‖V x t‖)
    {h : ℝ³ → ℂ} (hh : GPFilament.IsSobolevSmooth h) :
    let ψ := GPFilament.quotient (V · t) h
    Integrable (fun x ↦ a x * GPFilament.phaseRateDensity c T V Y θ t ψ x) ∧
      GPFilament.formRate c T V Y θ t h = (∫ x, (1 - a x) * GPFilament.rateDensity c T V Y θ t h x) + (∫ x, a x * GPFilament.phaseRateDensity c T V Y θ t ψ x)
        + ∫ x, ((∑ i, ∑ j, (fderiv ℝ (Y · t) x (EuclideanSpace.single i 1) j + fderiv ℝ (Y · t) x (EuclideanSpace.single j 1) i) * fderiv ℝ a x (EuclideanSpace.single i 1) * GPFilament.modulusSlope (V · t) x (EuclideanSpace.single j 1)
            - ∑ i, fderiv ℝ a x (EuclideanSpace.single i 1) * fderiv ℝ (fun x ↦ GPFilament.densityMotion T V Y θ x t - GPFilament.fieldDivergence (Y · t) x) x (EuclideanSpace.single i 1) / 2) * ‖h x‖ ^ 2
          + ‖V x t‖ ^ 2 * ((ψ x).re * (ψ x).im) * ∑ i, fderiv ℝ a x (EuclideanSpace.single i 1) * GPFilament.driftRate c T V Y θ x t (EuclideanSpace.single i 1)) :=
  GPFilament.formRate_phase hT H ht ha hm hV hh

/-- A4, first part: the estimate for the linearised curve equation at a fixed base, uniformly in time and with the loss of finitely many derivatives in space. Each
derivative in time of the forcing may cost a factor `μ`; the solution and its first derivative in time cost nothing. -/
theorem linear_curve_spatial {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r > 0, ∃ δ₀ > 0, ∀ m : ℕ, ∃ m' n : ℕ, ∀ N : ℝ, ∃ C : ℝ, ∀ {δ 𝔠 r' μ A : ℝ} {D : GPFilament.graphSpace L T → GPFilament.graphSpace L T → GPFilament.graphSpace L T × GPFilament.initialSpace L},
      r' ≤ r → 0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → 1 ≤ μ → GPFilament.IsCurveDerivative hT 𝔾 δ 𝔠 r' b D → ∀ z w, GPFilament.graphSeminorm Fact.out hT 0 z ≤ r' → GPFilament.graphSeminorm Fact.out hT n z ≤ N →
      GPFilament.circleNorm L m' ((D z w).2 : ℝ → GPFilament.StateValue) ≤ A →
      (∀ j a, j + a ≤ m' → ∀ t ∈ Icc 0 T, GPFilament.circleNorm L a (GPFilament.mixedDeriv T j 0 ((D z w).1.1 : ℝ → ℝ → GPFilament.StateValue) · t) ≤ A * μ ^ j) →
      ∀ t ∈ Icc 0 T, GPFilament.circleNorm L m ((w.1 : ℝ → ℝ → GPFilament.StateValue) · t) ≤ C * A ∧
        ∀ j a, j + a ≤ m → GPFilament.circleNorm L a (GPFilament.mixedDeriv T (j + 1) 0 (w.1 : ℝ → ℝ → GPFilament.StateValue) · t) ≤ C * A * μ ^ j :=
  GPFilament.linear_curve_spatial hT h𝔾 hb

/-- L7: the quotient `ψ = z/(i W)`. -/
theorem planarQuotient (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : GPFilament.planarQuotient w z y =
    (z y / (Complex.I * GLSolvability.vortex w y)) := rfl

/-- L7: the density of the planar form in phase and amplitude: `w² (|∇ψ|² - 4 (∇θ·∇ψ₁) ψ₂ + 2 w² ψ₂²)`. -/
theorem planarPhaseDensity (w : ℝ → ℝ) (ψ : ℝ² → ℂ) (y : ℝ²) : GPFilament.planarPhaseDensity w ψ y =
    (w ‖y‖ ^ 2 * (GPFilament.planarGradSq ψ y - 4 * ((fderiv ℝ ψ y !₂[-y 1, y 0]).re / ‖y‖ ^ 2) * (ψ y).im + 2 * w ‖y‖ ^ 2 * (ψ y).im ^ 2)) := rfl

/-- L7: the energy of a planar field: that of its zero phase, and the norm of `𝓗_W` of the rest. -/
theorem splitEnergy (w : ℝ → ℝ) (R : ℝ) (z : ℝ² → ℂ) : GPFilament.splitEnergy w R z =
    ((∫ r in (0 : ℝ)..R, (w r * deriv (GPFilament.zeroPhase w z) r) ^ 2 * r) + ∫ y in Metric.ball (0 : ℝ²) R, GPFilament.planarEnergyDensity w (GPFilament.withoutZeroPhase w z) y) := rfl

/-- L7: the disc form in phase and amplitude outside a core. The radial cutoff `a` vanishes near the centre and is `1` near the boundary. -/
theorem discForm_phase {w : ℝ → ℝ} (hw : IsVortexProfile w) {R p q : ℝ} (hp : 0 < p) (hpq : p < q) (hqR : q < R) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (ha₀ : ∀ r ≤ p, a r = 0) (ha₁ : ∀ r, q ≤ r → a r = 1) {U : Set ℝ²} {z : ℝ² → ℂ} (hU : IsOpen U) (hRU : Metric.closedBall 0 R ⊆ U) (hz : ContDiffOn ℝ 1 z U) :
    GPFilament.discForm w R z = (∫ y in Metric.ball (0 : ℝ²) R, (1 - a ‖y‖) * GPFilament.planarFormDensity w z y)
      + (∫ y in Metric.ball (0 : ℝ²) R, a ‖y‖ * GPFilament.planarPhaseDensity w (GPFilament.planarQuotient w z) y)
      - ∫ y in Metric.ball (0 : ℝ²) R, deriv a ‖y‖ * (logDeriv w ‖y‖ * ‖z y‖ ^ 2) :=
  GPFilament.discForm_phase hw hp hpq hqR ha ha₀ ha₁ hU hRU hz

/-- L7: the disc form is continuous in the energy of `splitEnergy`, uniformly in the radius. -/
theorem disc_continuity {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 1, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → Metric.closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
    |GPFilament.discForm w R z| ≤ C * GPFilament.splitEnergy w R z :=
  GPFilament.disc_continuity hw

/-- L7: outside the unit disc the energy controls the gradient of the phase and the amplitude. -/
theorem disc_phaseEnergy {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 1, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → Metric.closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
    ∫ y in Metric.ball (0 : ℝ²) R \ Metric.ball 0 1, (GPFilament.planarGradSq (GPFilament.planarQuotient w z) y + (GPFilament.planarQuotient w z y).im ^ 2) ≤ C * GPFilament.splitEnergy w R z :=
  GPFilament.disc_phaseEnergy hw

/-- L7: the mass in a fixed core costs a logarithm of the radius (planar part of `linear-eq-phasecoremass`). -/
theorem disc_coreMass {w : ℝ → ℝ} (hw : IsVortexProfile w) {p : ℝ} (hp : 1 ≤ p) : ∃ C : ℝ, ∀ R ≥ 2 * p, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → Metric.closedBall 0 R ⊆ U →
    ContDiffOn ℝ 1 z U → ∫ y in Metric.ball (0 : ℝ²) p, ‖z y‖ ^ 2 ≤
      C * ((1 + Real.log R) * GPFilament.splitEnergy w R z + R⁻¹ ^ 2 * ∫ y in Metric.ball (0 : ℝ²) R \ Metric.ball 0 (R / 2), (GPFilament.planarQuotient w z y).re ^ 2) :=
  GPFilament.disc_coreMass hw hp

/-- L7: a potential of the size `c/r` on the phase (planar part of `linear-eq-phaseinterfacebound`). -/
theorem disc_potential {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 2, ∀ c ≥ 0, ∀ η > 0, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → Metric.closedBall 0 R ⊆ U →
    ContDiffOn ℝ 1 z U → c * ∫ y in Metric.ball (0 : ℝ²) R \ Metric.ball 0 1, ‖GPFilament.planarQuotient w z y‖ ^ 2 / ‖y‖ ≤
      (η + C * c * R) * GPFilament.splitEnergy w R z + C * c ^ 2 / η * (∫ y in Metric.ball (0 : ℝ²) R, ‖z y‖ ^ 2)
        + C * c / R * ∫ y in Metric.ball (0 : ℝ²) R \ Metric.ball 0 (R / 2), (GPFilament.planarQuotient w z y).re ^ 2 :=
  GPFilament.disc_potential hw

/-- L7: the pairing of a field with sources of the sizes `p` and `q` in phase and amplitude. It replaces the primitive norm (`linear-eq-dualphase`). -/
theorem disc_pairing {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ C : ℝ, ∀ R ≥ 2, ∀ {p q : ℝ → ℝ}, ContinuousOn p (Icc 1 R) → ContinuousOn q (Icc 1 R) →
    (∀ r ∈ Icc 1 R, 0 ≤ p r ∧ 0 ≤ q r) → ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → Metric.closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
      ∫ y in Metric.ball (0 : ℝ²) R \ Metric.ball 0 1, (p ‖y‖ * |(GPFilament.planarQuotient w z y).re| + q ‖y‖ * |(GPFilament.planarQuotient w z y).im|) ≤
        C * ((∫ r in (1 : ℝ)..R, p r * √(1 + Real.log (R / r)) * r) + √(∫ r in (1 : ℝ)..R, p r ^ 2 * r ^ 3) + √(∫ r in (1 : ℝ)..R, q r ^ 2 * r))
          * √(GPFilament.splitEnergy w R z + R⁻¹ ^ 2 * ∫ y in Metric.ball (0 : ℝ²) R \ Metric.ball 0 (R / 2), (GPFilament.planarQuotient w z y).re ^ 2) :=
  GPFilament.disc_pairing hw

/-- A1: `f` is smooth for parameters in `K` and `y ∈ D`. In the variables `(v, η)`, at the point `y + (1 + ‖y‖) η`, its derivatives of order at most `m` are at most
`B (1 + ‖y‖)^p` for `η = 0`. -/
theorem isSymbol_iff {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E} : GPFilament.IsSymbol m B p K D f ↔
    ContDiffOn ℝ ∞ (Function.uncurry f) (K ×ˢ D) ∧ ∀ v ∈ K, ∀ y ∈ D, ∀ k ≤ m,
      ‖iteratedFDerivWithin ℝ k (fun z : Q × ℝ² ↦ f z.1 (y + (1 + ‖y‖) • z.2)) (K ×ˢ {η | y + (1 + ‖y‖) • η ∈ D}) (v, 0)‖ ≤ B * (1 + ‖y‖) ^ p :=
  ⟨fun h ↦ ⟨h.smooth, h.bound⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A1: the orders of a field for `‖y‖ < R`: bounded by `B` in the core, and with components of the orders `a`, `b` in phase and amplitude for `‖y‖ > 1`. -/
theorem isFieldSymbol_iff {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {w : ℝ → ℝ} {m : ℕ} {B a b : ℝ} {K : Set Q} {R : ℝ} {h : Q → ℝ² → ℂ} : GPFilament.IsFieldSymbol w m B a b K R h ↔
    GPFilament.IsSymbol m B 0 K (Metric.ball 0 5) h ∧ GPFilament.IsSymbol m B a K {y | 1 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (GLSolvability.psi w (h v) y).re) ∧
      GPFilament.IsSymbol m B b K {y | 1 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (GLSolvability.psi w (h v) y).im) :=
  ⟨fun h ↦ ⟨h.core, h.phase, h.amplitude⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- A1: rules of the calculus. The constants depend on the order only. -/
theorem IsSymbol.mono {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {m m' : ℕ} {B B' p : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E} (h : GPFilament.IsSymbol m B p K D f) (hm : m' ≤ m) (hB : B ≤ B') : GPFilament.IsSymbol m' B' p K D f :=
  GPFilament.IsSymbol.mono h hm hB

/-- A1: on a disc of radius `R` a power of `1 + ‖y‖` costs the same power of `1 + R`. -/
theorem IsSymbol.weaken {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {B p p' R : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E} (h : GPFilament.IsSymbol m B p K D f) (hB : 0 ≤ B) (hR : 0 ≤ R) (hD : D ⊆ Metric.ball 0 R) :
    GPFilament.IsSymbol m (B * (1 + R) ^ max (p - p') 0) p' K D f :=
  GPFilament.IsSymbol.weaken h hB hR hD

/-- A1: sums. -/
theorem IsSymbol.add {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {B B' p : ℝ} {K : Set Q} {D : Set ℝ²} {f g : Q → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hf : GPFilament.IsSymbol m B p K D f) (hg : GPFilament.IsSymbol m B' p K D g) :
    GPFilament.IsSymbol m (B + B') p K D (fun v y ↦ f v y + g v y) :=
  GPFilament.IsSymbol.add hK hD hf hg

/-- A1: products, for every bilinear map. -/
theorem IsSymbol.bilinear {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H] (A : E →L[ℝ] F →L[ℝ] H) (m : ℕ) : ∃ C : ℝ, ∀ {B B' p p' : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E} {g : Q → ℝ² → F},
    UniqueDiffOn ℝ K → IsOpen D → GPFilament.IsSymbol m B p K D f → GPFilament.IsSymbol m B' p' K D g → GPFilament.IsSymbol m (C * B * B') (p + p') K D (fun v y ↦ A (f v y) (g v y)) :=
  GPFilament.IsSymbol.bilinear A m

/-- A1: compositions with a smooth function, for symbols of order zero with values in a fixed compact set. -/
theorem IsSymbol.comp {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F} {U S : Set E} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) (hS : IsCompact S) (hSU : S ⊆ U) (m : ℕ) : ∃ C : ℝ,
    ∀ {B : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}, UniqueDiffOn ℝ K → IsOpen D → 1 ≤ B → GPFilament.IsSymbol m B 0 K D f → (∀ v ∈ K, ∀ y ∈ D, f v y ∈ S) → GPFilament.IsSymbol m (C * B ^ m) 0 K D (fun v y ↦ h (f v y)) :=
  GPFilament.IsSymbol.comp hU hh hS hSU m

/-- A1: a derivative in the normal variable gains one power. -/
theorem IsSymbol.fderiv_normal {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (h : GPFilament.IsSymbol (m + 1) B p K D f) :
    GPFilament.IsSymbol m B (p - 1) K D (fun v y ↦ fderiv ℝ (f v) y) :=
  GPFilament.IsSymbol.fderiv_normal hK hD h

/-- A1: derivatives in the parameters keep the order. -/
theorem IsSymbol.fderiv_param {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} {B p : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (h : GPFilament.IsSymbol (m + 1) B p K D f) :
    GPFilament.IsSymbol m B p K D (fun v y ↦ fderivWithin ℝ (f · y) K v) :=
  GPFilament.IsSymbol.fderiv_param hK hD h

/-- A1: functions of `y` only. -/
theorem IsSymbol.of_jets {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (p : ℝ) : ∃ C : ℝ, ∀ {B : ℝ} {K : Set Q} {D : Set ℝ²} {f : ℝ² → E}, UniqueDiffOn ℝ K → IsOpen D → ContDiffOn ℝ ∞ f D →
    (∀ k ≤ m, ∀ y ∈ D, ‖iteratedFDeriv ℝ k f y‖ ≤ B * (1 + ‖y‖) ^ (p - k)) → GPFilament.IsSymbol m (C * B) p K D (fun _ y ↦ f y) :=
  GPFilament.IsSymbol.of_jets p

/-- A1: a symbol is controlled by its mixed derivatives, and controls them. -/
theorem isSymbol_iff_jets {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (p : ℝ) : ∃ C ≥ 1, ∀ {B : ℝ} {K : Set Q} {D : Set ℝ²} {f : Q → ℝ² → E}, UniqueDiffOn ℝ K → IsOpen D → ContDiffOn ℝ ∞ (Function.uncurry f) (K ×ˢ D) →
    ((∀ j k, j + k ≤ m → ∀ v ∈ K, ∀ y ∈ D, ‖iteratedFDerivWithin ℝ j (fun v ↦ iteratedFDeriv ℝ k (f v) y) K v‖ ≤ B * (1 + ‖y‖) ^ (p - k)) → GPFilament.IsSymbol m (C * B) p K D f) ∧
    (GPFilament.IsSymbol m B p K D f → ∀ j k, j + k ≤ m → ∀ v ∈ K, ∀ y ∈ D, ‖iteratedFDerivWithin ℝ j (fun v ↦ iteratedFDeriv ℝ k (f v) y) K v‖ ≤ C * B * (1 + ‖y‖) ^ (p - k)) :=
  GPFilament.isSymbol_iff_jets m p

/-- A1: for `1 < ‖y‖ < 5` the field and its two components have the same size, so the orders of a field can be checked in the two regions separately. -/
theorem IsFieldSymbol.of_core {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) (a b : ℝ) : ∃ C : ℝ, ∀ {B R : ℝ} {K : Set Q} {h : Q → ℝ² → ℂ}, UniqueDiffOn ℝ K → 0 ≤ B → 5 ≤ R →
    GPFilament.IsSymbol m B 0 K (Metric.ball 0 5) h → GPFilament.IsSymbol m B a K {y | 3 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (GLSolvability.psi w (h v) y).re) →
    GPFilament.IsSymbol m B b K {y | 3 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (GLSolvability.psi w (h v) y).im) → GPFilament.IsFieldSymbol w m (C * B) a b K R h :=
  GPFilament.IsFieldSymbol.of_core hw m a b

/-- A2, A3: I4 for families in the symbol classes. -/
theorem inverse_family {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) : ∃ 𝒦 : GPFilament.planarSource →ₗ[ℝ] (ℝ² → ℂ),
    (∀ h, (∀ y, GLSolvability.linearizedOp w (𝒦 h) y = (h : ℝ² → ℂ) y) ∧ 𝒦 h 0 = 0) ∧
    (∀ q : ℝ, q ≤ p → ∀ m : ℕ, ∃ (m' L : ℕ) (C : ℝ), ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {R B : ℝ} {H : ℝ × P → GPFilament.planarSource},
      Convex ℝ K → UniqueDiffOn ℝ K → 20 ≤ R → 0 ≤ B → GPFilament.IsFieldSymbol w m' B (p - 2) q (univ ×ˢ K) (2 * R) (fun v ↦ (H v : ℝ² → ℂ)) →
      (∀ v ∈ (univ : Set ℝ) ×ˢ K, ∀ y, R ≤ ‖y‖ → (H v : ℝ² → ℂ) y = 0) → (1 ≤ p ∨ ∀ v ∈ (univ : Set ℝ) ×ˢ K, GLSolvability.SatisfiesOrthogonality w (H v)) →
      GPFilament.IsFieldSymbol w m (C * (1 + Real.log R) ^ L * B) p (max q (p - 2)) (univ ×ˢ K) R (fun v ↦ 𝒦 (H v))) :=
  GPFilament.inverse_family hw p

/-- A5, first part: a symbol of an order `p ≥ k` in the tube is, as a function on space, bounded with `k` derivatives at the price `ε^(-p)`. The derivatives are
those in the point and in all parameters, at a fixed point of space. -/
theorem symbol_transfer {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (M : ℕ → ℝ) : ∃ d > 0, ∀ (k : ℕ) (p : ℝ), k ≤ p → ∃ C : ℝ, ∀ {ε R B : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {f : ℝ × P → ℝ² → E} {F : ℝ³ → P → E},
      Convex ℝ K → UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1 → ε * R ≤ d → GPFilament.IsTubeFamily L (k + 3) M m K lam γ e₁ e₂ →
      GPFilament.IsSymbol k B p (univ ×ˢ K) {y | 5 < ‖y‖ ∧ ‖y‖ < R} f →
      (∀ s, ∀ v ∈ K, ∀ y : ℝ², 5 < ‖y‖ → ‖y‖ < R → F (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = f (s, v) y) →
      ∀ s, ∀ v ∈ K, ∀ y : ℝ², 5 < ‖y‖ → ‖y‖ < R → ContDiffWithinAt ℝ ∞ (Function.uncurry F) (univ ×ˢ K) (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y), v) ∧
        ∀ n ≤ k, ‖iteratedFDerivWithin ℝ n (Function.uncurry F) (univ ×ˢ K) (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y), v)‖ ≤ C * B * ε ^ (-p) :=
  GPFilament.symbol_transfer hL hm M

/-- A7: the derivative in the parameter along the filament. -/
theorem alongDeriv {P : Type} (f : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) : GPFilament.alongDeriv f v y = deriv (fun s ↦ f (s, v.2) y) v.1 := rfl

/-- A7: the derivative in the direction `τ` of the other parameters. -/
theorem paramDeriv {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (K : Set P) (τ : P) (f : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) :
    GPFilament.paramDeriv K τ f v y = fderivWithin ℝ (fun q ↦ f (v.1, q) y) K v.2 τ := rfl

/-- A7: the derivative in the variable `y j`. -/
theorem normalDeriv {P : Type} (j : Fin 2) (f : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) :
    GPFilament.normalDeriv j f v y = fderiv ℝ (f v) y (EuclideanSpace.single j 1) := rfl

/-- A7: the operator of second order in the tube with the coefficients `𝒯`. -/
theorem TubeCoefficients.apply {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (𝒯 : GPFilament.TubeCoefficients P) (K : Set P) (f : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) : 𝒯.apply K f v y =
    (Δ (f v)) y + Complex.I * 𝒯.σ * GPFilament.paramDeriv K 𝒯.τ f v y + 𝒯.a v y * GPFilament.alongDeriv (GPFilament.alongDeriv f) v y
      + ∑ j, 𝒯.a₁ j v y * GPFilament.alongDeriv (GPFilament.normalDeriv j f) v y
      + ∑ j, ∑ k, 𝒯.a₂ j k v y * GPFilament.normalDeriv j (GPFilament.normalDeriv k f) v y
      + 𝒯.b 0 v y * GPFilament.alongDeriv f v y + 𝒯.b 1 v y * GPFilament.paramDeriv K 𝒯.τ f v y + ∑ j, 𝒯.b₁ j v y * GPFilament.normalDeriv j f v y := rfl

/-- A7: the size of the coefficients: of order `ε²G`, with the power of `1 + ‖y‖` given by the number of normal derivatives, and `εG` for the drift. -/
theorem isSmallOperator_iff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ} {G ε : ℝ} {K : Set P} {R : ℝ} {𝒯 : GPFilament.TubeCoefficients P} : GPFilament.IsSmallOperator m G ε K R 𝒯 ↔
    (|𝒯.σ| ≤ 2 * ε ∧ ‖𝒯.τ‖ ≤ 1) ∧ GPFilament.IsSymbol m (ε ^ 2 * G) 0 (univ ×ˢ K) (Metric.ball 0 R) 𝒯.a ∧
      (∀ j, GPFilament.IsSymbol m (ε ^ 2 * G) 1 (univ ×ˢ K) (Metric.ball 0 R) (𝒯.a₁ j)) ∧
      (∀ j k, GPFilament.IsSymbol m (ε ^ 2 * G) 2 (univ ×ˢ K) (Metric.ball 0 R) (𝒯.a₂ j k)) ∧
      (∀ i, GPFilament.IsSymbol m (ε ^ 2 * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (𝒯.b i)) ∧
      ∀ j, GPFilament.IsSymbol m (ε * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (𝒯.b₁ j) :=
  ⟨fun h ↦ ⟨h.time, h.along, h.mixed, h.normal, h.params, h.drift⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- A7: the data are invariant under a translation `u` along the filament; the exponent `κ` may change by a multiple of `2πi`. -/
theorem isStagePeriodic {P : Type} (𝒯 : GPFilament.TubeCoefficients P) (K : Set P) (R u : ℝ) (κ Ξ : ℝ × P → ℝ² → ℂ) : GPFilament.IsStagePeriodic 𝒯 K R u κ Ξ ↔
    ∀ s, ∀ q ∈ K, ∀ y ∈ Metric.ball (0 : ℝ²) R,
      𝒯.a (s + u, q) y = 𝒯.a (s, q) y ∧ (∀ j, 𝒯.a₁ j (s + u, q) y = 𝒯.a₁ j (s, q) y) ∧ (∀ j k, 𝒯.a₂ j k (s + u, q) y = 𝒯.a₂ j k (s, q) y) ∧
        (∀ j, 𝒯.b j (s + u, q) y = 𝒯.b j (s, q) y ∧ 𝒯.b₁ j (s + u, q) y = 𝒯.b₁ j (s, q) y) ∧
        (∃ n : ℤ, κ (s + u, q) y = κ (s, q) y + 2 * Real.pi * n * Complex.I) ∧ Ξ (s + u, q) y = Ξ (s, q) y := Iff.rfl

/-- A7, first part: the residual in the tube is an operator of second order with small coefficients. The time is `t = a τ`, where `τ` is the first component of
the parameters; `a = 1` for slow data and `a = ε|log ε|/√2` for radiative data. The radius `d` of the tube does not depend on `ε`. -/
theorem tube_operator {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) : ∃ d > 0, ∀ k : ℕ, ∃ C : ℝ,
    ∀ {ε a R T G : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K → 0 < T → 0 < ε → ε ≤ 1 / 2 → 1 ≤ R → ε * R ≤ d →
      |Real.log ε| ≤ G → a = 1 ∨ a = ε * |Real.log ε| / √2 → GPFilament.IsTubeFamily L (k + 3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), GPFilament.IsBoundedFamily k M (Icc 0 T ×ˢ K) fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      ∃ 𝒯 : GPFilament.TubeCoefficients (ℝ × P), GPFilament.IsSmallOperator k (C * G) ε (Icc 0 T ×ˢ K) R 𝒯 ∧ GPFilament.IsStagePeriodic 𝒯 (Icc 0 T ×ˢ K) R L 0 0 ∧
        𝒯.τ = (1, 0) ∧ (a = 1 → 𝒯.σ = 0) ∧ (a ≠ 1 → 𝒯.σ = √2 * ε) ∧
        ∀ {g : ℝ × (ℝ × P) → ℝ² → ℂ}, ContDiffOn ℝ ∞ (Function.uncurry g) ((univ ×ˢ (Icc 0 T ×ˢ K)) ×ˢ Metric.ball 0 R) →
          ∀ s, ∀ τ ∈ Icc 0 T, ∀ q ∈ K, ∀ y ∈ Metric.ball 0 R,
            GPFilament.tubeResidual ε (a * T) (fun s t ↦ γ s (t / a, q)) (fun s t ↦ e₁ s (t / a, q)) (fun s t ↦ e₂ s (t / a, q)) (fun s y t ↦ g (s, (t / a, q)) y) s y (a * τ) =
              𝒯.apply (Icc 0 T ×ˢ K) g (s, (τ, q)) y + (1 - ‖g (s, (τ, q)) y‖ ^ 2 : ℝ) * g (s, (τ, q)) y :=
  GPFilament.tube_operator hL hm M

/-- F4: the approximation in the normal plane at `Γ(s, t)`, in the variables of the core and without the phase at the centre. -/
theorem TerminalStage.profile (D : GPFilament.TerminalStage) (ε s t : ℝ) (y : ℝ²) : D.profile ε s t y =
    Complex.exp (-(Complex.I * D.β s t)) * D.U (GPFilament.tubePoint (D.Γ · t) (D.e₁ · t) (D.e₂ · t) s (ε • y)) t := rfl

/-- F4: the properties of the terminal approximation of Theorem 3 at one `ε`, of regularity `N` and accuracy `M`. The number `B` bounds the geometry, `G` the quantities
that may grow like a power of `|log ε|`. -/
theorem isTerminalStage (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (N : ℕ) (M B G ε : ℝ) (D : GPFilament.TerminalStage) : GPFilament.IsTerminalStage L T γ₀ N M B G ε D ↔
    (GPFilament.IsSlabBounded T D.U) ∧
    (GPFilament.IsSlabSobolev T (GPFilament.gpResidual ε T D.U)) ∧
    (∀ t ∈ Icc 0 T, GPFilament.hNorm N (GPFilament.gpResidual ε T D.U · t) ≤ G * ε ^ M) ∧
    (∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ k (D.U · t) x‖ ≤ G / ε ^ k) ∧
    (∀ t ∈ Icc 0 T, MemLp (fderiv ℝ (D.U · t)) 2 ∧ MemLp (fun x ↦ 1 - ‖D.U x t‖ ^ 2) 2) ∧
    (IsEmbeddedFamily L T D.Γ) ∧
    (IsOrientedNormalFrame L T D.Γ D.e₁ D.e₂) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry D.β) (univ ×ˢ Icc 0 T) ∧ ∀ t ∈ Icc 0 T, Function.Periodic (D.β · t) L) ∧
    (∀ t ∈ Icc 0 T, ∀ s, ‖D.Γ s t - γ₀ s t‖ ≤ B / |Real.log ε| ∧ ‖deriv (D.Γ · t) s - deriv (γ₀ · t) s‖ ≤ B / |Real.log ε|) ∧
    (∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (D.Γ · t) s‖ ≤ B ∧ ‖iteratedDeriv k (D.e₁ · t) s‖ ≤ B ∧ ‖iteratedDeriv k (D.e₂ · t) s‖ ≤ B) ∧
    (∀ k ≤ N, 1 ≤ k → ∀ t ∈ Icc 0 T, ∀ s, |iteratedDeriv k (D.β · t) s| ≤ G) ∧
    (∀ t ∈ Icc 0 T, ∀ s, D.U (D.Γ s t) t = 0) ∧
    (∀ k ≤ N, ∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ < 1 → ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦ D.profile ε z.1 t z.2) (s, y)‖ ≤ B) :=
  ⟨fun h ↦ ⟨h.bounded, h.residual, h.residual_le, h.field_le, h.finite_energy, h.embedded, h.frame, h.phase, h.curve_le, h.jets_le, h.phase_le, h.centred, h.profile_le⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

/-- F4: the terminal approximations for all small `ε`, with constants that do not depend on `ε`: the profile of the vortex near the centre, no other zeros, and away from
the centre modulus nearly one and phase gradient nearly the Biot–Savart field of the centre. -/
theorem isConstruction (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (w : ℝ → ℝ) (N : ℕ) (M B : ℝ) (P : ℕ) (ε₀ : ℝ) (D : ℝ → GPFilament.TerminalStage) : GPFilament.IsConstruction L T γ₀ w N M B P ε₀ D ↔
    (∀ ε ∈ Ioo 0 ε₀, GPFilament.IsTerminalStage L T γ₀ N M B (B * |Real.log ε| ^ P) ε (D ε)) ∧
    (∀ R > 0, ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ ≤ R → ‖(D ε).profile ε s t y - GLSolvability.vortex w y‖ + ‖fderiv ℝ ((D ε).profile ε s t) y - fderiv ℝ (GLSolvability.vortex w) y‖ < η) ∧
    (∀ r > 0, ∃ c > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, ε * r ≤ Metric.infDist x (range ((D ε).Γ · t)) → c ≤ ‖(D ε).U x t‖) ∧
    (∀ r > 0, ∀ ϱ, ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ x, r ≤ Metric.infDist x (range ((D ε).Γ · t)) → ‖x‖ ≤ ϱ → |‖(D ε).U x t‖ - 1| + ‖fderiv ℝ ((D ε).U · t) x - (Complex.I * (D ε).U x t) • Complex.ofRealCLM.comp (innerSL ℝ (GPFilament.loopBiotSavart L ((D ε).Γ · t) x))‖ < η) :=
  ⟨fun h ↦ ⟨h.stage, h.core, h.modulus, h.exterior⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- F4: the `H¹` estimate of Theorem 4 for the linear equation about the rescaled approximation. The number `Λ` does not depend on the orders `N`, `M`. -/
theorem hasStageLinearBound (T Λ B : ℝ) (ε₀ : ℝ) (D : ℝ → GPFilament.TerminalStage) : GPFilament.HasStageLinearBound T Λ B ε₀ D ↔ ∀ ε ∈ Ioo 0 ε₀,
  GPFilament.HasLinearBound (ε ^ 2 * |Real.log ε|) T (fun X t ↦ 1 - 2 * ‖(D ε).U (ε • X) t‖ ^ 2) (fun X t ↦ -(D ε).U (ε • X) t ^ 2) 1 (B * ε ^ (-(4 + Λ * T))) := Iff.rfl

/-- F6 and F12, first part: a family of maps near a centred one has exactly one zero in the disc. The maps are smooth in all parameters; the bounds concern the
derivatives in `s` and `y` only, and each derivative of the perturbation `e` may cost a factor `ν`. -/
theorem zero_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (A : ℝ² ≃L[ℝ] ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) (M : ℝ) (p : ℕ) : ∃ c > 0, ∃ C : ℝ,
    ∀ {K : Set P} {ρ ν : ℝ} {H e : ℝ → P → ℝ² → ℂ}, Convex ℝ K → UniqueDiffOn ℝ K → 0 ≤ ρ → 1 ≤ ν → ρ * ν ≤ c →
      ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ H z.1.1 z.1.2 z.2) ((univ ×ˢ K) ×ˢ Metric.ball 0 r₀) →
      ContDiffOn ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ e z.1.1 z.1.2 z.2) ((univ ×ˢ K) ×ˢ Metric.ball 0 r₀) →
      (∀ s, ∀ v ∈ K, H s v 0 = 0 ∧ ∀ y ∈ Metric.ball 0 r₀, ‖fderiv ℝ (H s v) y - A‖ ≤ (4 * ‖(A.symm : ℂ →L[ℝ] ℝ²)‖)⁻¹) →
      (∀ n ≤ p + 1, ∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball (0 : ℝ²) r₀, ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ² ↦ H z.1 v z.2) (s, y)‖ ≤ M ∧
        ‖iteratedFDeriv ℝ n (fun z : ℝ × ℝ² ↦ e z.1 v z.2) (s, y)‖ ≤ ρ * ν ^ n) →
      ∃ ζ : ℝ → P → ℝ², ContDiffOn ℝ ∞ (Function.uncurry ζ) (univ ×ˢ K) ∧ ∀ s, ∀ v ∈ K, ζ s v ∈ Metric.ball 0 r₀ ∧
        (∀ y ∈ Metric.ball 0 r₀, H s v y + e s v y = 0 ↔ y = ζ s v) ∧ ∀ n ≤ p, ‖iteratedDeriv n (ζ · v) s‖ ≤ C * ρ * ν ^ n :=
  GPFilament.zero_family A hr₀ M p

/-- F5: a correction in the smooth Sobolev class keeps the energy finite. -/
theorem finite_energy {u η : ℝ³ → ℂ} {C : ℝ} (hu : ContDiff ℝ ∞ u) (hb : ∀ x, ‖u x‖ ≤ C) (h : MemLp (fderiv ℝ u) 2 ∧ MemLp (fun x ↦ 1 - ‖u x‖ ^ 2) 2)
    (hη : GPFilament.IsSobolevSmooth η) : MemLp (fderiv ℝ (u + η)) 2 ∧ MemLp (fun x ↦ 1 - ‖(u + η) x‖ ^ 2) 2 :=
  GPFilament.finite_energy hu hb h hη

/-- F4 and F5: near the terminal approximation there is an exact solution with finite energy and the same initial value. The difference has `k` derivatives in space
of any prescribed order in `ε`, if the orders of the construction are large. -/
theorem exact_solution {T Λ : ℝ} (hT : 0 < T) (hΛ : 0 ≤ Λ) (k : ℕ) (A : ℝ) : ∃ (N₀ : ℕ) (M₀ : ℝ), ∀ N ≥ N₀, ∀ M ≥ M₀, ∀ {L B ε₀ : ℝ} {P : ℕ} {γ₀ : ℝ → ℝ → ℝ³}
    {w : ℝ → ℝ} {D : ℝ → GPFilament.TerminalStage}, 0 < ε₀ → GPFilament.IsConstruction L T γ₀ w N M B P ε₀ D → GPFilament.HasStageLinearBound T Λ B ε₀ D →
      ∃ ε₁ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 ε₁, ∃ η : ℝ³ → ℝ → ℂ, GPFilament.IsSlabSobolev T η ∧ (∀ x, η x 0 = 0) ∧ IsFiniteEnergySolution ε T ((D ε).U + η) ∧
        ∀ j ≤ k, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η · t) x‖ ≤ ε ^ A :=
  GPFilament.exact_solution hT hΛ k A

/-- A2, A3: the radial cutoff of the core, `1` for `‖y‖ ≤ 1` and `0` for `‖y‖ ≥ 2`. -/
theorem coreCut (y : ℝ²) : GPFilament.coreCut y = Real.smoothTransition ((4 - ‖y‖ ^ 2) / 3) := rfl

/-- A2, A3: the part of a correction in the exponent. -/
theorem logPart (w : ℝ → ℝ) (Ξ : ℝ² → ℂ) (y : ℝ²) :
    GPFilament.logPart w Ξ y = (1 - GPFilament.coreCut y : ℝ) * (Ξ y / GLSolvability.vortex w y) := rfl

/-- A2, A3: the vortex with the correction `Ξ`, additive in the core and multiplicative outside. -/
theorem innerFactor (w : ℝ → ℝ) (Ξ : ℝ² → ℂ) (y : ℝ²) : GPFilament.innerFactor w Ξ y =
    (GLSolvability.vortex w y + GPFilament.coreCut y * Ξ y) * Complex.exp (GPFilament.logPart w Ξ y) := rfl

/-- A2, A3: the residual of a stage in the tube, divided by the exponential factors. -/
theorem stageResidual {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (w : ℝ → ℝ) (𝒯 : GPFilament.TubeCoefficients P) (K : Set P) (κ Ξ : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) :
    GPFilament.stageResidual w 𝒯 K κ Ξ v y =
      (𝒯.apply K (fun v y ↦ Complex.exp (κ v y) * GPFilament.innerFactor w (Ξ v) y) v y +
        (1 - ‖Complex.exp (κ v y) * GPFilament.innerFactor w (Ξ v) y‖ ^ 2 : ℝ) * (Complex.exp (κ v y) * GPFilament.innerFactor w (Ξ v) y)) /
          Complex.exp (κ v y + GPFilament.logPart w (Ξ v) y) := rfl

/-- A2, A3: the size of the exponent of the outer factors and of the corrections in the background. -/
theorem isSmallBackground_iff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} {m : ℕ} {G ε : ℝ} {K : Set P} {R : ℝ} {κ Ξ : ℝ × P → ℝ² → ℂ} :
    GPFilament.IsSmallBackground w m G ε K R κ Ξ ↔ ContDiffOn ℝ ∞ (Function.uncurry κ) ((univ ×ˢ K) ×ˢ Metric.ball 0 R) ∧
      GPFilament.IsSymbol m (ε * G) (-1) (univ ×ˢ K) (Metric.ball 0 R) (fun v y ↦ (κ v y).re) ∧
      (∀ j, GPFilament.IsSymbol m (ε * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (GPFilament.normalDeriv j κ)) ∧
      GPFilament.IsSymbol m G 0 (univ ×ˢ K) (Metric.ball 0 R) (GPFilament.alongDeriv κ) ∧
      (∀ u, ‖u‖ ≤ 1 → GPFilament.IsSymbol m G 0 (univ ×ˢ K) (Metric.ball 0 R) (GPFilament.paramDeriv K u κ)) ∧
      GPFilament.IsFieldSymbol w m (ε * G) 0 (-1) (univ ×ˢ K) R Ξ :=
  ⟨fun h ↦ ⟨h.smooth, h.modulus, h.normal, h.along, h.param, h.correction⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- A2, A3: the common hypotheses on the parameters and the scales. -/
theorem isStageScale_iff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {G ε R : ℝ} {K : Set P} : GPFilament.IsStageScale G ε R K ↔ Convex ℝ K ∧ UniqueDiffOn ℝ K ∧
    1 ≤ G ∧ 0 < ε ∧ ε * G ≤ 1 ∧ 20 ≤ R ∧ ε * (1 + R) ≤ G ∧ 1 ≤ G * ε * R ∧ Real.log R ≤ G :=
  ⟨fun h ↦ ⟨h.convex, h.unique, h.scales⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- A2, A3: the change of the residual under a correction. All terms other than the planar operator are smaller by a factor `ε`. -/
theorem profile_update {w : ℝ → ℝ} (hw : IsVortexProfile w) (a b p₁ p₂ : ℝ) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R B : ℝ} {𝒯 : GPFilament.TubeCoefficients P} {κ Ξ φ : ℝ × P → ℝ² → ℂ},
      GPFilament.IsStageScale G ε R K → GPFilament.IsSmallOperator m' G ε K R 𝒯 → GPFilament.IsSmallBackground w m' G ε K R κ Ξ → 0 ≤ B →
      GPFilament.IsFieldSymbol w m' (ε * G) 0 (-1) (univ ×ˢ K) R φ → GPFilament.IsFieldSymbol w m' B a b (univ ×ˢ K) R φ →
      a - 1 ≤ p₁ → b - 1 ≤ p₁ → a - 1 ≤ p₂ → b - 1 ≤ p₂ → (𝒯.σ = 0 ∨ b ≤ p₁ ∧ a ≤ p₂) →
      GPFilament.IsFieldSymbol w m (C * G ^ q * ε * B) p₁ p₂ (univ ×ˢ K) R
        (fun v y ↦ GPFilament.stageResidual w 𝒯 K κ (fun v y ↦ Ξ v y + φ v y) v y - GPFilament.stageResidual w 𝒯 K κ Ξ v y - GLSolvability.linearizedOp w (φ v) y) :=
  GPFilament.profile_update hw a b p₁ p₂ m

/-- F6 and F12: a small perturbation of the terminal approximation vanishes exactly on one closed curve, which is close to the centre. -/
theorem zero_curve {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {p N : ℕ} (hp : 1 ≤ p) (hN : p + 1 ≤ N)
    {M B ε₀ : ℝ} {P : ℕ} {D : ℝ → GPFilament.TerminalStage} (hε₀ : 0 < ε₀) (h : GPFilament.IsConstruction L T γ₀ w N M B P ε₀ D) : ∃ C : ℝ, ∃ ε₁ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 ε₁,
      ∀ η : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (Function.uncurry η) (univ ×ˢ Icc 0 T) → (∀ j ≤ p + 1, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η · t) x‖ ≤ ε ^ (p + 2)) →
      ∃ γ : ℝ → ℝ → ℝ³, IsEmbeddedFamily L T γ ∧ (∀ t ∈ Icc 0 T, {x | (D ε).U x t + η x t = 0} = range (γ · t)) ∧
        ∀ k ≤ p, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (fun s ↦ γ s t - (D ε).Γ s t) s‖ ≤ C * ε ^ 2 :=
  GPFilament.zero_curve hγ₀ hw hp hN hε₀ h

/-- F12: the distance of the zero curve from the first centre, from its distance to the terminal centre and the sum of the increments of the curve. -/
theorem zero_graph_sobolev {L : ℝ} (hL : 0 < L) {q N : ℕ} (hq : q ≤ N) {A B : ℝ} {γ Γ γ₁ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ) (hΓ : ContDiff ℝ ∞ Γ) (hγ₁ : ContDiff ℝ ∞ γ₁)
    (h : ∀ k ≤ q, ∀ s, ‖iteratedDeriv k (fun s ↦ γ s - Γ s) s‖ ≤ A) (h₁ : GPFilament.sobolevNorm L N (fun s ↦ Γ s - γ₁ s) ≤ B) :
    GPFilament.sobolevNorm L q (fun s ↦ γ s - γ₁ s) ≤ √((q + 1) * L) * A + B :=
  GPFilament.zero_graph_sobolev hL hq hγ hΓ hγ₁ h h₁

/-- F7: the profile of the solution in an oriented normal frame of its own zero curve. -/
theorem true_frame_limit {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {N : ℕ} (hN : 2 ≤ N)
    {M B C ε₀ : ℝ} {P : ℕ} {D : ℝ → GPFilament.TerminalStage} (hε₀ : 0 < ε₀) (h : GPFilament.IsConstruction L T γ₀ w N M B P ε₀ D) {η : ℝ → ℝ³ → ℝ → ℂ} {γ : ℝ → ℝ → ℝ → ℝ³}
    (hη : ∀ ε ∈ Ioo 0 ε₀, ContDiffOn ℝ ∞ (Function.uncurry (η ε)) (univ ×ˢ Icc 0 T) ∧ ∀ j ≤ 2, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η ε · t) x‖ ≤ ε ^ 3)
    (hγ : ∀ ε ∈ Ioo 0 ε₀, IsEmbeddedFamily L T (γ ε) ∧ (∀ t ∈ Icc 0 T, ∀ s, (D ε).U (γ ε s t) t + η ε (γ ε s t) t = 0) ∧
      ∀ k ≤ 1, ∀ t ∈ Icc 0 T, ∀ s, ‖iteratedDeriv k (fun s ↦ γ ε s t - (D ε).Γ s t) s‖ ≤ C * ε ^ 2) :
    ∃ ε₁ ∈ Ioc 0 ε₀, ∃ e₁ e₂ : ℝ → ℝ → ℝ → ℝ³,
      let F : GPFilament.FilamentFamily := ⟨fun ε ↦ (D ε).U + η ε, γ, e₁, e₂, fun ε ↦ (D ε).β⟩
      (∀ ε ∈ Ioo 0 ε₁, IsOrientedNormalFrame L T (γ ε) (e₁ ε) (e₂ ε) ∧ ∀ t ∈ Icc 0 T, ∀ s, HasDegreeOneZero (F.normalSlice ε s t)) ∧
        ∀ R > 0, ∀ ϑ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ s, ∀ y : ℝ², ‖y‖ ≤ R → ‖F.coreError w ε s t y‖ + ‖fderiv ℝ (F.coreError w ε s t) y‖ < ϑ :=
  GPFilament.true_frame_limit hγ₀ hw hN hε₀ h hη hγ

/-- F8: away from the filament the modulus of the solution tends to one and its phase gradient to the Biot–Savart field of the limit curve. -/
theorem current_limit {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} {N P : ℕ} {M B ε₀ : ℝ} {D : ℝ → GPFilament.TerminalStage} (hε₀ : 0 < ε₀)
    (h : GPFilament.IsConstruction L T γ₀ w N M B P ε₀ D) {η : ℝ → ℝ³ → ℝ → ℂ} (hη : ∀ ε ∈ Ioo 0 ε₀, ContDiffOn ℝ ∞ (Function.uncurry (η ε)) (univ ×ˢ Icc 0 T) ∧
      ∀ j ≤ 1, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (η ε · t) x‖ ≤ ε ^ 3)
    {K : Set (ℝ³ × ℝ)} (hK : IsCompact K) (hK₀ : ∀ p ∈ K, p.2 ∈ Icc 0 T ∧ p.1 ∉ range (γ₀ · p.2)) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ K, (D ε).U p.1 p.2 + η ε p.1 p.2 ≠ 0 ∧ |‖(D ε).U p.1 p.2 + η ε p.1 p.2‖ - 1| +
      ‖phaseGradient (fun x ↦ (D ε).U x p.2 + η ε x p.2) p.1 - biotSavart L γ₀ p.1 p.2‖ < ϑ :=
  GPFilament.current_limit hγ₀ hε₀ h hη hK hK₀ hϑ

/-- Section 9 of the paper: the conclusions of the main theorems follow from the construction of every order (Theorem 3) and the linear estimate (Theorem 4). -/
theorem filament_of_construction {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {ρ₀ : ℝ} (hρ₀ : GPFilament.IsUniformTubeRadius L T γ₀ ρ₀) {w : ℝ → ℝ}
    (hw : GPFilament.IsVortexProfile w) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (h : ∀ (N : ℕ) (M : ℝ), ∃ (δ B ε₀ : ℝ) (P : ℕ) (D : ℝ → GPFilament.TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < ε₀ ∧
      GPFilament.IsConstruction L T γ₀ w N M B P ε₀ D ∧ GPFilament.HasStageLinearBound T Λ B ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, GPFilament.SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
        ∀ t ∈ Icc 0 T, GPFilament.sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ P) (q : ℕ) :
    ∃ (C ε₀ : ℝ) (F : GPFilament.FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧ GPFilament.HasFilament L T γ₀ ρ₀ w C ε₀ F ∧
      ∃ (δ Cq bq : ℝ) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < Cq ∧ 0 ≤ bq ∧ ∀ ε ∈ Ioo 0 ε₀,
        GPFilament.SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧ ∀ t ∈ Icc 0 T, GPFilament.sobolevNorm L q (fun s ↦ F.γ ε s t - γ₁ ε s t) ≤ Cq * ε * |Real.log ε| ^ bq :=
  GPFilament.filament_of_construction hγ₀ hρ₀ hw hΛ h q

/-- A2, A3: a correction, cut off in the outer half of the tube. -/
theorem cutProfile {P : Type} (R : ℝ) (Φ : ℝ × P → ℝ² → ℂ) (v : ℝ × P) (y : ℝ²) :
    GPFilament.cutProfile R Φ v y = GPFilament.matchingCutoff (R / 2) y * Φ v y := rfl

/-- A2, A3: the conclusion of the two parts of Lemma 6.2. -/
theorem hasBatch_iff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} {𝒯 : GPFilament.TubeCoefficients P} {K : Set P} {R : ℝ} {κ Ξ : ℝ × P → ℝ² → ℂ} {m : ℕ} {B a b B' a' b' : ℝ} :
    GPFilament.HasBatch w 𝒯 K R κ Ξ m B a b B' a' b' ↔
      ∃ Φ : ℝ × P → ℝ² → ℂ, ContDiffOn ℝ ∞ (Function.uncurry Φ) ((univ ×ˢ K) ×ˢ univ) ∧ (∀ v, Φ v 0 = 0) ∧
        (∀ u, GPFilament.IsStagePeriodic 𝒯 K R u κ Ξ → ∀ s, ∀ q ∈ K, ∀ y, Φ (s + u, q) y = Φ (s, q) y) ∧ GPFilament.IsFieldSymbol w m B a b (univ ×ˢ K) R Φ ∧
        GPFilament.IsFieldSymbol w m B' a' b' (univ ×ˢ K) R (GPFilament.stageResidual w 𝒯 K κ fun v y ↦ Ξ v y + GPFilament.cutProfile R Φ v y) := Iff.rfl

/-- A2 (Lemma 6.2 (a)): slow data. -/
theorem slow_batch {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R : ℝ} {𝒯 : GPFilament.TubeCoefficients P} {κ Ξ : ℝ × P → ℝ² → ℂ},
      GPFilament.IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → GPFilament.IsSmallOperator m' G ε K R 𝒯 → 𝒯.σ = 0 → GPFilament.IsSmallBackground w m' G ε K R κ Ξ →
      GPFilament.IsFieldSymbol w m' (ε ^ 2 * G) (-2) 0 (univ ×ˢ K) R (GPFilament.stageResidual w 𝒯 K κ Ξ) →
      (∀ j : Fin 2, GPFilament.IsSymbol m' (ε ^ 3 * G) 0 (univ ×ˢ K) univ (fun v (_ : ℝ²) ↦
        ∫ y, GPFilament.matchingCutoff R y * ⟪GPFilament.stageResidual w 𝒯 K κ Ξ v y, fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)⟫_ℝ)) →
      GPFilament.HasBatch w 𝒯 K R κ Ξ m (C * G ^ q * ε ^ 2) 0 0 (C * G ^ q * ε ^ (J + 1)) (J - 3) (J - 1) :=
  GPFilament.slow_batch hw hJ m

/-- A3 (Lemma 6.2 (b)): radiative data. -/
theorem radiative_batch {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R A : ℝ} {𝒯 : GPFilament.TubeCoefficients P} {κ Ξ : ℝ × P → ℝ² → ℂ} {c : ℝ × P → ℝ},
      GPFilament.IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → 0 ≤ A → A ≤ 1 → GPFilament.IsSmallOperator m' G ε K R 𝒯 → GPFilament.IsSmallBackground w m' G ε K R κ Ξ →
      GPFilament.IsSymbol m' (A * G) 0 (univ ×ˢ K) univ (fun v (_ : ℝ²) ↦ c v) →
      GPFilament.IsFieldSymbol w m' (ε ^ 2 * A * G) (-1) 0 (univ ×ˢ K) R (fun v y ↦ GPFilament.stageResidual w 𝒯 K κ Ξ v y -
        Complex.I * GLSolvability.vortex w y * (Complex.I * (√2 * ε * c v * (1 - w ‖y‖ ^ 2) : ℝ))) →
      GPFilament.HasBatch w 𝒯 K R κ Ξ m (C * G ^ q * ε * A) 0 (-1) (C * G ^ q * ε ^ (J + 1) * A) (J - 2) (J - 1) :=
  GPFilament.radiative_batch hw hJ m

/-- A6, A7: a function on space with bounded derivatives, in the tube and at the scale of the core, is a symbol of order zero. After subtraction of its value on
the curve it has order one and the factor `ε`. The derivatives are those in the point and in all parameters. -/
theorem pullback_symbol {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (M : ℕ → ℝ) (k : ℕ) : ∃ C : ℝ, ∀ {d ε R B : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {F : ℝ³ → P → E},
      Convex ℝ K → UniqueDiffOn ℝ K → d ≤ 1 → 0 < ε → ε ≤ 1 → ε * R ≤ d → GPFilament.IsTubeFamily L (k + 3) M m K lam γ e₁ e₂ → ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ K) →
      (∀ n ≤ k + 1, ∀ s, ∀ v ∈ K, ∀ z : ℝ², ‖z‖ < d → ‖iteratedFDerivWithin ℝ n (Function.uncurry F) (univ ×ˢ K) (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s z, v)‖ ≤ B) →
      GPFilament.IsSymbol k (C * B) 0 (univ ×ˢ K) (Metric.ball 0 R) (fun v y ↦ F (GPFilament.tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2) ∧
        GPFilament.IsSymbol k (C * ε * B) 1 (univ ×ˢ K) (Metric.ball 0 R)
          (fun v y ↦ F (GPFilament.tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2 - F (γ v.1 v.2) v.2) :=
  GPFilament.pullback_symbol hL hm M k

/-- A4, second part: the velocity of the curve `u + h + g` differs from that of `u + h` by the linear part at the fixed curve `u`, up to a quadratic term. The
curves depend on parameters in `K`, among them the time; all derivatives are counted without weights, and no equation is assumed. -/
theorem field_increment {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) (k : ℕ) (N : ℝ) : ∃ C : ℝ,
    ∀ {δ 𝔠 η η' : ℝ} {K : Set P} {b : P → GPFilament.Background} {u h g : ℝ → P → ℝ² × ℝ}, δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ → Convex ℝ K → UniqueDiffOn ℝ K →
      (∀ v ∈ K, (b v).IsSmooth L 𝔞 ∧ (b v).IsBounded L R δ 𝔠) → GPFilament.IsBoundedFamily (k + 1) (fun _ ↦ N) K (fun s v ↦ GPFilament.backgroundJet (b v) δ 𝔠 s) →
      (∀ f ∈ ({u, h, g} : Set (ℝ → P → ℝ² × ℝ)), ∀ v ∈ K, Function.Periodic (f · v) L ∧ ∀ s, (f s v).2 = (f 0 v).2) →
      (∀ f ∈ ({u, h, g} : Set (ℝ → P → ℝ² × ℝ)), ∀ v ∈ K, ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (f · v) s‖ < ρ / 3) →
      GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ N) K u → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ η) K h → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ η') K g → η ≤ 1 → η' ≤ 1 →
      let J : (ℝ → P → ℝ² × ℝ) → P → C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) := fun f v ↦
        GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (fun s ↦ (f s v).1) (f 0 v).2 s, GPFilament.backgroundJet (b v) δ 𝔠 s)
      GPFilament.IsBoundedFamily k (fun _ ↦ C * (η + η') * η') K fun s v ↦ 𝔾 (J (u + h + g) v) (s : AddCircle L) - 𝔾 (J (u + h) v) (s : AddCircle L) -
        fderiv ℝ 𝔾 (J u v) (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (fun s ↦ (g s v).1) (g 0 v).2 s, 0)) (s : AddCircle L) :=
  GPFilament.field_increment h𝔾 k N

/-- L18 (Theorem 4), last step: the linear estimate about the approximations follows from an energy `Q` for smooth solutions which controls the norm of `H¹` with a loss
`c⁻¹` and grows at most at the rate `2Λ|log ε|`. Here `c = ε²|log ε|`, and the constants do not depend on `ε`. -/
theorem stage_linear_of_energy {T Λ C ε₀ : ℝ} (hT : 0 < T) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C) (hε₀ : ε₀ ≤ Real.exp (-1)) {D : ℝ → GPFilament.TerminalStage}
    (h : ∀ ε ∈ Ioo 0 ε₀, ∀ {F Φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℂ}, GPFilament.IsSlabSobolev T F → GPFilament.IsSlabSobolev T Φ → (∀ x, Φ x 0 = 0) →
      GPFilament.IsSchrodingerSolution (ε ^ 2 * |Real.log ε|) T (fun X t ↦ 1 - 2 * ‖(D ε).U (ε • X) t‖ ^ 2) (fun X t ↦ -(D ε).U (ε • X) t ^ 2) F Φ →
      ∃ Q Q' : ℝ → ℝ, ContinuousOn Q (Icc 0 T) ∧ Q 0 = 0 ∧ (∀ t ∈ Ioo 0 T, HasDerivAt Q (Q' t) t) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ Q t ∧ (ε ^ 2 * |Real.log ε|) ^ 2 * GPFilament.hNorm 1 (Φ · t) ^ 2 ≤ C * Q t) ∧
        ∀ t ∈ Ioo 0 T, Q' t ≤ 2 * Λ * |Real.log ε| * Q t + C * (ε ^ 2 * |Real.log ε|)⁻¹ * √(Q t) * GPFilament.hNorm 1 (F · t)) :
    ∃ B, GPFilament.HasStageLinearBound T Λ B ε₀ D :=
  GPFilament.stage_linear_of_energy hT hΛ hC hε₀ h

/-- L7: the data of a background with one filament. -/
theorem filamentData (L T ε d r₁ : ℝ) (γ e₁ e₂ : ℝ → ℝ → ℝ³) (Θ : ℝ → ℝ² → ℝ → ℝ) (v : ℝ → ℝ² → ℝ → ℂ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ) (B : GPFilament.FilamentData) :
    B = ⟨L, T, ε, d, r₁, γ, e₁, e₂, Θ, v, V, Y, θ⟩ ↔ B.L = L ∧ B.T = T ∧ B.ε = ε ∧ B.d = d ∧ B.r₁ = r₁ ∧ B.γ = γ ∧ B.e₁ = e₁ ∧ B.e₂ = e₂ ∧ B.Θ = Θ ∧ B.v = v ∧ B.V = V ∧ B.Y = Y ∧ B.θ = θ := by
  cases B; simp

/-- L7: the small parameter in front of `∂_t`. -/
theorem FilamentData.c (B : GPFilament.FilamentData) : B.c =
    B.ε ^ 2 * |Real.log B.ε| := rfl

/-- L7: the filament in the variables `X`. -/
theorem FilamentData.curve (B : GPFilament.FilamentData) (t : ℝ) (s : ℝ) : B.curve t s =
    B.ε⁻¹ • B.γ s t := rfl

/-- L7: the point with the coordinates `(s, y)`. -/
theorem FilamentData.point (B : GPFilament.FilamentData) (t : ℝ) (s : ℝ) (y : ℝ²) : B.point t s y =
    GPFilament.tubePoint (B.curve t) (B.e₁ · t) (B.e₂ · t) s y := rfl

/-- L7: the distance to the filament. -/
theorem FilamentData.dist (B : GPFilament.FilamentData) (t : ℝ) (x : ℝ³) : B.dist t x =
    Metric.infDist x (range (B.curve t)) := rfl

/-- L7: the radius where the tube norms end. -/
theorem FilamentData.R (B : GPFilament.FilamentData) : B.R =
    4 * B.d / B.ε := rfl

/-- L7: the unit tangent at the parameter `s`. -/
theorem FilamentData.tangent (B : GPFilament.FilamentData) (t : ℝ) (s : ℝ) : B.tangent t s =
    GPFilament.framedTangent (GPFilament.speed B.γ t / B.ε) (B.curve t) s := rfl

/-- L7: the radial cutoff: `0` for `r ≤ r₁`, `1` for `r ≥ 2 r₁`. -/
theorem FilamentData.cut (B : GPFilament.FilamentData) (r : ℝ) : B.cut r =
    Real.smoothTransition ((r ^ 2 / B.r₁ ^ 2 - 1) / 3) := rfl

/-- L7: the coefficient `s` of (`linear-eq-defects`). -/
theorem FilamentData.sDefect (B : GPFilament.FilamentData) (t : ℝ) (x : ℝ³) : B.sDefect t x =
    2 * GPFilament.residualImag B.c B.T B.V x t - B.c * GPFilament.densityMotion B.T B.V B.Y B.θ x t := rfl

/-- L7: the coefficient `e` of (`linear-eq-defects`). -/
theorem FilamentData.eDefect (B : GPFilament.FilamentData) (t : ℝ) (x : ℝ³) : B.eDefect t x =
    -B.c * GPFilament.phaseMotion B.T B.V B.Y B.θ x t - GPFilament.residualReal B.c B.T B.V x t := rfl

/-- L7: the field `η` of a perturbation in the normal discs: `i W ψ` for `r ≥ 2 r₁`, and `e^{-iΘ} h` for `r ≤ r₁`. -/
theorem FilamentData.reduced (B : GPFilament.FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) (s : ℝ) (y : ℝ²) : B.reduced t w h s y =
    (((1 - B.cut ‖y‖ : ℝ) : ℂ) + (B.cut ‖y‖ : ℂ) * (GLSolvability.vortex w y / B.v s y t)) * Complex.exp (-Complex.I * B.Θ s y t) * h (B.point t s y) := rfl

/-- L7: the energy of a perturbation transverse to the filament, `𝒩_*`. -/
theorem FilamentData.transverseEnergy (B : GPFilament.FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) : B.transverseEnergy t w h =
    B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, GPFilament.splitEnergy w B.R (B.reduced t w h s))
    + ∫ x in {x | B.R ≤ B.dist t x}, ‖B.V x t‖ ^ 2 * (‖fderiv ℝ (GPFilament.quotient (B.V · t) h) x‖ ^ 2 + ‖B.V x t‖ ^ 2 * (GPFilament.quotient (B.V · t) h x).im ^ 2) := rfl

/-- L7: the square of the tangential derivative in the form, over the part `A` of the normal discs. -/
theorem FilamentData.longFormOn (B : GPFilament.FilamentData) (t : ℝ) (A : Set ℝ²) (h : ℝ³ → ℂ) : B.longFormOn t A h =
    B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in A, GPFilament.speed B.γ t * GPFilament.tubeFactor (GPFilament.speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y *
    ((1 - B.cut ‖y‖) * ‖fderiv ℝ h (B.point t s y) (B.tangent t s)‖ ^ 2
      + B.cut ‖y‖ * (‖B.V (B.point t s y) t‖ ^ 2 * ‖fderiv ℝ (GPFilament.quotient (B.V · t) h) (B.point t s y) (B.tangent t s)‖ ^ 2)) := rfl

/-- L7: the square of the tangential derivative over the tube of radius `R = 4 d/ε`, and over its outer part `R/4 ≤ r < R`. -/
theorem FilamentData.longForm (B : GPFilament.FilamentData) (t : ℝ) (h : ℝ³ → ℂ) : B.longForm t h =
    B.longFormOn t (Metric.ball 0 B.R) h := rfl

/-- L7: the square of the tangential derivative over the outer part of the tube. -/
theorem FilamentData.farForm (B : GPFilament.FilamentData) (t : ℝ) (h : ℝ³ → ℂ) : B.farForm t h =
    B.longFormOn t (Metric.ball 0 B.R \ Metric.ball 0 (B.R / 4)) h := rfl

/-- L7: the square of the auxiliary norm `𝒳`. -/
theorem FilamentData.auxEnergy (B : GPFilament.FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) : B.auxEnergy t w h =
    B.transverseEnergy t w h + B.longForm t h + B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 := rfl

/-- L7: the fixed-core measurements of the translations. -/
theorem FilamentData.coreMoment (B : GPFilament.FilamentData) (t : ℝ) (w χ : ℝ → ℝ) (h : ℝ³ → ℂ) (j : Fin 2) (s : ℝ) : B.coreMoment t w χ h j s =
    GPFilament.cutoffMoment w χ B.R (B.reduced t w h s) j := rfl

/-- L7: the properties of the background at one time that the static estimates use. -/
theorem isStaticBackground (w : ℝ → ℝ) (K : ℝ) (B : GPFilament.FilamentData) (t : ℝ) : GPFilament.IsStaticBackground w K B t ↔
    (0 < B.L ∧ B.L ≤ K ∧ 0 < B.T ∧ 0 < B.ε ∧ 0 < B.d ∧ 1 ≤ B.r₁ ∧ B.r₁ ≤ K ∧ 8 * B.r₁ ≤ B.R ∧ t ∈ Icc 0 B.T) ∧
    (GPFilament.IsMovingData B.T B.V B.Y B.θ) ∧
    (GPFilament.IsControlledTube K B.L (8 * B.d / B.ε) (GPFilament.speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t)) ∧
    (GPFilament.speed B.γ t ∈ Icc K⁻¹ K) ∧
    (∀ s : ℝ, ‖GPFilament.normalCurvature (GPFilament.speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) s‖ ≤ K * B.ε) ∧
    (∀ s : ℝ, |GPFilament.frameConnection (B.e₁ · t) (B.e₂ · t) s| ≤ K) ∧
    (ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ B.Θ p.1 p.2 t) (univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ∧ ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ B.v p.1 p.2 t) (univ ×ˢ Metric.ball 0 (8 * B.d / B.ε))) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.V (B.point t s y) t = Complex.exp (Complex.I * B.Θ s y t) * B.v s y t) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁), ‖B.v s y t - GLSolvability.vortex w y‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ ‖fderiv ℝ (fun y ↦ B.v s y t - GLSolvability.vortex w y) y‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ ‖deriv (fun s ↦ B.v s y t) s‖ ≤ K) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁), ‖fderiv ℝ (fun y ↦ B.Θ s y t) y‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ |deriv (fun s ↦ B.Θ s y t) s| ≤ K) ∧
    (∀ x : ℝ³, B.c * ‖B.Y x t‖ ≤ B.ε ^ (7 / 8 : ℝ)) ∧
    (∀ x : ℝ³, B.dist t x ≤ 2 * B.r₁ → B.c * |B.θ x t| ≤ B.ε ^ (7 / 8 : ℝ)) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.r₁ ≤ ‖y‖ → |‖B.v s y t‖ / w ‖y‖ - 1| ≤ B.ε ^ (3 / 4 : ℝ)) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.r₁ ≤ ‖y‖ → ∀ u : ℝ², |GPFilament.modulusSlope (B.V · t) (B.point t s y) (u 0 • B.e₁ s t + u 1 • B.e₂ s t) - logDeriv w ‖y‖ * (⟪y, u⟫_ℝ / ‖y‖)| ≤ B.ε ^ (7 / 8 : ℝ) * ‖u‖) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.r₁ ≤ ‖y‖ → |GPFilament.phaseDrift B.c (B.V · t) (B.Y · t) (B.point t s y) (B.tangent t s)| ≤ B.ε ^ (7 / 8 : ℝ)) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.r₁ ≤ ‖y‖ → ∀ u : ℝ², |GPFilament.phaseDrift B.c (B.V · t) (B.Y · t) (B.point t s y) (u 0 • B.e₁ s t + u 1 • B.e₂ s t) - 2 * (⟪!₂[-y 1, y 0], u⟫_ℝ / ‖y‖ ^ 2)| ≤ B.ε ^ (3 / 4 : ℝ) * ‖u‖) ∧
    (∀ x : ℝ³, B.r₁ ≤ B.dist t x → |B.sDefect t x| ≤ K * B.c ∧ (B.dist t x < 8 * B.d / B.ε → |B.eDefect t x| ≤ K * B.c / B.dist t x)) ∧
    (∀ x : ℝ³, B.R ≤ B.dist t x → ‖B.V x t‖ ∈ Icc (1 / 2) 2 ∧ ∀ u : ℝ³, |GPFilament.phaseDrift B.c (B.V · t) (B.Y · t) x u| ≤ B.ε ^ (3 / 4 : ℝ) * ‖u‖) ∧
    (∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧ (∀ x, B.R ≤ B.dist t x → |B.eDefect t x| ≤ g x + K * B.c ^ 2) ∧ Integrable (fun x ↦ g x ^ (3 / 2 : ℝ)) ∧ ∫ x, g x ^ (3 / 2 : ℝ) ≤ B.ε ^ (1 / 8 : ℝ)) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ ↦ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩

/-- L7: the zero phase has at most a logarithmic mass in the core (`linear-eq-phasecoremass`). The derivative along the filament enters only far from the core. -/
theorem core_mass {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {t : ℝ}, GPFilament.IsStaticBackground w K B t → B.d = d →
    B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h →
      B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in Metric.ball (0 : ℝ²) (4 * B.r₁), ‖B.reduced t w h s y‖ ^ 2 ≤
        C * |Real.log B.ε| * (B.transverseEnergy t w h + B.farForm t h) :=
  GPFilament.core_mass hw

/-- L7: Lemma 8.6. The form without the square of the tangential derivative controls the transverse energy up to the fixed-core measurements, and is bounded by it. -/
theorem regional_estimates {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) :
    ∃ κ > 0, ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {t : ℝ}, GPFilament.IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
      ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h →
        let N := B.transverseEnergy t w h
        let S := B.longForm t h
        let b := GPFilament.movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h
        κ * N - B.ε ^ (1 / 16 : ℝ) * S - C * (B.ε⁻¹ * ∑ j, ∫ s in (0 : ℝ)..B.L, B.coreMoment t w χ h j s ^ 2) - C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 ≤ b - S ∧
          |b - S| ≤ C * N + B.ε ^ (1 / 16 : ℝ) * S + C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 :=
  GPFilament.regional_estimates hw hχ hχ₀ hχ₁ hχ₂ K

/-- L7: Lemma 8.6 (`linear-eq-Xcontinuity`, `linear-eq-fixedcorepositive`). The form is continuous in the auxiliary norm, and coercive up to the fixed-core measurements. -/
theorem regional_form {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) :
    ∃ κ > 0, ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {t : ℝ}, GPFilament.IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
      (∀ {h k : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h → GPFilament.IsSobolevSmooth k →
        |GPFilament.movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h k| ≤ C * √(B.auxEnergy t w h) * √(B.auxEnergy t w k)) ∧
      ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h →
        κ * (B.transverseEnergy t w h + B.longForm t h) - C * (B.ε⁻¹ * ∑ j, ∫ s in (0 : ℝ)..B.L, B.coreMoment t w χ h j s ^ 2) - C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 ≤
          GPFilament.movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h :=
  GPFilament.regional_form hw hχ hχ₀ hχ₁ hχ₂ K

/-- C12, in the coordinates of the paper: Theorem 2 with the coefficients `f₁`, `f₂`, `f₃` of `γ - γ⁰` in a frame of constant connection `𝔞`. They vanish at time zero, are
`O(1/|log ε|)` in every Sobolev norm, and solve (4.19) and the constraint (4.13). Here `k₁`, `k₂` are the curvatures of `γ⁰` in the frame and `μ` is the rotation of the frame in time. -/
theorem corrected_graph {L T δ 𝔞 : ℝ} {γ₀ e₁ e₂ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) (he : IsOrientedNormalFrame L T γ₀ e₁ e₂)
    (h𝔞 : ∀ t ∈ Icc 0 T, ∀ s, GPFilament.frameConnection (e₁ · t) (e₂ · t) s = 𝔞) {w : ℝ → ℝ} (hw : IsVortexProfile w) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ε₀ < Real.exp (-2) ∧ ∃ C : ℕ → ℝ, ∀ ε ∈ Ioc 0 ε₀, ∃ (γ : ℝ → ℝ → ℝ³) (a f₁ f₂ f₃ : ℝ → ℝ → ℝ),
      GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ a ∧
      (∀ γ' a', GPFilament.SolvesRefinedLaw L T δ ε w γ₀ γ' a' → ∀ t ∈ Icc 0 T, ∀ s, γ' s t = γ s t ∧ a' s t = a s t) ∧
      (∀ f ∈ ({f₁, f₂, f₃} : Set (ℝ → ℝ → ℝ)), ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T) ∧ (∀ t ∈ Icc 0 T, Function.Periodic (f · t) L) ∧ (∀ s, f s 0 = 0) ∧
        ∀ t ∈ Icc 0 T, ∀ m, GPFilament.circleNorm L m (f · t) ≤ C m * |Real.log ε|⁻¹) ∧
      GPFilament.speed γ 0 = 1 ∧ ∀ t ∈ Icc 0 T, |GPFilament.speed γ t - 1| ≤ C 0 * |Real.log ε|⁻¹ ∧ ∀ s,
        γ s t = γ₀ s t + f₃ s t • deriv (γ₀ · t) s + f₁ s t • e₁ s t + f₂ s t • e₂ s t ∧
        let k₁ : ℝ → ℝ := fun s ↦ ⟪deriv (deriv (γ₀ · t)) s, e₁ s t⟫_ℝ
        let k₂ : ℝ → ℝ := fun s ↦ ⟪deriv (deriv (γ₀ · t)) s, e₂ s t⟫_ℝ
        let q₁ := deriv k₁ s - 𝔞 * k₂ s
        let q₂ := deriv k₂ s + 𝔞 * k₁ s
        let μ := ⟪derivWithin (e₁ s) (Icc 0 T) t, e₂ s t⟫_ℝ
        let G := a s t • GPFilament.unitTangent γ s t + GPFilament.correctedVelocity L δ ε w γ s t
        derivWithin (f₁ s) (Icc 0 T) t = ⟪G, e₁ s t⟫_ℝ + k₂ s + f₃ s t * q₂ + μ * f₂ s t ∧
        derivWithin (f₂ s) (Icc 0 T) t = ⟪G, e₂ s t⟫_ℝ - k₁ s - f₃ s t * q₁ - μ * f₁ s t ∧
        derivWithin (f₃ s) (Icc 0 T) t = ⟪G, deriv (γ₀ · t) s⟫_ℝ - f₁ s t * q₂ + f₂ s t * q₁ ∧
        deriv (f₃ · t) s = k₁ s * f₁ s t + k₂ s * f₂ s t - 1 + √(GPFilament.speed γ t ^ 2 - (deriv (f₁ · t) s - 𝔞 * f₂ s t + k₁ s * f₃ s t) ^ 2
          - (deriv (f₂ · t) s + 𝔞 * f₁ s t + k₂ s * f₃ s t) ^ 2) :=
  GPFilament.corrected_graph hγ₀ he h𝔞 hw hδ

/-- L16, first part (`linear-eq-Qintrocomparisons`, `linear-eq-smallmassrate`): the auxiliary norm lies between `c` times the norm of `H¹` and the norm of `H¹`, and the form of
`h` and `i h` costs one factor `c⁻¹`. -/
theorem aux_comparison {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) : ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {t : ℝ},
    GPFilament.IsStaticBackground w K B t → (∀ x, B.c * |B.θ x t| ≤ K) → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h →
      B.c ^ 2 * GPFilament.hNorm 1 h ^ 2 ≤ C * B.auxEnergy t w h ∧ B.auxEnergy t w h ≤ C * GPFilament.hNorm 1 h ^ 2 ∧
        B.c * |GPFilament.movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h (fun x ↦ Complex.I * h x)| ≤ C * B.auxEnergy t w h :=
  GPFilament.aux_comparison hw K

/-- L16, first part: along the linearised equation the form with the mass term changes at the rate of its coefficients, up to the auxiliary norm and one pairing with the forcing. -/
theorem energy_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) : ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {F Φ : ℝ³ → ℝ → ℂ},
    GPFilament.IsSlabSobolev B.T F → GPFilament.IsSlabSobolev B.T Φ → GPFilament.IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2) (fun x t ↦ -B.V x t ^ 2) F Φ → B.d = d → B.ε ≤ ε₀ →
      ∀ {t : ℝ}, GPFilament.IsStaticBackground w K B t → (∀ x, B.c * |B.θ x t| ≤ K) → ∀ g ≥ 0, ∃ Q' : ℝ,
        HasDerivWithinAt (fun t ↦ GPFilament.movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (Φ · t) (Φ · t) + g * B.c ^ 2 * ∫ x, ‖Φ x t‖ ^ 2) Q' (Icc 0 B.T) t ∧
          |Q' - GPFilament.formRate B.c B.T B.V B.Y B.θ t (Φ · t)| ≤ C * (1 + g) * (B.auxEnergy t w (Φ · t) + B.c⁻¹ * √(B.auxEnergy t w (Φ · t)) * GPFilament.hNorm 1 (F · t)) :=
  GPFilament.energy_rate hw K

/-- L9: the further properties of the background at one time that the bound of the coefficient derivative uses. -/
theorem isRateBackground (w : ℝ → ℝ) (K : ℝ) (B : GPFilament.FilamentData) (t : ℝ) : GPFilament.IsRateBackground w K B t ↔
    GPFilament.IsStaticBackground w K B t ∧
    (∀ x u : ℝ³, |⟪fderiv ℝ (B.Y · t) x u, u⟫_ℝ| ≤ K * ‖u‖ ^ 2) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁), ∀ u : ℝ³, |⟪fderiv ℝ (B.Y · t) (B.point t s y) u, u⟫_ℝ| ≤ K * ⟪u, B.tangent t s⟫_ℝ ^ 2 + B.ε ^ (7 / 8 : ℝ) * ‖u‖ ^ 2) ∧
    (∀ x : ℝ³, B.dist t x ≤ 2 * B.r₁ → ‖fderiv ℝ (GPFilament.fieldDivergence (B.Y · t)) x‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ B.c * |derivWithin (B.θ x) (Icc 0 B.T) t| ≤ B.ε ^ (7 / 8 : ℝ) ∧ ‖GPFilament.backgroundDefect B.T B.V B.Y B.θ x t‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ ‖fderiv ℝ (B.θ · t) x‖ ≤ B.ε ^ (7 / 8 : ℝ) ∧ B.c * ‖derivWithin (B.Y x) (Icc 0 B.T) t‖ ≤ B.ε ^ (7 / 8 : ℝ)) ∧
    (∀ x : ℝ³, B.r₁ ≤ B.dist t x → B.dist t x ≤ 4 * B.r₁ → (∀ u : ℝ³, |GPFilament.driftRate B.c B.T B.V B.Y B.θ x t u| ≤ B.ε ^ (3 / 4 : ℝ) * ‖u‖) ∧ |GPFilament.mixedRate B.c B.T B.V B.Y B.θ x t| ≤ B.ε ^ (3 / 4 : ℝ) ∧ |GPFilament.potentialRate B.c B.T B.V B.Y B.θ x t| ≤ B.ε ^ (3 / 4 : ℝ) ∧ ‖fderiv ℝ (GPFilament.densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ B.ε ^ (3 / 4 : ℝ)) ∧
    (∀ s : ℝ, ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁), B.r₁ ≤ ‖y‖ → |GPFilament.modulusSlope (B.V · t) (B.point t s y) (B.tangent t s)| ≤ B.ε ^ (3 / 4 : ℝ)) ∧
    (∀ x : ℝ³, B.r₁ ≤ B.dist t x → ∀ u : ℝ³, |GPFilament.driftRate B.c B.T B.V B.Y B.θ x t u| ≤ K * ‖u‖) ∧
    (∀ x : ℝ³, B.r₁ ≤ B.dist t x → |GPFilament.densityMotion B.T B.V B.Y B.θ x t - GPFilament.fieldDivergence (B.Y · t) x| ≤ K) ∧
    (∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ 3) ∧ ∫ x, g x ^ 3 ≤ K ∧ ∀ x, B.r₁ ≤ B.dist t x → |GPFilament.mixedRate B.c B.T B.V B.Y B.θ x t| ≤ g x + K * B.c ∧ ‖fderiv ℝ (GPFilament.densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ g x + K * B.c) ∧
    (∃ g : ℝ³ → ℝ, (∀ x, 0 ≤ g x) ∧ Measurable g ∧ Integrable (fun x ↦ g x ^ (3 / 2 : ℝ)) ∧ ∫ x, g x ^ (3 / 2 : ℝ) ≤ K ∧ ∀ x, B.r₁ ≤ B.dist t x → |GPFilament.potentialRate B.c B.T B.V B.Y B.θ x t| ≤ g x + K * B.c ^ 2) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- L9 (`linear-eq-complementderivative`): the coefficient derivative of the form is bounded by the auxiliary norm, without a logarithm, for every field. -/
theorem form_derivative {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) : ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {t : ℝ},
    GPFilament.IsRateBackground w K B t → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h →
      |GPFilament.formRate B.c B.T B.V B.Y B.θ t h| ≤ C * B.auxEnergy t w h :=
  GPFilament.form_derivative hw K

/-- L10, first part (in place of (8.69)): the pairing of a field with a source in the tube. In the core the source has the size `k|a(s)|`; outside it the phase and the amplitude of the source
have the sizes `p(r)|a(s)|` and `q(r)|a(s)|`. The derivative of the field along the filament enters only through the outer part of the tube. The constant `C` does not depend on `d`. -/
theorem tube_pairing {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) : ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ D, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {t : ℝ},
    GPFilament.IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h → ∀ {G : ℝ → ℝ² → ℂ} {a p q : ℝ → ℝ} {k : ℝ}, 0 ≤ k →
      ContinuousOn (fun z : ℝ × ℝ² ↦ G z.1 z.2) (univ ×ˢ Metric.closedBall 0 B.R) → Continuous a → ContinuousOn p (Icc 1 B.R) → ContinuousOn q (Icc 1 B.R) →
      (∀ r ∈ Icc 1 B.R, 0 ≤ p r ∧ 0 ≤ q r) → (∀ s y, ‖y‖ ≤ 2 * B.r₁ → ‖G s y‖ ≤ k * |a s|) →
      (∀ s y, 2 * B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R → |⟪Complex.I * B.V (B.point t s y) t, G s y⟫_ℝ| ≤ p ‖y‖ * |a s| ∧ |⟪B.V (B.point t s y) t, G s y⟫_ℝ| ≤ q ‖y‖ * |a s|) →
        |B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in Metric.ball (0 : ℝ²) B.R, ⟪G s y, h (B.point t s y)⟫_ℝ| ≤
          √(B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, a s ^ 2) * √(B.transverseEnergy t w h + B.farForm t h) *
            (D * k * √|Real.log B.ε| + C * √(∫ r in (1 : ℝ)..B.R, q r ^ 2 * r)
              + C * d ^ (-(1 / 3) : ℝ) * ((∫ r in (1 : ℝ)..B.R, p r * √(1 + Real.log (B.R / r)) * r) + √(∫ r in (1 : ℝ)..B.R, p r ^ 2 * r ^ 3))) :=
  GPFilament.tube_pairing hw K

/-- L10, first part (compare (8.67)): the linearised operator, with the derivative along the motion, on the derivative of `V` along a smooth vector field `ξ`. The transport drops out. -/
theorem jacobi_identity {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y ξ : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (hV : ContDiffOn ℝ ∞ (Function.uncurry V) (univ ×ˢ Icc 0 T))
    (hξ : ContDiffOn ℝ ∞ (Function.uncurry ξ) (univ ×ˢ Icc 0 T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let h : ℝ³ → ℝ → ℂ := fun x t ↦ fderiv ℝ (V · t) x (ξ x t)
    GPFilament.movingOperator c (V · t) (Y · t) (θ · t) (h · t) x - Complex.I * c * GPFilament.movingDeriv T Y θ h x t =
      -(fderiv ℝ (GPFilament.rescaledResidual c T V · t) x (ξ x t) + Complex.I * c * fderiv ℝ (V · t) x (derivWithin (ξ x) (Icc 0 T) t) + fderiv ℝ (V · t) x ((Δ (ξ · t)) x)
        + 2 * ∑ i : Fin 3, fderiv ℝ (fun x ↦ fderiv ℝ (V · t) x) x (EuclideanSpace.single i 1) (fderiv ℝ (ξ · t) x (EuclideanSpace.single i 1))) :=
  GPFilament.jacobi_identity hT hV hξ x ht

/-- L10: the size of the phase of a source in the tube. -/
theorem phaseSize (R : ℝ) (p : ℝ → ℝ) : GPFilament.TubePairing.phaseSize R p =
    (∫ r in (1 : ℝ)..R, p r * √(1 + Real.log (R / r)) * r) + √(∫ r in (1 : ℝ)..R, p r ^ 2 * r ^ 3) := rfl

/-- L10: the size of the amplitude of a source in the tube. -/
theorem amplitudeSize (R : ℝ) (q : ℝ → ℝ) : GPFilament.TubePairing.amplitudeSize R q = √(∫ r in (1 : ℝ)..R, q r ^ 2 * r) := rfl

/-- L10: the sizes of the phase and of the amplitude of a source are monotone, homogeneous and subadditive. -/
theorem pairing_size_calculus {R : ℝ} (hR : 1 ≤ R) {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc 1 R)) (hq : ContinuousOn q (Icc 1 R)) (hp₀ : ∀ r ∈ Icc 1 R, 0 ≤ p r) (hq₀ : ∀ r ∈ Icc 1 R, 0 ≤ q r) :
    ((∀ r ∈ Icc 1 R, p r ≤ q r) → GPFilament.TubePairing.phaseSize R p ≤ GPFilament.TubePairing.phaseSize R q ∧ GPFilament.TubePairing.amplitudeSize R p ≤ GPFilament.TubePairing.amplitudeSize R q) ∧
    (∀ c ≥ 0, GPFilament.TubePairing.phaseSize R (fun r ↦ c * p r) = c * GPFilament.TubePairing.phaseSize R p ∧ GPFilament.TubePairing.amplitudeSize R (fun r ↦ c * p r) = c * GPFilament.TubePairing.amplitudeSize R p) ∧
    GPFilament.TubePairing.phaseSize R (fun r ↦ p r + q r) ≤ GPFilament.TubePairing.phaseSize R p + GPFilament.TubePairing.phaseSize R q ∧ GPFilament.TubePairing.amplitudeSize R (fun r ↦ p r + q r) ≤ GPFilament.TubePairing.amplitudeSize R p + GPFilament.TubePairing.amplitudeSize R q :=
  GPFilament.pairing_size_calculus hR hp hq hp₀ hq₀

/-- L10: the sizes that occur in the estimates for the lifts. The radius is `R = 4d/ε`. -/
theorem pairing_envelopes : ∃ C, ∀ {R : ℝ}, 1 ≤ R →
    GPFilament.TubePairing.phaseSize R (fun r ↦ r⁻¹) ≤ C * R ∧ GPFilament.TubePairing.phaseSize R (fun r ↦ 1 + Real.log (R / r)) ≤ C * R ^ 2 ∧ GPFilament.TubePairing.phaseSize R (fun r ↦ r⁻¹ ^ 3) ≤ C * √(1 + Real.log R) ∧
    GPFilament.TubePairing.amplitudeSize R (fun r ↦ r⁻¹) ≤ √(Real.log R) ∧ GPFilament.TubePairing.amplitudeSize R (fun r ↦ 1 + Real.log (R / r)) ≤ C * R ∧ GPFilament.TubePairing.amplitudeSize R (fun r ↦ r⁻¹ ^ 3) ≤ C ∧
    ∀ P : ℕ, GPFilament.TubePairing.phaseSize R (fun r ↦ r⁻¹ ^ 2 * (1 + Real.log r) ^ P) ≤ C * (1 + Real.log R) ^ (P + 2) ∧
      GPFilament.TubePairing.amplitudeSize R (fun r ↦ r⁻¹ * (1 + Real.log r) ^ P) ≤ C * (1 + Real.log R) ^ (P + 1) :=
  GPFilament.pairing_envelopes

/-- The logarithm `L(εr) = 1 + |log (εr)|` of the paper, in terms of `R = 4d/ε`. -/
theorem physical_log_le {ε d r : ℝ} (hε : 0 < ε) (hd : 0 < d) (hr : 1 ≤ r) (hrR : r ≤ 4 * d / ε) :
    1 + |Real.log (ε * r)| ≤ (1 + |Real.log (4 * d)|) * (1 + Real.log (4 * d / ε / r)) :=
  GPFilament.physical_log_le hε hd hr hrR

/-- A7: the residual in the tube after a new outer wave `a` of size `A`, with the amplitude `b = ½ (H₂ + √2 ε a_τ)`. The source `H₁ + iH₂` is removed. The new
residual has two leading terms, given by the gradient and the time derivative of `a` on the curve; the rest has the size `ε² A`. The time is `t = c τ`. -/
theorem wave_residual {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ d > 0, ∀ k : ℕ, ∃ (k' p : ℕ) (C : ℝ), ∀ {ε c R T G A A' : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ Ξ : ℝ × (ℝ × P) → ℝ² → ℂ}
      {U : P → ℝ³ → ℝ → ℂ} {a H₁ H₂ : P → ℝ³ → ℝ → ℝ}, c = ε * |Real.log ε| / √2 → 0 < T → ε ≤ 1 / 2 → ε * R ≤ d → |Real.log ε| ≤ G →
      GPFilament.IsStageScale G ε R (Icc 0 T ×ˢ K) → C * G ^ p * ε ≤ 1 → 0 ≤ A → A ≤ 1 → 0 ≤ A' → A' ≤ 1 → ε ^ 2 * A' ≤ A →
      GPFilament.IsTubeFamily L (k' + 3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), GPFilament.IsBoundedFamily k' M (Icc 0 T ×ˢ K) fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      GPFilament.IsSmallBackground w k' G ε (Icc 0 T ×ˢ K) R κ Ξ →
      let X : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ GPFilament.tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
      let S : Set (ℝ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ K)
      let b : P → ℝ³ → ℝ → ℝ := fun q ↦ outerAmplitude ε (c * T) (H₂ q) (a q)
      (∀ q ∈ K, ContDiffOn ℝ ∞ (Function.uncurry (U q)) (univ ×ˢ Icc 0 (c * T)) ∧ ContDiffOn ℝ ∞ (Function.uncurry (H₂ q)) (univ ×ˢ Icc 0 (c * T))) →
      (∀ v ∈ S, ∀ y ∈ Metric.ball 0 R, U v.2.2 (X v y) (c * v.2.1) = Complex.exp (κ v y) * GPFilament.innerFactor w (Ξ v) y) →
      ContDiffOn ℝ ∞ (Function.uncurry fun x (u : ℝ × P) ↦ a u.2 x (c * u.1)) (univ ×ˢ (Icc 0 T ×ˢ K)) →
      (∀ n ≤ k' + 3, ∀ v ∈ S, ∀ y ∈ Metric.ball 0 R,
        ‖iteratedFDerivWithin ℝ n (Function.uncurry fun x (u : ℝ × P) ↦ a u.2 x (c * u.1)) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2)‖ ≤ A) →
      GPFilament.IsSymbol k' (ε ^ 4 * A' * G) 2 S (Metric.ball 0 R) (fun v y ↦ H₂ v.2.2 (X v y) (c * v.2.1)) →
      (∀ v ∈ S, ∀ y, ‖y‖ < 6 → H₂ v.2.2 (X v y) (c * v.2.1) = 0) →
      (∀ v ∈ S, ∀ y ∈ Metric.ball 0 R, let x := X v y; let t := c * v.2.1; let q := v.2.2;
        -fastDeriv ε (c * T) (fastDeriv ε (c * T) (a q)) x t + (Δ (a q · t)) x =
          fastDeriv ε (c * T) (H₂ q) x t / (√2 * ε) + ⟪phaseGradient (U q · t) x, gradient (H₂ q · t) x⟫_ℝ - H₁ q x t / ε ^ 2) →
      GPFilament.IsFieldSymbol w k (C * G ^ p * ε ^ 2 * A) (-1) 0 S R fun v y ↦ let x := X v y; let t := c * v.2.1; let q := v.2.2; let W := GLSolvability.vortex w
        GPFilament.gpResidual ε (c * T) (outerCorrection (U q) (a q) (b q)) x t / Complex.exp (κ v y + GPFilament.logPart w (Ξ v) y + Complex.I * a q x t - b q x t)
          - (GPFilament.gpResidual ε (c * T) (U q) x t - Complex.I * U q x t * (H₁ q x t + Complex.I * H₂ q x t)) / Complex.exp (κ v y + GPFilament.logPart w (Ξ v) y)
          - (2 * Complex.I * ε * ∑ j : Fin 2, (⟪gradient (a q · t) (γ v.1 v.2), ![e₁ v.1 v.2, e₂ v.1 v.2] j⟫_ℝ : ℝ) * fderiv ℝ W y (EuclideanSpace.single j 1)
            + Complex.I * W y * (Complex.I * (√2 * ε * fastDeriv ε (c * T) (a q) (γ v.1 v.2) t * (1 - w ‖y‖ ^ 2) : ℝ))) :=
  GPFilament.wave_residual hL hm M hw

/-- A5 (Lemma 6.3), second part: the source of the outer wave in the tube. The real part `H₁` of the residual has the size `B₁` and the order `a`, the imaginary part
`H₂` the size `B₂` and the order `b`. The derivatives are those in the point and in all parameters. The time is `t = c τ`, with `c = 1` for slow data. -/
theorem source_transfer {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ d > 0, ∀ (k : ℕ) (a b : ℝ), (k : ℝ) ≤ a → (k : ℝ) + 2 ≤ b → ∃ (k' p : ℕ) (C : ℝ), ∀ {ε c R T G B₁ B₂ : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
      {κ Ξ : ℝ × (ℝ × P) → ℝ² → ℂ} {U : P → ℝ³ → ℝ → ℂ} {H₁ H₂ : P → ℝ³ → ℝ → ℝ}, c = 1 ∨ c = ε * |Real.log ε| / √2 → 0 < T → ε ≤ 1 / 2 → ε * R ≤ d → |Real.log ε| ≤ G →
      GPFilament.IsStageScale G ε R (Icc 0 T ×ˢ K) → GPFilament.IsTubeFamily L (k' + 3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), GPFilament.IsBoundedFamily k' M (Icc 0 T ×ˢ K) fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      GPFilament.IsSmallBackground w k' G ε (Icc 0 T ×ˢ K) R κ Ξ →
      let X : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ GPFilament.tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
      let S : Set (ℝ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ K)
      (∀ v ∈ S, ∀ y ∈ Metric.ball 0 R, U v.2.2 (X v y) (c * v.2.1) = Complex.exp (κ v y) * GPFilament.innerFactor w (Ξ v) y) →
      GPFilament.IsSymbol k' B₁ a S {y | 5 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ H₁ v.2.2 (X v y) (c * v.2.1)) →
      GPFilament.IsSymbol k' B₂ b S {y | 5 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ H₂ v.2.2 (X v y) (c * v.2.1)) →
      let F : ℝ³ → ℝ × P → ℝ := fun x u ↦ fastDeriv ε (c * T) (H₂ u.2) x (c * u.1) / (√2 * ε)
        + ⟪phaseGradient (U u.2 · (c * u.1)) x, gradient (H₂ u.2 · (c * u.1)) x⟫_ℝ - H₁ u.2 x (c * u.1) / ε ^ 2
      ∀ v ∈ S, ∀ y : ℝ², 5 < ‖y‖ → ‖y‖ < R → ContDiffWithinAt ℝ ∞ (Function.uncurry F) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2) ∧
        ∀ n ≤ k, ‖iteratedFDerivWithin ℝ n (Function.uncurry F) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2)‖ ≤
          C * G ^ p * (B₁ * ε ^ (-a - 2) + B₂ * ε ^ (-b) * (1 + |Real.log ε| / c)) :=
  GPFilament.source_transfer hL hm M hw

/-- All derivatives through order `m`, in space and time, are at most `B` on the slab. -/
theorem HasSlabBound (T : ℝ) (m : ℕ) (B : ℝ) (f : ℝ³ → ℝ → ℝ) : GPFilament.HasSlabBound T m B f ↔
    0 ≤ B ∧ ∀ k ≤ m, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry f) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ B := Iff.rfl

/-- The derivative in the direction `j` of the space. -/
theorem slabDeriv (f : ℝ³ → ℝ → ℝ) (j : Fin 3) (x : ℝ³) (t : ℝ) : GPFilament.slabDeriv f j x t =
    fderiv ℝ (f · t) x (EuclideanSpace.single j 1) := rfl

/-- The derivative in time within the slab. -/
theorem slabRate (T : ℝ) (f : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.slabRate T f x t =
    derivWithin (f x) (Icc 0 T) t := rfl

/-- The real part of the residual outside the tube, after the wave `a`, `b` and the change `Φ` of the phase of the curve. -/
theorem farReal (ε T : ℝ) (V : ℝ³ → ℝ → ℝ³) (α β a b Φ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.farReal ε T V α β a b Φ x t =
    -2 * ε ^ 2 * ⟪gradient (β · t) x, gradient (a · t) x⟫_ℝ - √2 * ε ^ 3 * ⟪V x t + gradient (α · t) x, gradient (GPFilament.slabRate T a · t) x⟫_ℝ
    - 2 * ε ^ 2 * ⟪gradient (a · t) x, gradient (b · t) x⟫_ℝ - 2 * ε ^ 2 * ⟪gradient (β · t) x + gradient (b · t) x, gradient (Φ · t) x⟫_ℝ := rfl

/-- The imaginary part of the residual outside the tube, after the wave and the change of the curve. -/
theorem farImag (ε T : ℝ) (V : ℝ³ → ℝ → ℝ³) (α β a b Φ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.farImag ε T V α β a b Φ x t =
    -2 * (Real.exp (-2 * β x t) - 1) * b x t + ε ^ 2 * (Δ (b · t)) x - 2 * ε ^ 2 * ⟪gradient (β · t) x, gradient (b · t) x⟫_ℝ
    + 2 * ε ^ 2 * ⟪V x t + gradient (α · t) x, gradient (a · t) x⟫_ℝ + ε ^ 2 * (‖gradient (a · t) x‖ ^ 2 - ‖gradient (b · t) x‖ ^ 2)
    - Real.exp (-2 * β x t) * (1 - Real.exp (-2 * b x t) - 2 * b x t)
    + √2 * ε * GPFilament.slabRate T Φ x t + 2 * ε ^ 2 * ⟪V x t + gradient (α · t) x + gradient (a · t) x, gradient (Φ · t) x⟫_ℝ + ε ^ 2 * ‖gradient (Φ · t) x‖ ^ 2 := rfl

/-- The source of the next wave outside the tube. -/
theorem farSource (ε T : ℝ) (V : ℝ³ → ℝ → ℝ³) (α β a b Φ : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : GPFilament.farSource ε T V α β a b Φ x t =
    GPFilament.slabRate T (GPFilament.farImag ε T V α β a b Φ) x t / (√2 * ε)
    + ⟪V x t + gradient (α · t) x + gradient (a · t) x + gradient (Φ · t) x, gradient (GPFilament.farImag ε T V α β a b Φ · t) x⟫_ℝ - GPFilament.farReal ε T V α β a b Φ x t / ε ^ 2 := rfl

/-- A7, the far field (Lemma 6.4): outside the tube the source of the next wave is the sum of a part with cubic decay of the size `ε A`, of the leading part `D` of the second time derivative of
the phase of the curve, and of a square integrable part of the size `ε² A`. The imaginary part of the residual is square integrable, of the size `ε² A`. -/
theorem far_source (m : ℕ) : ∃ (p : ℕ) (C : ℝ), ∀ {ε T G A B β₀ : ℝ} {V : ℝ³ → ℝ → ℝ³} {α β a b Φ D R : ℝ³ → ℝ → ℝ},
    0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → ε * G ≤ 1 → 0 ≤ A → A ≤ ε → B ≤ ε ^ 2 * G → B ≤ A * G → β₀ ≤ ε ^ 2 * G → β₀ * B ≤ ε ^ 3 * A * G →
      ContDiffOn ℝ ∞ (Function.uncurry V) (univ ×ˢ Icc 0 T) → (∀ f ∈ ({α, β, a, b, Φ, R} : Set (ℝ³ → ℝ → ℝ)), ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) →
      (∀ j, GPFilament.HasCubicDecay T (m + 4) G fun x t ↦ V x t j) → (∀ j, GPFilament.HasSlabBound T (m + 4) (ε * G) (GPFilament.slabDeriv α j)) → GPFilament.HasSlabBound T (m + 4) β₀ β →
      (∀ j, GPFilament.HasSlabBound T (m + 4) A (GPFilament.slabDeriv a j) ∧ GPFilament.HasSobolevBound T (m + 4) A (GPFilament.slabDeriv a j)) →
      GPFilament.HasSlabBound T (m + 4) A (GPFilament.slabRate T a) → GPFilament.HasSobolevBound T (m + 4) A (GPFilament.slabRate T a) →
      GPFilament.HasSlabBound T (m + 4) B b → GPFilament.HasSobolevBound T (m + 4) B b →
      GPFilament.HasSlabBound T (m + 4) (ε * A * G) (GPFilament.slabRate T b) → GPFilament.HasSobolevBound T (m + 4) (ε * A * G) (GPFilament.slabRate T b) →
      (∀ j, GPFilament.HasCubicDecay T (m + 4) (A * G) (GPFilament.slabDeriv Φ j)) →
      (∀ k ≤ m + 4, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.slabRate T Φ)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ ε * A * G * (1 + ‖x‖ ^ 2)⁻¹) →
      (∀ x, ∀ t ∈ Icc 0 T, GPFilament.slabRate T (GPFilament.slabRate T Φ) x t = D x t + R x t) → GPFilament.HasCubicDecay T m (ε * A * G) R →
        GPFilament.HasSlabBound T (m + 1) (C * G ^ p * (ε ^ 2 * A)) (GPFilament.farImag ε T V α β a b Φ) ∧ GPFilament.HasSobolevBound T (m + 1) (C * G ^ p * (ε ^ 2 * A)) (GPFilament.farImag ε T V α β a b Φ) ∧
        ∃ F₁ F₂ : ℝ³ → ℝ → ℝ, ContDiffOn ℝ ∞ (Function.uncurry F₁) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (Function.uncurry F₂) (univ ×ˢ Icc 0 T) ∧
          (∀ x, ∀ t ∈ Icc 0 T, GPFilament.farSource ε T V α β a b Φ x t = F₁ x t + D x t + F₂ x t) ∧
          GPFilament.HasCubicDecay T m (C * G ^ p * (ε * A)) F₁ ∧ GPFilament.HasSobolevBound T m (C * G ^ p * (ε ^ 2 * A)) F₂ :=
  GPFilament.far_source m

/-- L10: the derivative along the motion of a field `i V φ`, in phase and amplitude. -/
theorem movingDeriv_phase {T : ℝ} (hT : 0 < T) {V φ : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (hx : V x t ≠ 0)
    (hV : DifferentiableAt ℝ (V · t) x) (hV' : DifferentiableWithinAt ℝ (V x) (Icc 0 T) t) (hφ : DifferentiableAt ℝ (φ · t) x) (hφ' : DifferentiableWithinAt ℝ (φ x) (Icc 0 T) t) :
    GPFilament.movingDeriv T Y θ (fun x t ↦ Complex.I * V x t * φ x t) x t = Complex.I * V x t * (derivWithin (φ x) (Icc 0 T) t + fderiv ℝ (φ · t) x (Y x t)
      + (((GPFilament.densityMotion T V Y θ x t / 2 : ℝ) : ℂ) + Complex.I * GPFilament.phaseMotion T V Y θ x t) * φ x t) :=
  GPFilament.movingDeriv_phase hT ht hx hV hV' hφ hφ'

/-- L10: the derivative along the motion of a product with a real coefficient. -/
theorem movingDeriv_coefficient {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ} {a : ℝ³ → ℝ → ℝ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hf : DifferentiableAt ℝ (f · t) x) (hf' : DifferentiableWithinAt ℝ (f x) (Icc 0 T) t) (ha : DifferentiableAt ℝ (a · t) x) (ha' : DifferentiableWithinAt ℝ (a x) (Icc 0 T) t) :
    GPFilament.movingDeriv T Y θ (fun x t ↦ (a x t : ℂ) * f x t) x t = (a x t : ℂ) * GPFilament.movingDeriv T Y θ f x t + (GPFilament.scalarMotion T Y a x t : ℂ) * f x t :=
  GPFilament.movingDeriv_coefficient hT ht hf hf' ha ha'

/-- L10: the operator of the form and a real coefficient. Only the derivative of the coefficient occurs, against a flux. -/
theorem operator_commutator {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : GPFilament.IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T)
    {a : ℝ³ → ℝ} (ha : GPFilament.IsBoundedSmooth a) {f u : ℝ³ → ℂ} (hf : GPFilament.IsSobolevSmooth f) (hu : GPFilament.IsSobolevSmooth u) :
    let g : ℝ³ → ℝ := fun x ↦ ⟪GPFilament.movingOperator c (V · t) (Y · t) (θ · t) (fun x ↦ (a x : ℂ) * f x) x - (a x : ℂ) * GPFilament.movingOperator c (V · t) (Y · t) (θ · t) f x, u x⟫_ℝ
    let q : ℝ³ → ℝ := fun x ↦ ∑ i : Fin 3, fderiv ℝ a x (EuclideanSpace.single i 1) * (⟪f x, fderiv ℝ u x (EuclideanSpace.single i 1)⟫_ℝ
      - ⟪fderiv ℝ f x (EuclideanSpace.single i 1), u x⟫_ℝ + c * Y x t i * ⟪Complex.I * f x, u x⟫_ℝ)
    Integrable g ∧ Integrable q ∧ ∫ x, g x = ∫ x, q x :=
  GPFilament.operator_commutator hT H ht ha hf hu

/-- L10: the flux in phase and amplitude. Only the covariant derivatives occur. -/
theorem flux_phase {c : ℝ} {V φ ψ : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} {x : ℝ³} (hx : V x ≠ 0) (hV : DifferentiableAt ℝ V x) (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) (v : ℝ³) :
    let f : ℝ³ → ℂ := fun x ↦ Complex.I * V x * φ x
    let u : ℝ³ → ℂ := fun x ↦ Complex.I * V x * ψ x
    ⟪f x, fderiv ℝ u x v⟫_ℝ - ⟪fderiv ℝ f x v, u x⟫_ℝ + c * ⟪Y x, v⟫_ℝ * ⟪Complex.I * f x, u x⟫_ℝ =
      ‖V x‖ ^ 2 * (⟪φ x, fderiv ℝ ψ x v⟫_ℝ - ⟪fderiv ℝ φ x v, ψ x⟫_ℝ - GPFilament.phaseDrift c V Y x v * ⟪Complex.I * φ x, ψ x⟫_ℝ) :=
  GPFilament.flux_phase hx hV hφ hψ v

/-- L10: the coefficient derivative of the form, polarised, on a smooth path `h` and a fixed field `u`. -/
theorem formRate_polar {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : GPFilament.IsMovingData T V Y θ) {h : ℝ³ → ℝ → ℂ} (hh : GPFilament.IsSlabSobolev T h)
    {t : ℝ} (ht : t ∈ Icc 0 T) {u : ℝ³ → ℂ} (hu : GPFilament.IsSobolevSmooth u) :
    let 𝔥 : ℝ³ → ℝ → ℂ := fun x t ↦ GPFilament.movingOperator c (V · t) (Y · t) (θ · t) (h · t) x
    GPFilament.IsSlabSobolev T 𝔥 ∧ (GPFilament.formRate c T V Y θ t (fun x ↦ h x t + u x) - GPFilament.formRate c T V Y θ t (h · t) - GPFilament.formRate c T V Y θ t u) / 2 =
      (∫ x, ⟪GPFilament.movingDeriv T Y θ 𝔥 x t, u x⟫_ℝ) - GPFilament.movingForm c (V · t) (Y · t) (θ · t) (GPFilament.movingDeriv T Y θ h · t) u :=
  GPFilament.formRate_polar hT H hh ht hu

/-- A7 (Lemma 6.4): the source near the curve and the source far from it together, and the wave with this source. A source of the size `ε A`, with a square integrable part of the size `ε² A`,
gives a phase `a` of the size `ε^(1/2) A`, up to powers of `G`, and the amplitude `b = ½ (H + √2 ε a_τ)`. -/
theorem next_wave {η : ℝ³ → ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) (ϱ : ℝ) (m : ℕ) : ∃ (m' p : ℕ) (C : ℝ),
    ∀ {ε T G A h h' : ℝ} {χ F F₁ F₂ H H' : ℝ³ → ℝ → ℝ} {c : Fin 3 → ℝ → ℝ}, 0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → ε * (1 + T) ≤ G → Real.log (2 + T) ≤ G → 0 ≤ A → 0 ≤ h → 0 ≤ h' →
      (∀ f ∈ ({χ, F, F₁, F₂, H, H'} : Set (ℝ³ → ℝ → ℝ)), ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) → (∀ j, ContDiffOn ℝ ∞ (c j) (Icc 0 T)) →
      GPFilament.HasSlabBound T m' G χ → (∀ x, ∀ t ∈ Icc 0 T, (x, t) ∈ tsupport (Function.uncurry χ) → ‖x‖ ≤ ϱ) →
      (∀ k ≤ m', ∀ x, ∀ t ∈ Icc 0 T, (x, t) ∈ tsupport (Function.uncurry χ) → ‖iteratedFDerivWithin ℝ k (Function.uncurry F) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ ε * A ∧
        ‖iteratedFDerivWithin ℝ k (Function.uncurry H) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ h ∧ ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.slabRate T H)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ h') →
      (∀ x, ∀ t ∈ Icc 0 T, χ x t ≠ 1 → F x t = F₁ x t + (∑ j, c j t * fderiv ℝ (GPFilament.newtonPotential η) x (EuclideanSpace.single j 1)) + F₂ x t ∧ H x t = H' x t) →
      GPFilament.HasCubicDecay T m' (ε * A) F₁ → (∀ j, ∀ b ≤ m', ∀ t ∈ Icc 0 T, |iteratedDerivWithin b (c j) (Icc 0 T) t| ≤ ε * A) → GPFilament.HasSobolevBound T m' (ε ^ 2 * A) F₂ →
      GPFilament.HasSlabBound T m' h H' → GPFilament.HasSobolevBound T m' h H' → GPFilament.HasSlabBound T m' h' (GPFilament.slabRate T H') → GPFilament.HasSobolevBound T m' h' (GPFilament.slabRate T H') →
        let a : ℝ³ → ℝ → ℝ := GPFilament.kirchhoff F
        let b : ℝ³ → ℝ → ℝ := fun x t ↦ (H x t + √2 * ε * GPFilament.slabRate T a x t) / 2
        ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (Function.uncurry b) (univ ×ˢ Icc 0 T) ∧ (∀ x, a x 0 = 0 ∧ GPFilament.slabRate T a x 0 = 0) ∧
        (∀ x, ∀ t ∈ Icc 0 T, -GPFilament.slabRate T (GPFilament.slabRate T a) x t + (Δ (a · t)) x = F x t) ∧
        GPFilament.HasSlabBound T m (C * G ^ p * (√ε * A)) a ∧
        (∀ j, GPFilament.HasSlabBound T m (C * G ^ p * (√ε * A)) (GPFilament.slabDeriv a j) ∧ GPFilament.HasSobolevBound T m (C * G ^ p * (√ε * A)) (GPFilament.slabDeriv a j)) ∧
        GPFilament.HasSlabBound T m (C * G ^ p * (√ε * A)) (GPFilament.slabRate T a) ∧ GPFilament.HasSobolevBound T m (C * G ^ p * (√ε * A)) (GPFilament.slabRate T a) ∧
        GPFilament.HasSlabBound T m (C * G ^ p * (h + ε * (√ε * A))) b ∧ GPFilament.HasSobolevBound T m (C * G ^ p * (h + ε * (√ε * A))) b ∧
        GPFilament.HasSlabBound T m (C * G ^ p * (h' + ε * (√ε * A))) (GPFilament.slabRate T b) ∧ GPFilament.HasSobolevBound T m (C * G ^ p * (h' + ε * (√ε * A))) (GPFilament.slabRate T b) :=
  GPFilament.next_wave hη hs ϱ m

/-- The change of the phase of the closed curve `c` under the displacement `g`, as a real function. -/
theorem phaseIncrement (L : ℝ) (c g : ℝ → ℝ³) (x : ℝ³) : GPFilament.phaseIncrement L c g x =
    ∫ σ in (0 : ℝ)..1, GPFilament.loopPhaseRate L (fun s ↦ c s + σ • g s) g x := rfl

/-- The phases of two curves differ by the factor `exp (i Φ)`, if no curve between them meets the point. -/
theorem loopPhase_increment {L : ℝ} (hL : 0 < L) {c g : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) (hcp : Function.Periodic c L) (hgp : Function.Periodic g L) {x : ℝ³}
    (hx : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s, x ≠ c s + σ • g s) :
    GPFilament.loopPhase L (fun s ↦ c s + g s) x = GPFilament.loopPhase L c x * Complex.exp (Complex.I * (GPFilament.phaseIncrement L c g x : ℂ)) :=
  GPFilament.loopPhase_increment hL hc hg hcp hgp hx

/-- A7, the far field (Lemma 6.4): the gradient of the phase of the curve has cubic decay. Under a displacement `g` of the size `A` the gradient of the change of the phase has cubic decay with
the size `A`, its time derivative has quadratic decay with the size `ε A`, and the second time derivative is a sum of three fixed dipoles, with coefficients of the size `ε A`, and of a part with cubic
decay. -/
theorem far_phase : ∃ η : ℝ³ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ {L ϱ ϱ' : ℝ}, 0 < L → 0 < ϱ → 0 < ϱ' → ∀ (M : ℕ → ℝ) (m : ℕ), ∃ (p : ℕ) (C : ℝ),
    ∀ {ε T G A : ℝ} {γ g : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ}, 0 < ε → 0 < T → 1 ≤ G → 0 ≤ A → ε * G ≤ 1 → A * G ≤ 1 →
      (∀ t ∈ Icc 0 T, Function.Periodic (γ · t) L ∧ Function.Periodic (g · t) L) → GPFilament.IsBoundedFamily (m + 6) M (Icc 0 T) γ → GPFilament.IsBoundedFamily (m + 6) (fun _ ↦ A * G) (Icc 0 T) g →
      GPFilament.IsBoundedFamily (m + 6) (fun _ ↦ ε * G) (Icc 0 T) (fun s ↦ derivWithin (γ s) (Icc 0 T)) → GPFilament.IsBoundedFamily (m + 6) (fun _ ↦ ε * A * G) (Icc 0 T) (fun s ↦ derivWithin (g s) (Icc 0 T)) →
      ContDiffOn ℝ ∞ (Function.uncurry ζ) (univ ×ˢ Icc 0 T) →
      (∀ k ≤ m + 6, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry ζ) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ G ∧
        ‖iteratedFDerivWithin ℝ k (Function.uncurry fun x ↦ derivWithin (ζ x) (Icc 0 T)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ ε * G) →
      (∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ∀ σ ∈ Icc (0 : ℝ) 1, ϱ ≤ ‖x - (γ s t + σ • g s t)‖) → (∀ x, ∀ t ∈ Icc 0 T, ϱ' ≤ ‖x‖ → ζ x t = 1) →
        let V : ℝ³ → ℝ → ℝ³ := fun x t ↦ ζ x t • GPFilament.loopBiotSavart L (γ · t) x
        let Φ : ℝ³ → ℝ → ℝ := fun x t ↦ ζ x t * GPFilament.phaseIncrement L (γ · t) (g · t) x
        ContDiffOn ℝ ∞ (Function.uncurry V) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (Function.uncurry Φ) (univ ×ˢ Icc 0 T) ∧
        (∀ j, GPFilament.HasCubicDecay T (m + 4) (C * G ^ p) fun x t ↦ V x t j) ∧
        (∀ j : Fin 3, GPFilament.HasCubicDecay T (m + 4) (C * G ^ p * A) fun x t ↦ fderiv ℝ (Φ · t) x (EuclideanSpace.single j 1)) ∧
        (∀ k ≤ m + 4, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry fun x ↦ derivWithin (Φ x) (Icc 0 T)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ C * G ^ p * (ε * A) * (1 + ‖x‖ ^ 2)⁻¹) ∧
        ∃ (c : Fin 3 → ℝ → ℝ) (R : ℝ³ → ℝ → ℝ), (∀ j, ContDiffOn ℝ ∞ (c j) (Icc 0 T)) ∧ ContDiffOn ℝ ∞ (Function.uncurry R) (univ ×ˢ Icc 0 T) ∧
          (∀ j, ∀ b ≤ m + 1, ∀ t ∈ Icc 0 T, |iteratedDerivWithin b (c j) (Icc 0 T) t| ≤ C * G ^ p * (ε * A)) ∧
          (∀ x, ∀ t ∈ Icc 0 T, derivWithin (derivWithin (Φ x) (Icc 0 T)) (Icc 0 T) t = (∑ j, c j t * fderiv ℝ (GPFilament.newtonPotential η) x (EuclideanSpace.single j 1)) + R x t) ∧
          GPFilament.HasCubicDecay T m (C * G ^ p * (ε * A)) R :=
  GPFilament.far_phase

/-- A4: for a family of slow curves `u` and a family of forcings `f` with bounded derivatives in the fast time `μ t`, the curve equation linearised at `u` has a family of
solutions `g` with `g = 0` at time zero. It is smooth in all variables; `g` and `∂_t g` have derivatives in the fast time and in the parameters of the size of `f`. The
constants depend neither on `δ` nor on `μ`. -/
theorem curve_increment {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)} {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾)
    {b : ℝ → GPFilament.Background} (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r > 0, ∃ δ₀ > 0, ∀ m : ℕ, ∃ m' : ℕ, ∀ N : ℝ, ∃ C : ℝ, ∀ {δ 𝔠 μ A : ℝ} {K : Set P} {u f : ℝ → ℝ × P → ℝ² × ℝ},
      0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → 1 ≤ μ → 0 ≤ A → Convex ℝ K → UniqueDiffOn ℝ K →
      (∀ h ∈ ({u, f} : Set (ℝ → ℝ × P → ℝ² × ℝ)), ∀ v ∈ Icc 0 T ×ˢ K, Function.Periodic (h · v) L ∧ ∀ s, (h s v).2 = (h 0 v).2) →
      (∀ q ∈ K, GPFilament.IsBoundedFamily 60 (fun _ ↦ r) (Icc 0 T) fun s t ↦ u s (t, q)) → GPFilament.IsBoundedFamily m' (fun _ ↦ N) (Icc 0 T ×ˢ K) u →
      GPFilament.IsBoundedFamily m' (fun _ ↦ A) (Icc 0 (μ * T) ×ˢ K) (fun s v ↦ f s (v.1 / μ, v.2)) →
      ∃ g : ℝ → ℝ × P → ℝ² × ℝ, ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ (Icc 0 T ×ˢ K)) ∧
        (∀ v ∈ Icc 0 T ×ˢ K, Function.Periodic (g · v) L ∧ ∀ s, (g s v).2 = (g 0 v).2) ∧ (∀ s, ∀ q ∈ K, g s (0, q) = 0) ∧
        (∀ v ∈ Icc 0 T ×ˢ K, ∀ s, derivWithin (fun t ↦ g s (t, v.2)) (Icc 0 T) v.1 =
          fderiv ℝ 𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (fun s ↦ (u s v).1) (u 0 v).2 s, GPFilament.backgroundJet (b v.1) δ 𝔠 s))
            (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (fun s ↦ (g s v).1) (g 0 v).2 s, 0)) (s : AddCircle L) + f s v) ∧
        GPFilament.IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 (μ * T) ×ˢ K) (fun s v ↦ g s (v.1 / μ, v.2)) ∧
        GPFilament.IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 (μ * T) ×ˢ K) (fun s v ↦ derivWithin (fun t ↦ g s (t, v.2)) (Icc 0 T) (v.1 / μ)) :=
  GPFilament.curve_increment hT h𝔾 hb

/-- The imaginary part of the residual of the pure phase of a moving curve: `H₂ = ε² (|log ε| φ_t + |∇φ|²)`. -/
theorem slowImag (L T ε : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : GPFilament.slowImag L T ε γ x t =
    ε ^ 2 * (|Real.log ε| * GPFilament.loopPhaseRate L (γ · t) (fun s ↦ derivWithin (γ s) (Icc 0 T) t) x + ‖GPFilament.loopBiotSavart L (γ · t) x‖ ^ 2) := rfl

/-- The source of the first wave outside the tube, where the real part `H₁` of the residual vanishes. -/
theorem slowSource (L T ε : ℝ) (γ : ℝ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : GPFilament.slowSource L T ε γ x t =
    fastDeriv ε T (GPFilament.slowImag L T ε γ) x t / (√2 * ε) + ⟪GPFilament.loopBiotSavart L (γ · t) x, gradient (GPFilament.slowImag L T ε γ · t) x⟫_ℝ := rfl

/-- A5 (Lemma 6.3): the residual of the phase of a moving curve, away from the curve. -/
theorem slow_exterior_residual {L T ε : ℝ} (hL : 0 < L) (hT : 0 < T) {γ : ℝ → ℝ → ℝ³} (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Function.Periodic (γ · t) L) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (hx : ∀ s, x ≠ γ s t) :
    GPFilament.gpResidual ε T (fun x t ↦ GPFilament.loopPhase L (γ · t) x) x t = Complex.I * GPFilament.loopPhase L (γ · t) x * (Complex.I * (GPFilament.slowImag L T ε γ x t : ℂ)) :=
  GPFilament.slow_exterior_residual hL hT hγ hp ht hx

/-- A5 (Lemma 6.3): the slow source outside the tube, in the fast time `τ = t / c`, `c = ε |log ε| / √2`. The imaginary part of the residual is bounded and square integrable, of the
size `ε²`, and its derivative in the fast time has the size `ε³`. The source of the wave is a sum of three fixed dipoles and of a part with cubic decay, both of the size `ε²`. -/
theorem slow_exterior_source : ∃ η : ℝ³ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ {L ϱ ϱ' : ℝ}, 0 < L → 0 < ϱ → 0 < ϱ' → ∀ (M : ℕ → ℝ) (m : ℕ), ∃ (p : ℕ) (C : ℝ),
    ∀ {ε T G : ℝ} {γ : ℝ → ℝ → ℝ³} {ζ : ℝ³ → ℝ → ℝ}, 0 < ε → ε ≤ 1 / 2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G →
      (∀ t ∈ Icc 0 T, Function.Periodic (γ · t) L) → GPFilament.IsBoundedFamily (m + 8) M (Icc 0 T) γ → ContDiffOn ℝ ∞ (Function.uncurry ζ) (univ ×ˢ Icc 0 T) →
      (∀ k ≤ m + 8, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (Function.uncurry ζ) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ M k) →
      (∀ x, ∀ t ∈ Icc 0 T, ζ x t ≠ 0 → ∀ s, ϱ ≤ ‖x - γ s t‖) → (∀ x, ∀ t ∈ Icc 0 T, ϱ' ≤ ‖x‖ → ζ x t = 1) →
        let c : ℝ := ε * |Real.log ε| / √2
        let H : ℝ³ → ℝ → ℝ := fun x τ ↦ ζ x (c * τ) * GPFilament.slowImag L T ε γ x (c * τ)
        ContDiffOn ℝ ∞ (Function.uncurry H) (univ ×ˢ Icc 0 (T / c)) ∧
        GPFilament.HasSlabBound (T / c) m (C * G ^ p * ε ^ 2) H ∧ GPFilament.HasSobolevBound (T / c) m (C * G ^ p * ε ^ 2) H ∧
        GPFilament.HasSlabBound (T / c) m (C * G ^ p * ε ^ 3) (GPFilament.slabRate (T / c) H) ∧ GPFilament.HasSobolevBound (T / c) m (C * G ^ p * ε ^ 3) (GPFilament.slabRate (T / c) H) ∧
        ∃ (d : Fin 3 → ℝ → ℝ) (F₁ : ℝ³ → ℝ → ℝ), (∀ j, ContDiffOn ℝ ∞ (d j) (Icc 0 (T / c))) ∧ ContDiffOn ℝ ∞ (Function.uncurry F₁) (univ ×ˢ Icc 0 (T / c)) ∧
          (∀ j, ∀ b ≤ m, ∀ τ ∈ Icc 0 (T / c), |iteratedDerivWithin b (d j) (Icc 0 (T / c)) τ| ≤ C * G ^ p * ε ^ 2) ∧ GPFilament.HasCubicDecay (T / c) m (C * G ^ p * ε ^ 2) F₁ ∧
          ∀ x, ∀ τ ∈ Icc 0 (T / c), ζ x (c * τ) * GPFilament.slowSource L T ε γ x (c * τ) = (∑ j, d j τ * fderiv ℝ (GPFilament.newtonPotential η) x (EuclideanSpace.single j 1)) + F₁ x τ :=
  GPFilament.slow_exterior_source

/-- The part of the velocity in the chart that a normal field `Y` along the curve `Γ` produces: the reduced constant-speed lift of `Y` (paper, the map `𝒱` of section 6.7). -/
theorem chartForcing (L lam : ℝ) (b : GPFilament.Background) (Γ Y : ℝ → ℝ³) (s : ℝ) : GPFilament.chartForcing L lam b Γ Y s =
    (!₂[⟪GPFilament.constantSpeedLift L lam Γ Y s, b.e₁ s⟫_ℝ, ⟪GPFilament.constantSpeedLift L lam Γ Y s, b.e₂ s⟫_ℝ],
        GPFilament.circleMean L fun σ ↦ ⟪GPFilament.constantSpeedLift L lam Γ Y σ, deriv b.c σ⟫_ℝ) := rfl

/-- A family of backgrounds with bounds for the jets and for the curve itself. -/
theorem isBackgroundFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L R 𝔞 δ 𝔠 : ℝ) (n : ℕ) (N : ℝ) (K : Set P) (b : P → GPFilament.Background) :
    GPFilament.IsBackgroundFamily L R 𝔞 δ 𝔠 n N K b ↔ (∀ v ∈ K, (b v).IsSmooth L 𝔞 ∧ (b v).IsBounded L R δ 𝔠) ∧
      GPFilament.IsBoundedFamily n (fun _ ↦ N) K (fun s v ↦ GPFilament.backgroundJet (b v) δ 𝔠 s) ∧ GPFilament.IsBoundedFamily n (fun _ ↦ N) K (fun s v ↦ (b v).c s) :=
  ⟨fun ⟨h₀, h₁, h₂⟩ ↦ ⟨h₀, h₁, h₂⟩, fun ⟨h₀, h₁, h₂⟩ ↦ ⟨h₀, h₁, h₂⟩⟩

/-- A family of states `(f, β)`: periodic, with constant last component, and less than `r` in the first three derivatives. -/
theorem isGraphFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L r : ℝ) (K : Set P) (u : ℝ → P → ℝ² × ℝ) : GPFilament.IsGraphFamily L r K u ↔
    (∀ v ∈ K, Function.Periodic (u · v) L ∧ (∀ s, (u s v).2 = (u 0 v).2) ∧ ∀ s, ∀ i ≤ 3, ‖iteratedDeriv i (u · v) s‖ < r) := Iff.rfl

/-- The tangential components `g` and the speeds `lam` that belong to a family of states. -/
theorem isChartFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L ρ₁ : ℝ) (K : Set P) (b : P → GPFilament.Background) (u : ℝ → P → ℝ² × ℝ) (g : ℝ → P → ℝ) (lam : P → ℝ) : GPFilament.IsChartFamily L ρ₁ K b u g lam ↔
    (∀ v ∈ K, (b v).IsChart L ρ₁ (fun s ↦ (u s v).1) (u 0 v).2 (g · v) (lam v)) := Iff.rfl

/-- The curve, the two vectors of its periodic frame and its speed. -/
theorem chartGeometry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (L : ℝ) (b : P → GPFilament.Background) (u : ℝ → P → ℝ² × ℝ) (g : ℝ → P → ℝ) (lam : P → ℝ) (s : ℝ) (v : P) : GPFilament.chartGeometry L b u g lam s v =
    (let F := (b v).loopFrame L (lam v) (fun s ↦ (u s v).1) (g · v)
     ((b v).graph (fun s ↦ (u s v).1) (g · v) s, (F.1 s, F.2 s), lam v)) := rfl

/-- A7: the exact motion of the curve under a forcing in the chart. If the state moves with the reduced field and the forcing that belongs to the normal field `Y`, then the
curve moves with the constant-speed lift of the corrected velocity and `Y`. -/
theorem forced_graph_motion {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → GPFilament.Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Y : ℝ → ℝ → ℝ³}, 0 < T →
      GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.IsGraphPath L T r ρ₁ b f β g lam →
      let γ : ℝ → ℝ → ℝ³ := fun s t ↦ (b t).graph (f · t) (g · t) s
      (∀ t ∈ Icc 0 T, GPFilament.IsSmoothPeriodic L (Y · t) ∧ ∀ s, ⟪deriv (γ · t) s, Y s t⟫_ℝ = 0) →
      (∀ t ∈ Icc 0 T, GPFilament.toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)) =
        𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (f · t) (β t) s, GPFilament.backgroundJet (b t) δ 𝔠 s)) + GPFilament.toCircle L (GPFilament.chartForcing L (lam t) (b t) (γ · t) (Y · t))) →
      GPFilament.IsConstantSpeedFamily L T γ ∧ ∀ t ∈ Icc 0 T, ∀ s,
        derivWithin (γ s) (Icc 0 T) t = GPFilament.constantSpeedLift L (lam t) (γ · t) (fun s ↦ GPFilament.loopVelocity L δ 𝔠 (lam t) (γ · t) s + Y s t) s :=
  GPFilament.forced_graph_motion h𝔾

/-- A7: the curves, frames and speeds of a family of small states. They have the bounds of the states, also for a rate `κ ∂_e` in a direction `e` of the parameters, and an
increment `h` of the states of size `η` changes them and their rates by at most `C η`. -/
theorem chart_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∃ m > 0, ∀ (k : ℕ) (N : ℝ), ∃ C : ℝ, ∀ {δ 𝔠 : ℝ} {K : Set P} {b : P → GPFilament.Background} {u : ℝ → P → ℝ² × ℝ}, δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ →
      Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsBackgroundFamily L R 𝔞 δ 𝔠 (k + 1) N K b → GPFilament.IsGraphFamily L r K u → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ N) K u →
      let HasRate : ℝ → P → Prop := fun κ e ↦ GPFilament.IsBoundedFamily (k + 1) (fun _ ↦ N) K (fun s v ↦ κ • fderivWithin ℝ (fun v ↦ (GPFilament.backgroundJet (b v) δ 𝔠 s, (b v).c s)) K v e) ∧
        GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ N) K (fun s v ↦ κ • fderivWithin ℝ (u s) K v e)
      ∃ (g : ℝ → P → ℝ) (lam : P → ℝ), GPFilament.IsChartFamily L ρ₁ K b u g lam ∧
        GPFilament.IsTubeFamily L k (fun _ ↦ C) m K lam (fun s v ↦ (GPFilament.chartGeometry L b u g lam s v).1) (fun s v ↦ (GPFilament.chartGeometry L b u g lam s v).2.1.1)
          (fun s v ↦ (GPFilament.chartGeometry L b u g lam s v).2.1.2) ∧
        GPFilament.IsBoundedFamily k (fun _ ↦ C) K (GPFilament.chartGeometry L b u g lam) ∧
        (∀ κ e, HasRate κ e → GPFilament.IsBoundedFamily k (fun _ ↦ C) K fun s v ↦ κ • fderivWithin ℝ (GPFilament.chartGeometry L b u g lam s) K v e) ∧
        ∀ {η : ℝ} {h : ℝ → P → ℝ² × ℝ} {g' : ℝ → P → ℝ} {lam' : P → ℝ}, 0 ≤ η → η ≤ 1 → GPFilament.IsGraphFamily L r K (u + h) → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ η) K h →
          GPFilament.IsChartFamily L ρ₁ K b (u + h) g' lam' →
          let D : ℝ → P → ℝ³ × (ℝ³ × ℝ³) × ℝ := GPFilament.chartGeometry L b (u + h) g' lam' - GPFilament.chartGeometry L b u g lam
          GPFilament.IsBoundedFamily k (fun _ ↦ C * η) K D ∧
          ∀ κ e, HasRate κ e → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ η) K (fun s v ↦ κ • fderivWithin ℝ (h s) K v e) →
            GPFilament.IsBoundedFamily k (fun _ ↦ C * η) K fun s v ↦ κ • fderivWithin ℝ (D s) K v e :=
  GPFilament.chart_family h𝔾

/-- A7, the far field (Lemma 6.4): the exact residual outside the tube after a new wave `a`, `b` and a displacement `g` of the curve. Before the step the field is the phase of the curve `γ`
times `exp (iα - β)`, with the residual `H₁ + i H₂`; the wave removes this residual, and `GPFilament.farReal`, `GPFilament.farImag` remain. The functions depend on the fast time `τ = t / c`. -/
theorem far_residual {L T ε : ℝ} (hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) (hε₁ : ε < 1) {γ g : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (Function.uncurry γ) (univ ×ˢ Icc 0 T)) (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (univ ×ˢ Icc 0 T))
    (hp : ∀ τ ∈ Icc 0 T, Function.Periodic (γ · τ) L ∧ Function.Periodic (g · τ) L) {α β a H₁ H₂ : ℝ³ → ℝ → ℝ}
    (hs : ∀ f ∈ ({α, β, a, H₂} : Set (ℝ³ → ℝ → ℝ)), ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) :
    let c : ℝ := ε * |Real.log ε| / √2
    let b : ℝ³ → ℝ → ℝ := fun x τ ↦ (H₂ x τ + √2 * ε * GPFilament.slabRate T a x τ) / 2
    let V : ℝ³ → ℝ → ℝ³ := fun x τ ↦ GPFilament.loopBiotSavart L (γ · τ) x
    let Φ : ℝ³ → ℝ → ℝ := fun x τ ↦ GPFilament.phaseIncrement L (γ · τ) (g · τ) x
    let U : ℝ³ → ℝ → ℂ := fun x t ↦ GPFilament.loopPhase L (γ · (t / c)) x * Complex.exp (Complex.I * α x (t / c) - β x (t / c))
    let U' : ℝ³ → ℝ → ℂ := fun x t ↦ GPFilament.loopPhase L (fun s ↦ γ s (t / c) + g s (t / c)) x *
      Complex.exp (Complex.I * (α x (t / c) + a x (t / c) : ℝ) - (β x (t / c) + b x (t / c) : ℝ))
    ∀ x, ∀ τ ∈ Icc 0 T, (∀ σ ∈ Icc (0 : ℝ) 1, ∀ s, x ≠ γ s τ + σ • g s τ) →
      GPFilament.gpResidual ε (c * T) U x (c * τ) = Complex.I * U x (c * τ) * (H₁ x τ + Complex.I * H₂ x τ) →
      -GPFilament.slabRate T (GPFilament.slabRate T a) x τ + (Δ (a · τ)) x =
        GPFilament.slabRate T H₂ x τ / (√2 * ε) + ⟪V x τ + gradient (α · τ) x, gradient (H₂ · τ) x⟫_ℝ - H₁ x τ / ε ^ 2 →
      GPFilament.gpResidual ε (c * T) U' x (c * τ) = Complex.I * U' x (c * τ) * (GPFilament.farReal ε T V α β a b Φ x τ + Complex.I * GPFilament.farImag ε T V α β a b Φ x τ) :=
  GPFilament.far_residual hL hT hε hε₁ hγ hg hp hs

/-- A7: the exact motion of the curve when the equation in the chart has the forcing of a normal field `Y` and a further term `F`, whose last component is constant along the
curve. The velocity is the constant-speed lift of the corrected velocity and `Y`, plus the variation of the curve with the components `F`. -/
theorem perturbed_graph_motion {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ {T 𝔞 δ 𝔠 : ℝ} {b : ℝ → GPFilament.Background} {f : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {Y : ℝ → ℝ → ℝ³} {F : ℝ → ℝ → ℝ² × ℝ}, 0 < T →
      GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b → GPFilament.IsGraphPath L T r ρ₁ b f β g lam →
      let γ : ℝ → ℝ → ℝ³ := fun s t ↦ (b t).graph (f · t) (g · t) s
      (∀ t ∈ Icc 0 T, GPFilament.IsSmoothPeriodic L (Y · t) ∧ ∀ s, ⟪deriv (γ · t) s, Y s t⟫_ℝ = 0) →
      (∀ t ∈ Icc 0 T, GPFilament.IsSmoothPeriodic L (F · t) ∧ ∀ s, (F s t).2 = (F 0 t).2) →
      (∀ t ∈ Icc 0 T, GPFilament.toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T) t, derivWithin β (Icc 0 T) t)) =
        𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (f · t) (β t) s, GPFilament.backgroundJet (b t) δ 𝔠 s)) + GPFilament.toCircle L (GPFilament.chartForcing L (lam t) (b t) (γ · t) (Y · t)) + GPFilament.toCircle L (F · t)) →
      GPFilament.IsConstantSpeedFamily L T γ ∧ ∃ θ : ℝ → ℝ → ℝ, ∀ t ∈ Icc 0 T,
        (b t).IsChartVariation L (f · t) (g · t) (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) ∧ ∀ s,
        derivWithin (γ s) (Icc 0 T) t = GPFilament.constantSpeedLift L (lam t) (γ · t) (fun s ↦ GPFilament.loopVelocity L δ 𝔠 (lam t) (γ · t) s + Y s t) s +
          (b t).variation (fun s ↦ (F s t).1) (θ · t) s :=
  GPFilament.perturbed_graph_motion h𝔾

/-- A7: the variations of a family of curves with given components `F`. They have the size of `F`, and an increment `h` of the states of size `η` changes them by at most `C η`
times this size. -/
theorem chart_variation_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N : ℝ), ∃ C : ℝ, ∀ {δ 𝔠 η a : ℝ} {K : Set P} {b : P → GPFilament.Background} {u h F : ℝ → P → ℝ² × ℝ} {g g' θ θ' : ℝ → P → ℝ} {lam lam' : P → ℝ},
      δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ → 0 ≤ η → η ≤ 1 → 0 ≤ a → Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsBackgroundFamily L R 𝔞 δ 𝔠 (k + 1) N K b →
      GPFilament.IsGraphFamily L r K u → GPFilament.IsGraphFamily L r K (u + h) → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ N) K u → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ η) K h →
      GPFilament.IsChartFamily L ρ₁ K b u g lam → GPFilament.IsChartFamily L ρ₁ K b (u + h) g' lam' →
      (∀ v ∈ K, Function.Periodic (F · v) L ∧ ∀ s, (F s v).2 = (F 0 v).2) → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ a) K F →
      (∀ v ∈ K, (b v).IsChartVariation L (fun s ↦ (u s v).1) (g · v) (fun s ↦ (F s v).1) (F 0 v).2 (θ · v)) →
      (∀ v ∈ K, (b v).IsChartVariation L (fun s ↦ ((u + h) s v).1) (g' · v) (fun s ↦ (F s v).1) (F 0 v).2 (θ' · v)) →
      let W : (ℝ → P → ℝ) → ℝ → P → ℝ³ := fun θ s v ↦ (b v).variation (fun s ↦ (F s v).1) (θ · v) s
      GPFilament.IsBoundedFamily k (fun _ ↦ C * a) K (W θ) ∧ GPFilament.IsBoundedFamily k (fun _ ↦ C * a * η) K (W θ' - W θ) :=
  GPFilament.chart_variation_family h𝔾

/-- A7: a cutoff around a family of curves, as a smooth function of the point and the parameters. In the tube it is the cutoff of radius `ρ` in the normal plane. Each derivative
costs a factor `1/ρ`; with `ρ` of the size `ε` it is a cutoff at the core, with a fixed `ρ` a cutoff in space. -/
theorem tube_cutoff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ k : ℕ, ∃ C : ℝ, ∀ {ρ : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}, 0 < ρ → ρ ≤ d → Convex ℝ K → UniqueDiffOn ℝ K →
      GPFilament.IsTubeFamily L (k + 3) M m K lam γ e₁ e₂ → ∃ ζ : ℝ³ → P → ℝ, ContDiffOn ℝ ∞ (Function.uncurry ζ) (univ ×ˢ K) ∧
        (∀ v ∈ K, ∀ s, ∀ z : ℝ², ‖z‖ < d → ζ (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) v = GPFilament.matchingCutoff ρ z) ∧
        (∀ v ∈ K, ∀ x, ζ x v ∈ Icc (0 : ℝ) 1 ∧ ((∀ s, ρ ≤ ‖x - γ s v‖) → ζ x v = 0) ∧ ∀ s, ‖x - γ s v‖ ≤ 7 / 8 * ρ → ζ x v = 1) ∧
        ∀ n ≤ k, ∀ x, ∀ v ∈ K, ‖iteratedFDerivWithin ℝ n (Function.uncurry ζ) (univ ×ˢ K) (x, v)‖ ≤ C * (ρ ^ n)⁻¹ :=
  GPFilament.tube_cutoff hL hm M

/-- The residual divided by `i U`, with a cutoff `χ` that removes the zeros of `U`. Its real part is `H₁`, its imaginary part `H₂`. -/
theorem cutResidual (ε T : ℝ) (χ : ℝ³ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : GPFilament.cutResidual ε T χ U x t =
    ((1 - χ x t : ℝ) : ℂ) * (GPFilament.gpResidual ε T U x t / (Complex.I * U x t)) := rfl

/-- The source of the wave for the field `U` (paper, `higherouterwavesource`). -/
theorem cutSource (ε T : ℝ) (χ : ℝ³ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : GPFilament.cutSource ε T χ U x t =
    (let H₂ : ℝ³ → ℝ → ℝ := fun x t ↦ (GPFilament.cutResidual ε T χ U x t).im
     fastDeriv ε T H₂ x t / (√2 * ε) + ⟪phaseGradient (U · t) x, gradient (H₂ · t) x⟫_ℝ - (GPFilament.cutResidual ε T χ U x t).re / ε ^ 2) := rfl

/-- A7: the source of the wave is one smooth function on the whole space if the cutoff is 1 near the zeros of the field. Without the cut part the residual is zero. -/
theorem cut_source_smooth {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) {χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ}
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ Icc 0 T)) (hχ : ContDiffOn ℝ ∞ (Function.uncurry χ) (univ ×ˢ Icc 0 T))
    (hz : ∀ x, ∀ t ∈ Icc 0 T, U x t = 0 → ∀ᶠ p in 𝓝[univ ×ˢ Icc 0 T] (x, t), Function.uncurry χ p = 1) :
    ContDiffOn ℝ ∞ (Function.uncurry (GPFilament.cutResidual ε T χ U)) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (Function.uncurry (GPFilament.cutSource ε T χ U)) (univ ×ˢ Icc 0 T) ∧
      ∀ x, ∀ t ∈ Icc 0 T, GPFilament.gpResidual ε T U x t - Complex.I * U x t * (((GPFilament.cutResidual ε T χ U x t).re : ℂ) + Complex.I * ((GPFilament.cutResidual ε T χ U x t).im : ℂ)) =
        (χ x t : ℂ) * GPFilament.gpResidual ε T U x t :=
  GPFilament.cut_source_smooth hε hT hU hχ hz

/-- A7: the forcing of the curve by a phase `A`, for a family of small states. It has the size of the derivatives of `A`, and an increment `h` of the states of size `η` changes
it by at most `C η` times this size. -/
theorem forcing_increment {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N : ℝ), ∃ C : ℝ, ∀ {δ 𝔠 η a : ℝ} {K : Set P} {b : P → GPFilament.Background} {u h : ℝ → P → ℝ² × ℝ} {g g' : ℝ → P → ℝ} {lam lam' : P → ℝ}
      {A : ℝ³ → P → ℝ}, δ ∈ Icc (0 : ℝ) 1 → |𝔠| ≤ c₀ → 0 ≤ η → η ≤ 1 → 0 ≤ a → Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsBackgroundFamily L R 𝔞 δ 𝔠 (k + 1) N K b →
      GPFilament.IsGraphFamily L r K u → GPFilament.IsGraphFamily L r K (u + h) → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ N) K u → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ η) K h →
      GPFilament.IsChartFamily L ρ₁ K b u g lam → GPFilament.IsChartFamily L ρ₁ K b (u + h) g' lam' → ContDiffOn ℝ ∞ (Function.uncurry A) (univ ×ˢ K) →
      (∀ n, 1 ≤ n → n ≤ k + 2 → ∀ p ∈ univ ×ˢ K, ‖iteratedFDerivWithin ℝ n (Function.uncurry A) (univ ×ˢ K) p‖ ≤ a) →
      let 𝒱 : (ℝ → P → ℝ² × ℝ) → (ℝ → P → ℝ) → (P → ℝ) → ℝ → P → ℝ² × ℝ := fun u g lam s v ↦
        let Γ := (b v).graph (fun s ↦ (u s v).1) (g · v)
        GPFilament.chartForcing L (lam v) (b v) Γ (fun s ↦ gradient (A · v) (Γ s) - ⟪gradient (A · v) (Γ s), ((lam v)⁻¹ • deriv Γ s)⟫_ℝ • ((lam v)⁻¹ • deriv Γ s)) s
      GPFilament.IsBoundedFamily k (fun _ ↦ C * a) K (𝒱 u g lam) ∧ GPFilament.IsBoundedFamily k (fun _ ↦ C * a * η) K (𝒱 (u + h) g' lam' - 𝒱 u g lam) :=
  GPFilament.forcing_increment h𝔾

/-- A7: the change of the time variable: bounds in a slow time `t` give bounds in the fast time `τ = t / c`, `c ≤ 1`, and the derivative in `τ` gains the factor `c`. -/
theorem slab_rescale {T c B : ℝ} {m : ℕ} {f : ℝ³ → ℝ → ℝ} (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1) (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hB : ∀ k ≤ m + 1, ‖iteratedFDerivWithin ℝ k (Function.uncurry f) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ B) :
    let g : ℝ³ → ℝ → ℝ := fun x τ ↦ f x (c * τ)
    ∀ k ≤ m, ‖iteratedFDerivWithin ℝ k (Function.uncurry g) (univ ×ˢ Icc 0 (T / c)) (x, t / c)‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.slabRate (T / c) g)) (univ ×ˢ Icc 0 (T / c)) (x, t / c)‖ ≤ c * B :=
  GPFilament.slab_rescale hT hc hc₁ hf ht hB

/-- A7: the source of the wave and the imaginary part of the residual in the tube, with the cutoff at the core. The residual, divided by `i U`, has a real part of the size `B₁` and the order `a` and
an imaginary part of the size `B₂` and the order `b`. The derivatives are those in the point and in all parameters. The time is `t = c τ`, with `c = 1` for slow data. -/
theorem cut_source_tube {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ d > 0, ∀ (k : ℕ) (a b : ℝ), (k : ℝ) ≤ a → (k : ℝ) + 2 ≤ b → ∃ (k' p : ℕ) (C : ℝ), ∀ {ε c R T G B₁ B₂ : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
      {κ Ξ : ℝ × (ℝ × P) → ℝ² → ℂ} {U : P → ℝ³ → ℝ → ℂ} {χ : P → ℝ³ → ℝ → ℝ}, c = 1 ∨ c = ε * |Real.log ε| / √2 → 0 < T → ε ≤ 1 / 2 → ε * R ≤ d → |Real.log ε| ≤ G →
      GPFilament.IsStageScale G ε R (Icc 0 T ×ˢ K) → GPFilament.IsTubeFamily L (k' + 3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), GPFilament.IsBoundedFamily k' M (Icc 0 T ×ˢ K) fun s v ↦ c⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      GPFilament.IsSmallBackground w k' G ε (Icc 0 T ×ˢ K) R κ Ξ →
      let X : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ GPFilament.tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
      let S : Set (ℝ × (ℝ × P)) := univ ×ˢ (Icc 0 T ×ˢ K)
      let E : ℝ × (ℝ × P) → ℝ² → ℂ := fun v y ↦ GPFilament.gpResidual ε (c * T) (U v.2.2) (X v y) (c * v.2.1) / (Complex.I * U v.2.2 (X v y) (c * v.2.1))
      (∀ v ∈ S, ∀ y ∈ Metric.ball 0 R, U v.2.2 (X v y) (c * v.2.1) = Complex.exp (κ v y) * GPFilament.innerFactor w (Ξ v) y ∧ χ v.2.2 (X v y) (c * v.2.1) = GPFilament.matchingCutoff 8 y) →
      GPFilament.IsSymbol k' B₁ a S {y | 5 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (E v y).re) → GPFilament.IsSymbol k' B₂ b S {y | 5 < ‖y‖ ∧ ‖y‖ < R} (fun v y ↦ (E v y).im) →
      let H : ℝ³ → ℝ × P → ℝ := fun x u ↦ (GPFilament.cutResidual ε (c * T) (χ u.2) (U u.2) x (c * u.1)).im
      let H' : ℝ³ → ℝ × P → ℝ := fun x u ↦ fderivWithin ℝ (H x) (Icc 0 T ×ˢ K) u (1, 0)
      let F : ℝ³ → ℝ × P → ℝ := fun x u ↦ GPFilament.cutSource ε (c * T) (χ u.2) (U u.2) x (c * u.1)
      ∀ v ∈ S, ∀ y ∈ Metric.ball (0 : ℝ²) R, let D : (ℝ³ → ℝ × P → ℝ) → ℕ → ℝ := fun f n ↦ ‖iteratedFDerivWithin ℝ n (Function.uncurry f) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2)‖
        (∀ f ∈ ({H, H', F} : Set (ℝ³ → ℝ × P → ℝ)), ContDiffWithinAt ℝ ∞ (Function.uncurry f) (univ ×ˢ (Icc 0 T ×ˢ K)) (X v y, v.2)) ∧
        ∀ n ≤ k, D H n ≤ C * G ^ p * (B₂ * ε ^ (-b)) ∧ D H' n ≤ C * G ^ p * (B₂ * ε ^ (-b)) ∧
          D F n ≤ C * G ^ p * (B₁ * ε ^ (-a - 2) + B₂ * ε ^ (-b) * (1 + |Real.log ε| / c)) :=
  GPFilament.cut_source_tube hL hm M hw

/-- A7: the wave of one step: `a` solves the wave equation with the source `F` and zero initial data, and `b = ½ (H + √2 ε a_τ)` is its amplitude. The phase has the size `A`, its derivatives also in
the square integrable norm; the amplitude has the size `B`, its derivative in time the size `B'`. -/
theorem isOuterWave (ε T : ℝ) (m : ℕ) (A B B' : ℝ) (F H a b : ℝ³ → ℝ → ℝ) :
    GPFilament.IsOuterWave ε T m A B B' F H a b ↔
      (ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ (Function.uncurry b) (univ ×ˢ Icc 0 T)) ∧
      (∀ x, a x 0 = 0 ∧ GPFilament.slabRate T a x 0 = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 T, -GPFilament.slabRate T (GPFilament.slabRate T a) x t + (Δ (a · t)) x = F x t) ∧
      (∀ x, ∀ t ∈ Icc 0 T, b x t = (H x t + √2 * ε * GPFilament.slabRate T a x t) / 2) ∧
      GPFilament.HasSlabBound T m A a ∧
      (∀ j, GPFilament.HasSlabBound T m A (GPFilament.slabDeriv a j) ∧ GPFilament.HasSobolevBound T m A (GPFilament.slabDeriv a j)) ∧
      (GPFilament.HasSlabBound T m A (GPFilament.slabRate T a) ∧ GPFilament.HasSobolevBound T m A (GPFilament.slabRate T a)) ∧
      (GPFilament.HasSlabBound T m B b ∧ GPFilament.HasSobolevBound T m B b) ∧
      (GPFilament.HasSlabBound T m B' (GPFilament.slabRate T b) ∧ GPFilament.HasSobolevBound T m B' (GPFilament.slabRate T b)) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- A7: the field `U` outside the tube of radius `r` around the curve `Γ`: the phase of the curve `γ` with the outer factor `exp (iα - β)`. The time of `U` and `Γ` is `t = c τ`, that of the other
functions is `τ`. The core cutoff `χ` vanishes there. -/
theorem isExteriorField (L T c r : ℝ) (Γ γ : ℝ → ℝ → ℝ³) (α β χ : ℝ³ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) : GPFilament.IsExteriorField L T c r Γ γ α β χ U ↔
    (∀ x, ∀ τ ∈ Icc 0 T, (∀ s, r ≤ ‖x - Γ s (c * τ)‖) → χ x (c * τ) = 0 ∧ U x (c * τ) = GPFilament.loopPhase L (γ · τ) x * Complex.exp (Complex.I * α x τ - β x τ)) := Iff.rfl

/-- A7: the residual `H₁ + iH₂` of the field outside the tube, and the wave `a` that removes it. -/
theorem isExteriorWave (L T ε r : ℝ) (Γ γ : ℝ → ℝ → ℝ³) (α β H₁ H₂ a : ℝ³ → ℝ → ℝ) : GPFilament.IsExteriorWave L T ε r Γ γ α β H₁ H₂ a ↔
    (let c : ℝ := ε * |Real.log ε| / √2
     let U : ℝ³ → ℝ → ℂ := fun x t ↦ GPFilament.loopPhase L (γ · (t / c)) x * Complex.exp (Complex.I * α x (t / c) - β x (t / c))
     ∀ x, ∀ τ ∈ Icc 0 T, (∀ s, r ≤ ‖x - Γ s (c * τ)‖) →
       GPFilament.gpResidual ε (c * T) U x (c * τ) = Complex.I * U x (c * τ) * (H₁ x τ + Complex.I * H₂ x τ) ∧
       -GPFilament.slabRate T (GPFilament.slabRate T a) x τ + (Δ (a · τ)) x =
         GPFilament.slabRate T H₂ x τ / (√2 * ε) + ⟪GPFilament.loopBiotSavart L (γ · τ) x + gradient (α · τ) x, gradient (H₂ · τ) x⟫_ℝ - H₁ x τ / ε ^ 2) := Iff.rfl

/-- A7 (Lemma 6.4), the outer half of one step: after the wave `a`, `b` of the size `A` and the displacement `g` of the curve, the source of the new field `U` gives the next wave, of the size
`ε^(1/2) A`. The bounds in the tube of radius `ϱ` are hypotheses; from the radius `3ϱ/4` on, the source comes from the exact residual. The curve `Γ` is slow; all curves of the construction stay near it. -/
theorem cycle_wave {L m₀ : ℝ} (hL : 0 < L) (hm : 0 < m₀) (M : ℕ → ℝ) : ∃ d > 0, ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ d → ∀ m : ℕ, ∃ (n p : ℕ) (C : ℝ),
    ∀ {ε T G A B β₀ : ℝ} {lam : ℝ → ℝ} {Γ f₁ f₂ γ g : ℝ → ℝ → ℝ³} {α β a b H₁ H₂ F₀ χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ},
      0 < ε → ε ≤ 1 / 2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G → C * G ^ p * ε ≤ 1 → ε * (1 + T) ≤ G → Real.log (2 + T) ≤ G →
      0 ≤ A → A ≤ ε → B ≤ ε ^ 2 * G → B ≤ A * G → 0 ≤ β₀ → β₀ ≤ ε ^ 2 * G → β₀ * B ≤ ε ^ 3 * A * G →
      let c : ℝ := ε * |Real.log ε| / √2
      GPFilament.IsTubeFamily L (n + 3) M m₀ (Icc 0 (c * T)) lam Γ f₁ f₂ → (∀ τ ∈ Icc 0 T, Function.Periodic (γ · τ) L ∧ Function.Periodic (g · τ) L) →
      (∀ s, ∀ τ ∈ Icc 0 T, ‖γ s τ - Γ s (c * τ)‖ ≤ ϱ / 32 ∧ ‖g s τ‖ ≤ ϱ / 32) → GPFilament.IsBoundedFamily n M (Icc 0 T) γ → GPFilament.IsBoundedFamily n (fun _ ↦ A * G) (Icc 0 T) g →
      GPFilament.IsBoundedFamily n (fun _ ↦ ε * G) (Icc 0 T) (fun s ↦ derivWithin (γ s) (Icc 0 T)) → GPFilament.IsBoundedFamily n (fun _ ↦ ε * A * G) (Icc 0 T) (fun s ↦ derivWithin (g s) (Icc 0 T)) →
      (∀ f ∈ ({α, β, H₂} : Set (ℝ³ → ℝ → ℝ)), ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) → (∀ j, GPFilament.HasSlabBound T n (ε * G) (GPFilament.slabDeriv α j)) → GPFilament.HasSlabBound T n β₀ β →
      GPFilament.IsOuterWave ε T n A B (ε * A * G) F₀ H₂ a b → GPFilament.IsExteriorWave L T ε (3 / 4 * ϱ) Γ γ α β H₁ H₂ a →
      ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ Icc 0 (c * T)) → ContDiffOn ℝ ∞ (Function.uncurry χ) (univ ×ˢ Icc 0 (c * T)) →
      (∀ x, ∀ t ∈ Icc 0 (c * T), U x t = 0 → ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 (c * T)] (x, t), Function.uncurry χ q = 1) →
      GPFilament.IsExteriorField L T c (2 / 3 * ϱ) Γ (γ + g) (α + a) (β + b) χ U →
      let H₁' : ℝ³ → ℝ → ℝ := fun x τ ↦ (GPFilament.cutResidual ε (c * T) χ U x (c * τ)).re
      let H₂' : ℝ³ → ℝ → ℝ := fun x τ ↦ (GPFilament.cutResidual ε (c * T) χ U x (c * τ)).im
      let F : ℝ³ → ℝ → ℝ := fun x τ ↦ GPFilament.cutSource ε (c * T) χ U x (c * τ)
      (∀ k ≤ n, ∀ x, ∀ τ ∈ Icc 0 T, (∃ s, ‖x - Γ s (c * τ)‖ ≤ ϱ) → ‖iteratedFDerivWithin ℝ k (Function.uncurry F) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε * A * G ∧
        ‖iteratedFDerivWithin ℝ k (Function.uncurry H₂') (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 2 * A * G ∧
        ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.slabRate T H₂')) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 2 * A * G) →
      let a' : ℝ³ → ℝ → ℝ := GPFilament.kirchhoff F
      let b' : ℝ³ → ℝ → ℝ := fun x τ ↦ (H₂' x τ + √2 * ε * GPFilament.slabRate T a' x τ) / 2
      GPFilament.IsOuterWave ε T m (C * G ^ p * (√ε * A)) (C * G ^ p * (ε * √ε * A)) (C * G ^ p * (ε * √ε * A)) F H₂' a' b' ∧
        ContDiffOn ℝ ∞ (Function.uncurry H₂') (univ ×ˢ Icc 0 T) ∧ GPFilament.IsExteriorWave L T ε (3 / 4 * ϱ) Γ (γ + g) (α + a) (β + b) H₁' H₂' a' :=
  GPFilament.cycle_wave hL hm M

/-- A6, A7: the first wave. Outside the tube the field is the phase of the slow curve `Γ`. The source has the size `ε²`, so the wave has the size `ε^(3/2)`. -/
theorem seed_wave {L m₀ : ℝ} (hL : 0 < L) (hm : 0 < m₀) (M : ℕ → ℝ) : ∃ d > 0, ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ d → ∀ m : ℕ, ∃ (n p : ℕ) (C : ℝ),
    ∀ {ε T G : ℝ} {lam : ℝ → ℝ} {Γ f₁ f₂ : ℝ → ℝ → ℝ³} {χ : ℝ³ → ℝ → ℝ} {U : ℝ³ → ℝ → ℂ},
      0 < ε → ε ≤ 1 / 2 → 0 < T → 1 ≤ G → |Real.log ε| ≤ G → ε * (1 + T) ≤ G → Real.log (2 + T) ≤ G →
      let c : ℝ := ε * |Real.log ε| / √2
      let γ : ℝ → ℝ → ℝ³ := fun s τ ↦ Γ s (c * τ)
      GPFilament.IsTubeFamily L (n + 3) M m₀ (Icc 0 (c * T)) lam Γ f₁ f₂ →
      ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ Icc 0 (c * T)) → ContDiffOn ℝ ∞ (Function.uncurry χ) (univ ×ˢ Icc 0 (c * T)) →
      (∀ x, ∀ t ∈ Icc 0 (c * T), U x t = 0 → ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 (c * T)] (x, t), Function.uncurry χ q = 1) →
      GPFilament.IsExteriorField L T c (2 / 3 * ϱ) Γ γ 0 0 χ U →
      let H₁ : ℝ³ → ℝ → ℝ := fun x τ ↦ (GPFilament.cutResidual ε (c * T) χ U x (c * τ)).re
      let H₂ : ℝ³ → ℝ → ℝ := fun x τ ↦ (GPFilament.cutResidual ε (c * T) χ U x (c * τ)).im
      let F : ℝ³ → ℝ → ℝ := fun x τ ↦ GPFilament.cutSource ε (c * T) χ U x (c * τ)
      (∀ k ≤ n, ∀ x, ∀ τ ∈ Icc 0 T, (∃ s, ‖x - γ s τ‖ ≤ ϱ) → ‖iteratedFDerivWithin ℝ k (Function.uncurry F) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 2 * G ∧
        ‖iteratedFDerivWithin ℝ k (Function.uncurry H₂) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 2 * G ∧ ‖iteratedFDerivWithin ℝ k (Function.uncurry (GPFilament.slabRate T H₂)) (univ ×ˢ Icc 0 T) (x, τ)‖ ≤ ε ^ 3 * G) →
      let a : ℝ³ → ℝ → ℝ := GPFilament.kirchhoff F
      let b : ℝ³ → ℝ → ℝ := fun x τ ↦ (H₂ x τ + √2 * ε * GPFilament.slabRate T a x τ) / 2
      GPFilament.IsOuterWave ε T m (C * G ^ p * (ε * √ε)) (C * G ^ p * ε ^ 2) (C * G ^ p * (ε ^ 2 * √ε)) F H₂ a b ∧
        ContDiffOn ℝ ∞ (Function.uncurry H₂) (univ ×ˢ Icc 0 T) ∧ GPFilament.IsExteriorWave L T ε (3 / 4 * ϱ) Γ γ 0 0 H₁ H₂ a :=
  GPFilament.seed_wave hL hm M

/-- A7, I8: the derivative of the relative phase in the time of the parameters, at a fixed point of the tube coordinates. It has the factor `a` of the velocity of the curve, and
it stays bounded at the axis up to a logarithm. -/
theorem phase_rate {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) : ∃ d > 0, ∀ N : ℕ, ∃ C : ℝ,
    ∀ {a T ρ₀ : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ}, 0 < a → 0 < T → 0 < ρ₀ → Convex ℝ K → UniqueDiffOn ℝ K →
      GPFilament.IsTubeFamily L (N + 6) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), GPFilament.IsBoundedFamily (N + 5) M (Icc 0 T ×ˢ K) fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      GPFilament.IsRelativePhase L ρ₀ (Icc 0 T ×ˢ K) γ e₁ e₂ Φ β → ContDiffOn ℝ ∞ (fun p : (ℝ × (ℝ × P)) × ℝ² ↦ Φ p.1.1 p.1.2 p.2) ((univ ×ˢ (Icc 0 T ×ˢ K)) ×ˢ {z | 0 < ‖z‖ ∧ ‖z‖ < ρ₀}) →
      GPFilament.IsTubeSymbol N C (min d ρ₀) 0 1 (Icc 0 T ×ˢ K) fun s v z ↦ a⁻¹ * fderivWithin ℝ (Φ s · z) (Icc 0 T ×ˢ K) v (1, 0) :=
  GPFilament.phase_rate hL hm M

/-- A7: a field on the whole space from a field `u` in the tube and a field `V` outside, which agree where both are defined. The field `u` is written in the variables of the core. -/
theorem tube_field {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ε r R : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {u : ℝ × P → ℝ² → E} {V : ℝ³ → P → E}, 0 < ε → 0 ≤ r → r < R → ε * R ≤ d → Convex ℝ K → UniqueDiffOn ℝ K →
      GPFilament.IsTubeFamily L 3 M m K lam γ e₁ e₂ → ContDiffOn ℝ ∞ (Function.uncurry u) ((univ ×ˢ K) ×ˢ Metric.ball 0 R) → (∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball 0 R, u (s + L, v) y = u (s, v) y) →
      ContDiffOn ℝ ∞ (Function.uncurry V) {p | p.2 ∈ K ∧ ∀ s, ε * r < ‖p.1 - γ s p.2‖} →
      (∀ s, ∀ v ∈ K, ∀ y : ℝ², r < ‖y‖ → ‖y‖ < R → V (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = u (s, v) y) →
      ∃ U : ℝ³ → P → E, ContDiffOn ℝ ∞ (Function.uncurry U) (univ ×ˢ K) ∧ (∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball 0 R, U (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = u (s, v) y) ∧
        ∀ v ∈ K, ∀ x, (∀ s, ε * r < ‖x - γ s v‖) → U x v = V x v :=
  GPFilament.tube_field hL hm M

/-- A7: the cutoff at the core. It depends only on the distance from the curve, is `GPFilament.matchingCutoff 8` in the variables of the core, and is 1 near every zero of a field that does not
vanish at the distance `6ε` or more from the curve. -/
theorem core_cutoff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ {ε R : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}, 0 < ε → 8 ≤ R → ε * R ≤ d → Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsTubeFamily L 3 M m K lam γ e₁ e₂ →
      ∃ χ : ℝ³ → P → ℝ, ContDiffOn ℝ ∞ (Function.uncurry χ) (univ ×ˢ K) ∧ (∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball 0 R, χ (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) v = GPFilament.matchingCutoff 8 y) ∧
        (∀ v ∈ K, ∀ x, (∀ s, 8 * ε ≤ ‖x - γ s v‖) → χ x v = 0) ∧
        ∀ U : ℝ³ → P → ℂ, (∀ v ∈ K, ∀ x, (∀ s, 6 * ε ≤ ‖x - γ s v‖) → U x v ≠ 0) → ∀ x, ∀ v ∈ K, U x v = 0 → ∀ᶠ p in 𝓝[univ ×ˢ K] (x, v), Function.uncurry χ p = 1 :=
  GPFilament.core_cutoff hL hm M

/-- A7: the residual in the tube after an outer factor `e^μ` and a further correction `Θ` of size `ε²`. The change is the planar operator of `Θ`, up to terms of size `ε²`. These depend on the
parameters with the same bounds, so along a path of curves of length `A` they change by `ε² A` only. -/
theorem dressed_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R : ℝ} {𝒯 : GPFilament.TubeCoefficients P} {κ Ξ μ Θ : ℝ × P → ℝ² → ℂ},
      GPFilament.IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → GPFilament.IsSmallOperator m' G ε K R 𝒯 → GPFilament.IsSmallBackground w m' G ε K R κ Ξ → ContDiffOn ℝ ∞ (Function.uncurry μ) ((univ ×ˢ K) ×ˢ Metric.ball 0 R) →
      GPFilament.IsSymbol m' (ε ^ 2 * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (fun v y ↦ (μ v y).re) → (∀ j, GPFilament.IsSymbol m' (ε ^ 2 * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (GPFilament.normalDeriv j μ)) →
      GPFilament.IsSymbol m' (ε * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (GPFilament.alongDeriv μ) → (∀ u, ‖u‖ ≤ 1 → GPFilament.IsSymbol m' (ε * G) 0 (univ ×ˢ K) (Metric.ball 0 R) (GPFilament.paramDeriv K u μ)) →
      GPFilament.IsFieldSymbol w m' (ε ^ 2 * G) 0 0 (univ ×ˢ K) R Θ →
      GPFilament.IsFieldSymbol w m (C * G ^ q * ε ^ 2) (-1) 0 (univ ×ˢ K) R (fun v y ↦
        GPFilament.stageResidual w 𝒯 K (fun v y ↦ κ v y + μ v y) (fun v y ↦ Ξ v y + Θ v y) v y - GPFilament.stageResidual w 𝒯 K κ Ξ v y - GLSolvability.linearizedOp w (Θ v) y) :=
  GPFilament.dressed_residual hw m

/-- A7: the change of a symbol along a parameter `σ ∈ [0, A]` has the factor `A`. -/
theorem symbol_increment (w : ℝ → ℝ) (m : ℕ) (a b : ℝ) : ∃ C : ℝ, ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {T A B R : ℝ} {h : ℝ × (ℝ × (P × ℝ)) → ℝ² → ℂ},
    0 < T → 0 < A → Convex ℝ K → UniqueDiffOn ℝ K → GPFilament.IsFieldSymbol w (m + 1) B a b (univ ×ˢ (Icc 0 T ×ˢ (K ×ˢ Icc 0 A))) R h →
      GPFilament.IsFieldSymbol w m (C * A * B) a b (univ ×ˢ (Icc 0 T ×ˢ K)) R (fun v y ↦ h (v.1, (v.2.1, (v.2.2, A))) y - h (v.1, (v.2.1, (v.2.2, 0))) y) :=
  GPFilament.symbol_increment w m a b

/-- A7: the part of the velocity in the chart that the gradient of a phase `A` produces along the curve `Γ`. -/
theorem phaseForcing (L lam : ℝ) (b : GPFilament.Background) (Γ : ℝ → ℝ³) (A : ℝ³ → ℝ) (s : ℝ) : GPFilament.phaseForcing L lam b Γ A s =
    GPFilament.chartForcing L lam b Γ (fun s ↦ gradient A (Γ s) - ⟪gradient A (Γ s), lam⁻¹ • deriv Γ s⟫_ℝ • (lam⁻¹ • deriv Γ s)) s := rfl

/-- A7: the defect of a path of states `z` in the chart equation with the forcing of the phase `α`. The time is `t = c τ`; the background moves in `t`. -/
theorem chartDefect (L c δ 𝔠 T : ℝ) (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (b : ℝ → GPFilament.Background) (z : ℝ → ℝ → ℝ² × ℝ) (g : ℝ → ℝ → ℝ) (lam : ℝ → ℝ)
    (α : ℝ³ → ℝ → ℝ) (s τ : ℝ) :
    GPFilament.chartDefect L c δ 𝔠 T 𝔾 b z g lam α s τ =
      c⁻¹ • derivWithin (z s) (Icc 0 T) τ - 𝔾 (GPFilament.toCircle L fun s ↦ (GPFilament.stateJet (fun s ↦ (z s τ).1) (z 0 τ).2 s, GPFilament.backgroundJet (b (c * τ)) δ 𝔠 s)) (s : AddCircle L)
    - GPFilament.phaseForcing L (lam τ) (b (c * τ)) ((b (c * τ)).graph (fun s ↦ (z s τ).1) (g · τ)) (fun x ↦ 2 * δ * α x τ) s := rfl

/-- A7 (Lemma 6.4, the modulation): the change `g` of the curve after a new phase `a` of the size `A`. It removes the forcing of `a` and the part `D` of the old defect; the new part of the defect
is smaller by the factor `η + A`, where `η` is the size of the old phase and of the distance to the slow curve `u`. -/
theorem modulation_step {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)} {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background} (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T R 𝔞 δ 𝔠 b) :
    ∃ r₀ > 0, r₀ ≤ ρ ∧ ∃ δ₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ m : ℕ, ∃ m' : ℕ, ∀ N : ℝ, ∃ C : ℝ, ∀ {δ 𝔠 c T' η A : ℝ} {u h D : ℝ → ℝ → ℝ² × ℝ} {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ} {α a : ℝ³ → ℝ → ℝ},
      0 < δ → δ ≤ δ₀ → |𝔠| ≤ c₀ → 0 < c → c ≤ 1 → c * T' = T → 0 ≤ η → 0 ≤ A → C * (η + A) ≤ 1 →
      (∀ t ∈ Icc 0 T, Function.Periodic (u · t) L ∧ ∀ s, (u s t).2 = (u 0 t).2) → GPFilament.IsBoundedFamily 60 (fun _ ↦ r / 2) (Icc 0 T) u → GPFilament.IsBoundedFamily m' (fun _ ↦ N) (Icc 0 T) u →
      (∀ f ∈ ({h, D} : Set (ℝ → ℝ → ℝ² × ℝ)), ∀ τ ∈ Icc 0 T', Function.Periodic (f · τ) L ∧ ∀ s, (f s τ).2 = (f 0 τ).2) →
      GPFilament.IsBoundedFamily m' (fun _ ↦ η) (Icc 0 T') h → GPFilament.IsBoundedFamily m' (fun _ ↦ A) (Icc 0 T') D →
      let z : ℝ → ℝ → ℝ² × ℝ := fun s τ ↦ u s (c * τ) + h s τ
      GPFilament.IsChartFamily L ρ₁ (Icc 0 T') (fun τ ↦ b (c * τ)) z g₀ lam₀ → ContDiffOn ℝ ∞ (Function.uncurry α) (univ ×ˢ Icc 0 T') → ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T') →
      (∀ n, 1 ≤ n → n ≤ m' → ∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 T', ‖iteratedFDerivWithin ℝ n (Function.uncurry α) (univ ×ˢ Icc 0 T') p‖ ≤ η ∧ ‖iteratedFDerivWithin ℝ n (Function.uncurry a) (univ ×ˢ Icc 0 T') p‖ ≤ A) →
      ∃ (g : ℝ → ℝ → ℝ² × ℝ) (g₁ : ℝ → ℝ → ℝ) (lam₁ : ℝ → ℝ), (∀ τ ∈ Icc 0 T', Function.Periodic (g · τ) L ∧ ∀ s, (g s τ).2 = (g 0 τ).2) ∧ (∀ s, g s 0 = 0) ∧
        GPFilament.IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 T') g ∧ GPFilament.IsBoundedFamily m (fun _ ↦ C * c * A) (Icc 0 T') (fun s ↦ derivWithin (g s) (Icc 0 T')) ∧
        GPFilament.IsGraphFamily L r (Icc 0 T') (z + g) ∧ GPFilament.IsChartFamily L ρ₁ (Icc 0 T') (fun τ ↦ b (c * τ)) (z + g) g₁ lam₁ ∧
        GPFilament.IsBoundedFamily m (fun _ ↦ C * (η + A) * A) (Icc 0 T') fun s τ ↦
          GPFilament.chartDefect L c δ 𝔠 T' 𝔾 b (z + g) g₁ lam₁ (α + a) s τ - (GPFilament.chartDefect L c δ 𝔠 T' 𝔾 b z g₀ lam₀ α s τ - D s τ) :=
  GPFilament.modulation_step hT h𝔾 hb

/-- A7: a path of states gives a family of curves of constant speed, and its defect in the chart equation gives the defect of the curve equation: minus twice the gradient of the phase, and
`|log ε|` times the variation of the curve with the components of the chart defect. -/
theorem chart_velocity {L R ρ ρ₁ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)} {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) : ∃ r > 0, r ≤ ρ ∧ ∀ {T T' 𝔞 ε c R₁ : ℝ} {w : ℝ → ℝ} {b : ℝ → GPFilament.Background} {z : ℝ → ℝ → ℝ² × ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ} {α : ℝ³ → ℝ → ℝ},
      0 < T → 0 < ε → ε < 1 → 0 < c → c * T' = T → GPFilament.IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (GPFilament.coreConstant w R₁) b → ContDiffOn ℝ ∞ (Function.uncurry z) (univ ×ˢ Icc 0 T') →
      GPFilament.IsGraphFamily L r (Icc 0 T') z → GPFilament.IsChartFamily L ρ₁ (Icc 0 T') (fun τ ↦ b (c * τ)) z g lam → ContDiffOn ℝ ∞ (Function.uncurry α) (univ ×ˢ Icc 0 T') →
      let γ : ℝ → ℝ → ℝ³ := fun s τ ↦ (GPFilament.chartGeometry L (fun τ ↦ b (c * τ)) z g lam s τ).1
      let e₁ : ℝ → ℝ → ℝ³ := fun s τ ↦ (GPFilament.chartGeometry L (fun τ ↦ b (c * τ)) z g lam s τ).2.1.1
      let e₂ : ℝ → ℝ → ℝ³ := fun s τ ↦ (GPFilament.chartGeometry L (fun τ ↦ b (c * τ)) z g lam s τ).2.1.2
      let F : ℝ → ℝ → ℝ² × ℝ := GPFilament.chartDefect L c |Real.log ε|⁻¹ (GPFilament.coreConstant w R₁) T' 𝔾 b z g lam α
      GPFilament.IsConstantSpeedFamily L T' γ ∧ ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ Icc 0 T') ∧ (∀ τ ∈ Icc 0 T', Function.Periodic (F · τ) L ∧ ∀ s, (F s τ).2 = (F 0 τ).2) ∧
        ∃ θ : ℝ → ℝ → ℝ, ∀ τ ∈ Icc 0 T', (b (c * τ)).IsChartVariation L (fun s ↦ (z s τ).1) (g · τ) (fun s ↦ (F s τ).1) (F 0 τ).2 (θ · τ) ∧ ∀ s,
          GPFilament.curveDefect w L (lam τ) ε R₁ (γ · τ) (e₁ · τ) (e₂ · τ) (fun s ↦ c⁻¹ • derivWithin (γ s) (Icc 0 T') τ) s =
            -(2 : ℝ) • GPFilament.normalComponents (e₁ · τ) (e₂ · τ) s (gradient (α · τ) (γ s τ))
              - |Real.log ε| • GPFilament.normalComponents (e₁ · τ) (e₂ · τ) s ((b (c * τ)).variation (fun s ↦ (F s τ).1) (θ · τ) s) :=
  GPFilament.chart_velocity h𝔾

/-- L8: the normal vector with the components `a` in the frame at the parameter `s`. -/
theorem FilamentData.normalVector (B : GPFilament.FilamentData) (t : ℝ) (a : ℝ²) (s : ℝ) : B.normalVector t a s =
    a 0 • B.e₁ s t + a 1 • B.e₂ s t := rfl

open Classical in
/-- L8: the vector field `χ_R Σ a_j e_j` in the tube, `0` outside. The cutoff is `1` for `r ≤ 7R/32` and `0` for `r ≥ 15R/64`. -/
theorem FilamentData.normalField (B : GPFilament.FilamentData) (t : ℝ) (a : ℝ → ℝ²) (x : ℝ³) : B.normalField t a x =
    if h : ∃ p : ℝ × ℝ², p.2 ∈ Metric.ball 0 (B.R / 4) ∧ B.point t p.1 p.2 = x then GPFilament.matchingCutoff (B.R / 4) h.choose.2 • B.normalVector t (a h.choose.1) h.choose.1 else 0 := rfl

/-- L8: the lift `𝒯a` of a translation of the filament: the derivative of `V` along `χ_R Σ a_j e_j`. -/
theorem FilamentData.lift (B : GPFilament.FilamentData) (t : ℝ) (a : ℝ → ℝ²) (x : ℝ³) : B.lift t a x =
    fderiv ℝ (B.V · t) x (B.normalField t a x) := rfl

/-- L8: the volume in the tube is `ε⁻¹ area dy ds`. -/
theorem FilamentData.area (B : GPFilament.FilamentData) (t : ℝ) (s : ℝ) (y : ℝ²) : B.area t s y =
    GPFilament.speed B.γ t * GPFilament.tubeFactor (GPFilament.speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y := rfl

/-- L8: the translation field `T_j = χ_R ∂_j V` in the normal disc. -/
theorem FilamentData.translation (B : GPFilament.FilamentData) (t : ℝ) (j : Fin 2) (s : ℝ) (y : ℝ²) : B.translation t j s y =
    (GPFilament.matchingCutoff (B.R / 4) y : ℂ) * fderiv ℝ (B.V · t) (B.point t s y) (B.normalVector t (EuclideanSpace.single j 1) s) := rfl

/-- L8: the symplectic measurements `p_i` (`linear-eq-sympprojection`). -/
theorem FilamentData.symplecticMoment (B : GPFilament.FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (s : ℝ) : B.symplecticMoment t h s =
    WithLp.toLp 2 fun i ↦ ∫ y in Metric.ball (0 : ℝ²) B.R, B.area t s y * ⟪Complex.I * B.translation t i s y, h (B.point t s y)⟫_ℝ := rfl

/-- L8: the Gram matrix `N` of the lifts, `N_ij = p_i(T_j)`. -/
theorem FilamentData.liftGram (B : GPFilament.FilamentData) (t : ℝ) (s : ℝ) (i j : Fin 2) : B.liftGram t s i j =
    ∫ y in Metric.ball (0 : ℝ²) B.R, B.area t s y * ⟪Complex.I * B.translation t i s y, B.translation t j s y⟫_ℝ := rfl

/-- L8: the symplectic coefficients `b = N⁻¹ p`. -/
theorem FilamentData.symplecticCoeff (B : GPFilament.FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (s : ℝ) : B.symplecticCoeff t h s =
    WithLp.toLp 2 ((B.liftGram t s)⁻¹ *ᵥ (B.symplecticMoment t h s).ofLp) := rfl

/-- L8: the matrix `M_*` of the fixed-core measurements of the lifts. -/
theorem FilamentData.coreGram (B : GPFilament.FilamentData) (t : ℝ) (w χ : ℝ → ℝ) (s : ℝ) (i j : Fin 2) : B.coreGram t w χ s i j =
    B.coreMoment t w χ (B.lift t fun _ ↦ EuclideanSpace.single j 1) i s := rfl

/-- L8: the auxiliary coefficients `β` (`linear-eq-auxprojection`). -/
theorem FilamentData.coreCoeff (B : GPFilament.FilamentData) (t : ℝ) (w χ : ℝ → ℝ) (h : ℝ³ → ℂ) (s : ℝ) : B.coreCoeff t w χ h s =
    WithLp.toLp 2 ((B.coreGram t w χ s)⁻¹ *ᵥ fun j ↦ B.coreMoment t w χ h j s) := rfl

/-- L8: the square of the norm of a coefficient on the filament. -/
theorem FilamentData.coeffSq (B : GPFilament.FilamentData) (a : ℝ → ℝ²) : B.coeffSq a =
    B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ‖a s‖ ^ 2 := rfl

/-- L8: the mixed derivative of a function of `(s, y, t)`: of order `i` in `y`, `k` in `s` and `q` in `t`. -/
theorem tubeJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (F : ℝ → ℝ² → ℝ → E) (i k q : ℕ) (s : ℝ) (y : ℝ²) (t : ℝ) :
    GPFilament.tubeJet T F i k q s y t =
      iteratedDerivWithin q (fun t ↦ iteratedDeriv k (fun s ↦ iteratedFDeriv ℝ i (fun y ↦ F s y t) y) s) (Icc 0 T) t := rfl

/-- L8: a moving tube around a closed curve, with all data smooth in space and time. -/
theorem isMovingTube (K : ℝ) (B : GPFilament.FilamentData) : GPFilament.IsMovingTube K B ↔
    (0 < B.L ∧ 0 < B.T ∧ 0 < B.ε ∧ 0 < B.d) ∧
    (∀ f ∈ ({B.γ, B.e₁, B.e₂} : Set (ℝ → ℝ → ℝ³)), ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 B.T)) ∧
    (ContDiffOn ℝ ∞ (Function.uncurry B.V) (univ ×ˢ Icc 0 B.T)) ∧
    (∀ t ∈ Icc 0 B.T, GPFilament.IsControlledTube K B.L (8 * B.d / B.ε) (GPFilament.speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t)) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, h2, h3⟩

/-- L8: the properties of the background that the estimates for the lifts use, beyond those of Lemma 8.6: the sizes of the phase `Θ` and of `μ = log (v/W)` in the tube, with derivatives in
all variables. The number `P` is the power of `log r` in the first profile. -/
theorem isLiftBackground (w : ℝ → ℝ) (K : ℝ) (P : ℕ) (B : GPFilament.FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ) (t : ℝ) : GPFilament.IsLiftBackground w K P B μ t ↔
    GPFilament.IsRateBackground w K B t ∧
    GPFilament.IsMovingTube K B ∧
    (∀ f ∈ ({B.γ, B.e₁, B.e₂} : Set (ℝ → ℝ → ℝ³)), ∀ k ≤ 4, ∀ q ≤ 2, ∀ s, ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 B.T) t‖ ≤ K) ∧
    (ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.Θ p.1.1 p.1.2 p.2) ((univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ×ˢ Icc 0 B.T) ∧
      ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.v p.1.1 p.1.2 p.2) ((univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ×ˢ Icc 0 B.T) ∧
      ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ μ p.1.1 p.1.2 p.2) ((univ ×ˢ {y | B.r₁ / 2 < ‖y‖ ∧ ‖y‖ < 8 * B.d / B.ε}) ×ˢ Icc 0 B.T)) ∧
    (∀ τ ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.V (B.point τ s y) τ = Complex.exp (Complex.I * B.Θ s y τ) * B.v s y τ ∧
      (B.r₁ / 2 < ‖y‖ → B.v s y τ = GLSolvability.vortex w y * Complex.exp (μ s y τ))) ∧
    (∀ τ ∈ Icc 0 B.T, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), Function.Periodic (fun s ↦ B.Θ s y τ) B.L) ∧
    (∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁),
      max ‖GPFilament.tubeJet B.T (fun s y t ↦ B.v s y t - GLSolvability.vortex w y) i k q s y t‖ (if i = 0 then 0 else ‖GPFilament.tubeJet B.T B.Θ i k q s y t‖) ≤
      if q ≤ 1 then K * B.ε * |Real.log B.ε| else B.ε ^ (1 / 8 : ℝ)) ∧
    (∀ i k q, 1 ≤ i → i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε → ‖GPFilament.tubeJet B.T B.Θ i k q s y t‖ ≤
      if q ≤ 1 then K * B.ε * (if i = 1 then 1 + |Real.log (B.ε * ‖y‖)| else ‖y‖ ^ (1 - i : ℝ)) else B.ε ^ (1 / 8 : ℝ)) ∧
    (∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε → ‖GPFilament.tubeJet B.T μ i k q s y t‖ ≤
      K * B.ε * (1 + Real.log ‖y‖) ^ P * ‖y‖ ^ (-1 - i : ℝ) + B.ε ^ (15 / 8 : ℝ) * ‖y‖ ^ (-i : ℝ)
      + if q = 0 then 0 else B.ε ^ (17 / 8 - q : ℝ) * (‖y‖ ^ (-2 - i : ℝ) + if i = 0 then 1 else B.ε * ‖y‖ ^ (1 - i : ℝ))) ∧
    (∀ τ ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) B.R, HasDerivWithinAt (fun τ ↦ B.point τ s y) (B.Y (B.point τ s y) τ) (Icc 0 B.T) τ ∧
      B.θ (B.point τ s y) τ = derivWithin (B.Θ s y) (Icc 0 B.T) τ) ∧
    (∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < B.R → |GPFilament.phaseDrift B.c (B.V · t) (B.Y · t) (B.point t s y) (B.tangent t s)| ≤ K * (B.ε + B.c * ‖y‖)) ∧
    (∀ n ≤ 3, ∀ x, ‖iteratedFDerivWithin ℝ n (Function.uncurry (GPFilament.rescaledResidual B.c B.T B.V)) (univ ×ˢ Icc 0 B.T) (x, t)‖ ≤ B.ε ^ 10) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- L8: the lift in the tube and outside, for periodic coefficients. -/
theorem lift_tube {K : ℝ} {B : GPFilament.FilamentData} (H : GPFilament.IsMovingTube K B) {t : ℝ} (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²} (ha : Function.Periodic a B.L) :
    (∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) B.R, B.normalField t a (B.point t s y) = GPFilament.matchingCutoff (B.R / 4) y • B.normalVector t (a s) s ∧
      B.lift t a (B.point t s y) = ∑ j, (a s j : ℂ) * B.translation t j s y) ∧
      ∀ x, 15 / 64 * B.R ≤ B.dist t x → B.normalField t a x = 0 ∧ B.lift t a x = 0 :=
  GPFilament.lift_tube H ht ha

/-- L8: the lift is smooth in space and time and has compact support. -/
theorem lift_smooth {K : ℝ} {B : GPFilament.FilamentData} (H : GPFilament.IsMovingTube K B) {a : ℝ → ℝ → ℝ²} (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 B.T)) (hp : ∀ t ∈ Icc 0 B.T, Function.Periodic (a · t) B.L) :
    ContDiffOn ℝ ∞ (Function.uncurry fun x t ↦ B.normalField t (a · t) x) (univ ×ˢ Icc 0 B.T) ∧ GPFilament.IsSlabSobolev B.T (fun x t ↦ B.lift t (a · t) x) ∧
      ∃ r, ∀ t ∈ Icc 0 B.T, ∀ x, r ≤ ‖x‖ → B.normalField t (a · t) x = 0 :=
  GPFilament.lift_smooth H ha hp

/-- L8: the measurements are smooth and periodic along the filament, also in time, and give the symplectic pairing with a lift. -/
theorem symplectic_pairing {K : ℝ} {B : GPFilament.FilamentData} (H : GPFilament.IsMovingTube K B) {h : ℝ³ → ℝ → ℂ} (hh : GPFilament.IsSlabSobolev B.T h) :
    ContDiffOn ℝ ∞ (Function.uncurry fun s t ↦ B.symplecticMoment t (h · t) s) (univ ×ˢ Icc 0 B.T) ∧ (∀ i j, ContDiffOn ℝ ∞ (Function.uncurry fun s t ↦ B.liftGram t s i j) (univ ×ˢ Icc 0 B.T)) ∧
      ∀ t ∈ Icc 0 B.T, Function.Periodic (B.symplecticMoment t (h · t)) B.L ∧ Function.Periodic (B.liftGram t) B.L ∧ ∀ a : ℝ → ℝ², ContDiff ℝ ∞ a → Function.Periodic a B.L →
        ∫ x, ⟪Complex.I * B.lift t a x, h x t⟫_ℝ = B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ⟪a s, B.symplecticMoment t (h · t) s⟫_ℝ :=
  GPFilament.symplectic_pairing H hh

/-- A7: the change of the defect of the curve equation in one step. The old phase is `α`, the new one `α + a`, the states are `z` and `z + g`. Up to small terms the change is minus twice the
gradient of the new phase on the old curve. The sizes: `η` of `α`, `A` of `a` and `g`, `B` of the old chart defect, `B'` of its change. -/
theorem defect_increment {L R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)} {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) : ∃ r > 0, r ≤ ρ ∧ ∀ (k : ℕ) (N : ℝ), ∃ C : ℝ, ∀ {T T' ε c R₁ η A B B' : ℝ} {w : ℝ → ℝ} {b : ℝ → GPFilament.Background} {z g : ℝ → ℝ → ℝ² × ℝ} {g₀ g₁ : ℝ → ℝ → ℝ}
      {lam₀ lam₁ : ℝ → ℝ} {α a : ℝ³ → ℝ → ℝ}, 0 < T → 0 < ε → ε ≤ 1 / 3 → 0 < c → c * T' = T → |GPFilament.coreConstant w R₁| ≤ c₀ → 0 ≤ η → η ≤ 1 → 0 ≤ A → A ≤ 1 → 0 ≤ B → B ≤ 1 → 0 ≤ B' → B' ≤ 1 →
      let b' : ℝ → GPFilament.Background := fun τ ↦ b (c * τ)
      GPFilament.IsBackgroundPath L T R 𝔞 |Real.log ε|⁻¹ (GPFilament.coreConstant w R₁) b → GPFilament.IsBackgroundFamily L R 𝔞 |Real.log ε|⁻¹ (GPFilament.coreConstant w R₁) (k + 1) N (Icc 0 T') b' →
      GPFilament.IsGraphFamily L r (Icc 0 T') z → GPFilament.IsGraphFamily L r (Icc 0 T') (z + g) → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ N) (Icc 0 T') z → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ A) (Icc 0 T') g →
      GPFilament.IsChartFamily L ρ₁ (Icc 0 T') b' z g₀ lam₀ → GPFilament.IsChartFamily L ρ₁ (Icc 0 T') b' (z + g) g₁ lam₁ →
      ContDiffOn ℝ ∞ (Function.uncurry α) (univ ×ˢ Icc 0 T') → ContDiffOn ℝ ∞ (Function.uncurry a) (univ ×ˢ Icc 0 T') →
      (∀ n, 1 ≤ n → n ≤ k + 2 → ∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 T', ‖iteratedFDerivWithin ℝ n (Function.uncurry α) (univ ×ˢ Icc 0 T') p‖ ≤ η ∧ ‖iteratedFDerivWithin ℝ n (Function.uncurry a) (univ ×ˢ Icc 0 T') p‖ ≤ A) →
      let F₀ := GPFilament.chartDefect L c |Real.log ε|⁻¹ (GPFilament.coreConstant w R₁) T' 𝔾 b z g₀ lam₀ α
      let F₁ := GPFilament.chartDefect L c |Real.log ε|⁻¹ (GPFilament.coreConstant w R₁) T' 𝔾 b (z + g) g₁ lam₁ (α + a)
      GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ B) (Icc 0 T') F₀ → GPFilament.IsBoundedFamily (k + 9) (fun _ ↦ B') (Icc 0 T') (F₁ - F₀) →
      let 𝒢 : (ℝ → ℝ → ℝ² × ℝ) → (ℝ → ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ³ × (ℝ³ × ℝ³) × ℝ := fun z g lam ↦ GPFilament.chartGeometry L b' z g lam
      let f : (ℝ → ℝ → ℝ³ × (ℝ³ × ℝ³) × ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ² := fun 𝒢 lam s τ ↦
        GPFilament.curveDefect w L (lam τ) ε R₁ (fun s ↦ (𝒢 s τ).1) (fun s ↦ (𝒢 s τ).2.1.1) (fun s ↦ (𝒢 s τ).2.1.2) (fun s ↦ c⁻¹ • derivWithin (fun τ ↦ (𝒢 s τ).1) (Icc 0 T') τ) s
      GPFilament.IsBoundedFamily k (fun _ ↦ C * (|Real.log ε| * (B' + B * A) + (η + A) * A)) (Icc 0 T') fun s τ ↦
        f (𝒢 (z + g) g₁ lam₁) lam₁ s τ - f (𝒢 z g₀ lam₀) lam₀ s τ +
          (2 : ℝ) • GPFilament.normalComponents (fun s ↦ (𝒢 z g₀ lam₀ s τ).2.1.1) (fun s ↦ (𝒢 z g₀ lam₀ s τ).2.1.2) s (gradient (a · τ) (𝒢 z g₀ lam₀ s τ).1) :=
  GPFilament.defect_increment h𝔾

/-- I1: the relative phase is unique up to a multiple of `2π`, and so is the number of turns of the frame. -/
theorem relative_phase_unique {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m ρ₀ : ℝ} (hL : 0 < L) (hm : 0 < m) (hρ₀ : 0 < ρ₀) {M C : ℝ} {M' : ℕ → ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    {Φ Φ' : ℝ → P → ℝ² → ℝ} {β β' : ℝ → P → ℝ} {n n' : ℤ} (hK : Convex ℝ K) (hK' : K.Nonempty) (hu : UniqueDiffOn ℝ K) (hγ : GPFilament.IsTubeFamily L 7 M' m K lam γ e₁ e₂) :
    let f : ℤ → ℝ → P → ℝ³ × ℝ³ := fun n s v ↦ ((GPFilament.turnFrame L n (e₁ · v) (e₂ · v)).1 s, (GPFilament.turnFrame L n (e₁ · v) (e₂ · v)).2 s)
    GPFilament.IsRelativePhase L ρ₀ K γ (fun s v ↦ (f n s v).1) (fun s v ↦ (f n s v).2) Φ β → GPFilament.IsRelativePhase L ρ₀ K γ (fun s v ↦ (f n' s v).1) (fun s v ↦ (f n' s v).2) Φ' β' →
    GPFilament.IsPhaseBounded L ρ₀ 0 M K lam γ (fun s v ↦ (f n s v).1) (fun s v ↦ (f n s v).2) Φ β → GPFilament.IsPhaseBounded L ρ₀ 0 C K lam γ (fun s v ↦ (f n' s v).1) (fun s v ↦ (f n' s v).2) Φ' β' →
      n = n' ∧ ∃ j : ℤ, ∀ s, ∀ v ∈ K, β' s v = β s v + 2 * Real.pi * j ∧ ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ → Φ' s v z = Φ s v z + 2 * Real.pi * j :=
  GPFilament.relative_phase_unique hL hm hρ₀ hK hK' hu hγ

/-- L8 (`linear-eq-Gramest`): the Gram matrix is antisymmetric and invertible, uniformly, and changes slowly. -/
theorem lift_gram {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ C ≥ 1, ∀ d ∈ Ioc (0 : ℝ) 1, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
    GPFilament.IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ s, (∀ i j, B.liftGram t s i j = -B.liftGram t s j i) ∧ B.liftGram t s 0 1 ∈ Icc C⁻¹ C ∧
      ∀ i j, |deriv (fun s ↦ B.liftGram t s i j) s| ≤ C ∧ |derivWithin (fun t ↦ B.liftGram t s i j) (Icc 0 B.T) t| ≤ C :=
  GPFilament.lift_gram hw K P

/-- I8: the curvature of a family of curves in the frame. -/
theorem frameCurvature {P : Type} (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (v : ℝ × P) : GPFilament.frameCurvature lam γ e₁ e₂ v =
  GPFilament.normalCurvature (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 := rfl

/-- I8: the vector `b = log (ℓ/ε) J k + 𝒩` of the leading source, for a family of curves. -/
theorem frameDrift {P : Type} (L ε : ℝ) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (v : ℝ × P) : GPFilament.frameDrift L ε lam γ e₁ e₂ v =
  Real.log (L * lam v.2 / ε) • GPFilament.rotPlane (GPFilament.frameCurvature lam γ e₁ e₂ v) + GPFilament.normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (GPFilament.loopField L (γ · v.2) v.1) := rfl

/-- I8: the exponent of the inner field: the axis phase, the relative phase without its values at the core, and the logarithm of the modulus, removed towards the outside. -/
theorem innerExponent {P : Type} (w : ℝ → ℝ) (ε R : ℝ) (Φ : ℝ → P → ℝ² → ℝ) (β : ℝ → P → ℝ) (v : ℝ × P) (y : ℝ²) : GPFilament.innerExponent w ε R Φ β v y =
  Complex.I * ((β v.1 v.2 + GPFilament.phaseCutoff y * (Φ v.1 v.2 (ε • y) - β v.1 v.2) : ℝ) : ℂ) - (((1 - GPFilament.matchingCutoff (R / 2) y) * Real.log (w ‖y‖) : ℝ) : ℂ) := rfl

/-- I8: the first inner correction for the leading source, along a family of curves. The matching radius is `R₁ = δ/ε`. -/
theorem innerCorrection {P : Type} {w : ℝ → ℝ} (hw : IsVortexProfile w) (L ε R₁ : ℝ) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³) (v : ℝ × P) (y : ℝ²) : GPFilament.innerCorrection hw L ε R₁ lam γ e₁ e₂ v y =
  ε * GPFilament.firstCorrection hw R₁ (GPFilament.frameCurvature lam γ e₁ e₂ v) (GPFilament.frameDrift L ε lam γ e₁ e₂ v) y := rfl

/-- I8: `𝒯` is the operator of the residual in the tube of a family of curves, with the time `t = a τ`. -/
theorem isCurveOperator {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (ε a R T : ℝ) (K : Set P) (γ e₁ e₂ : ℝ → ℝ × P → ℝ³) (𝒯 : GPFilament.TubeCoefficients (ℝ × P)) : GPFilament.IsCurveOperator ε a R T K γ e₁ e₂ 𝒯 ↔
  ∀ g : ℝ × (ℝ × P) → ℝ² → ℂ, ContDiffOn ℝ ∞ (Function.uncurry g) ((univ ×ˢ (Icc 0 T ×ˢ K)) ×ˢ Metric.ball 0 R) → ∀ s, ∀ τ ∈ Icc 0 T, ∀ q ∈ K, ∀ y ∈ Metric.ball 0 R,
    GPFilament.tubeResidual ε (a * T) (fun s t ↦ γ s (t / a, q)) (fun s t ↦ e₁ s (t / a, q)) (fun s t ↦ e₂ s (t / a, q)) (fun s y t ↦ g (s, (t / a, q)) y) s y (a * τ) =
      𝒯.apply (Icc 0 T ×ˢ K) g (s, (τ, q)) y + (1 - ‖g (s, (τ, q)) y‖ ^ 2 : ℝ) * g (s, (τ, q)) y := Iff.rfl

/-- I8 (Lemma 5.2 and the first improvement in the tube), with the leading part of the first correction: the residual of the inner field is `i ε DW` of the defect of the
curve equation, up to terms of size `ε²`. This holds for slow and for radiative curves. Towards the outside the field is the phase of the curve. -/
theorem inner_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M C₀ : ℕ → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ d > 0, ∀ n : ℕ, ∃ (n' q : ℕ) (C : ℝ), ∀ {ε a R R₁ T G : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ} {𝒯 : GPFilament.TubeCoefficients (ℝ × P)},
      0 < T → Convex ℝ K → UniqueDiffOn ℝ K → ε ≤ 1 / 2 → |Real.log ε| ≤ G → R ≤ R₁ → ε * R₁ ≤ d → a = 1 ∨ a = ε * |Real.log ε| / √2 → GPFilament.IsStageScale G ε R (Icc 0 T ×ˢ K) →
      GPFilament.IsTubeFamily L n' M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), GPFilament.IsBoundedFamily n' M (Icc 0 T ×ˢ K) fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      GPFilament.IsRelativePhase L ρ₀ (Icc 0 T ×ˢ K) γ e₁ e₂ Φ β → GPFilament.IsPhaseBounded L ρ₀ n' (C₀ n') (Icc 0 T ×ˢ K) lam γ e₁ e₂ Φ β → GPFilament.IsCurveOperator ε a R T K γ e₁ e₂ 𝒯 →
      let κ := GPFilament.innerExponent w ε R Φ β
      let Ξ := GPFilament.cutProfile R (GPFilament.innerCorrection hw L ε R₁ lam γ e₁ e₂)
      let f : ℝ × (ℝ × P) → ℝ² := fun v ↦ GPFilament.curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) (fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) (Icc 0 T ×ˢ K) v.2 (1, 0)) v.1
      GPFilament.IsSmallBackground w n (C * G ^ q) ε (Icc 0 T ×ˢ K) R κ Ξ ∧
        (∀ s, ∀ v ∈ Icc 0 T ×ˢ K, ∀ y ∈ Metric.ball 0 R, κ (s + L, v) y = κ (s, v) y ∧ Ξ (s + L, v) y = Ξ (s, v) y) ∧
        (∀ s, ∀ v ∈ Icc 0 T ×ˢ K, ∀ y : ℝ², 15 / 32 * R ≤ ‖y‖ → ‖y‖ < R → Complex.exp (κ (s, v) y) * GPFilament.innerFactor w (Ξ (s, v)) y = GPFilament.loopPhase L (γ · v) (GPFilament.tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y))) ∧
        GPFilament.IsFieldSymbol w n (C * G ^ q * ε ^ 2) (-2) 0 (univ ×ˢ (Icc 0 T ×ˢ K)) R
          (fun v y ↦ GPFilament.stageResidual w 𝒯 (Icc 0 T ×ˢ K) κ Ξ v y - Complex.I * ε * fderiv ℝ (GLSolvability.vortex w) y (f v)) :=
  GPFilament.inner_residual hw hL hm M C₀ hρ₀

/-- A7: the data of the iteration that stay fixed: the parameter `ε`, the length `T` of the fast time interval, the radius `ϱ` of the tube, the matching radius `δ`, the slow state `u` with its tangential component and speed, the slow forcing `r`, and the number `n` of turns of the frame. The time of `u` and `r` is `t = c τ`. -/
theorem stageSetting_eta (S : GPFilament.StageSetting) : S = ⟨S.ε, S.T, S.ϱ, S.δ, S.u, S.r, S.gᵤ, S.lamᵤ, S.n⟩ := rfl

/-- A7: the quotient of the slow and the fast time. -/
theorem StageSetting.c (S : GPFilament.StageSetting) : GPFilament.StageSetting.c S =
  S.ε * |Real.log S.ε| / √2 := rfl

/-- A7: the radius of the tube in the variables of the core. -/
theorem StageSetting.R (S : GPFilament.StageSetting) : GPFilament.StageSetting.R S =
  5 * S.ϱ / (4 * S.ε) := rfl

/-- A7: the data of one stage: the state `z` of the curve with its tangential component and speed, the outer factor `exp (iα - β)`, the wave `a`, `b` that is computed but not yet inserted, the sum `Θ` of the inner corrections, the rest `D` of the chart defect, the field `U` and the cutoff `χ` at the core. The time of `U` and `χ` is `t = c τ`, that of the other data is `τ`. -/
theorem stageData_eta (X : GPFilament.StageData) : X = ⟨X.z, X.D, X.g, X.lam, X.α, X.β, X.a, X.b, X.Θ, X.U, X.χ⟩ := rfl

/-- A7: the curve and the turned frame of a family of states over the background `b`. -/
theorem turnedGeometry {P : Type} (L : ℝ) (n : ℤ) (b : P → GPFilament.Background) [NormedAddCommGroup P] [NormedSpace ℝ P] (z : ℝ → P → ℝ² × ℝ) (g : ℝ → P → ℝ) (lam : P → ℝ) (s : ℝ) (v : P) : GPFilament.turnedGeometry L n b z g lam s v =
  let G := GPFilament.chartGeometry L b z g lam
  let f := GPFilament.turnFrame L n (fun s ↦ (G s v).2.1.1) (fun s ↦ (G s v).2.1.2)
  ((G s v).1, f.1 s, f.2 s) := rfl

/-- A7: the properties of the fixed data. The numbers `N k` bound the slow state, `G` bounds the logarithms. The bounds hold for derivatives up to the order `m`. -/
theorem isStageSetting (L T₀ r₀ ρ₁ : ℝ) (N : ℕ → ℝ) (b : ℝ → GPFilament.Background) (m : ℕ) (G : ℝ) (S : GPFilament.StageSetting) : GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S ↔
    (0 < S.ε ∧ S.ε ≤ 1 / 3 ∧ 0 < S.T ∧ S.c * S.T = T₀ ∧ 0 < S.ϱ ∧ 5 * S.ϱ / 4 ≤ S.δ) ∧
    (1 ≤ G ∧ |Real.log S.ε| ≤ G ∧ S.ε * (1 + S.T) ≤ G ∧ Real.log (2 + S.T) ≤ G ∧ Real.log S.R ≤ G ∧ 1 ≤ G * S.ϱ ∧ S.ε * G ≤ 1) ∧
    (GPFilament.IsGraphFamily L r₀ (Icc 0 T₀) S.u ∧ GPFilament.IsChartFamily L ρ₁ (Icc 0 T₀) b S.u S.gᵤ S.lamᵤ) ∧
    (GPFilament.IsBoundedFamily 60 (fun _ ↦ r₀ / 2) (Icc 0 T₀) S.u) ∧
    (GPFilament.IsBoundedFamily m N (Icc 0 T₀) S.u) ∧
    (GPFilament.IsBoundedFamily m (fun _ ↦ S.ε * G) (Icc 0 T₀) S.r ∧ ∀ t ∈ Icc 0 T₀, Function.Periodic (S.r · t) L ∧ ∀ s, (S.r s t).2 = (S.r 0 t).2) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ⟨h0, h1, h2, h3, h4, h5⟩

/-- A7: the curve and the turned frame of a stage. -/
theorem stageGeometry (L : ℝ) (b : ℝ → GPFilament.Background) (S : GPFilament.StageSetting) (X : GPFilament.StageData) : GPFilament.stageGeometry L b S X =
  GPFilament.turnedGeometry L S.n (fun τ ↦ b (S.c * τ)) X.z X.g X.lam := rfl

/-- A7: the point of the tube of a stage with the coordinates `v = (s, τ)` and `y`, in the variables of the core. -/
theorem stagePoint (L : ℝ) (b : ℝ → GPFilament.Background) (S : GPFilament.StageSetting) (X : GPFilament.StageData) (v : ℝ × ℝ) (y : ℝ²) : GPFilament.stagePoint L b S X v y =
  let 𝒢 := GPFilament.stageGeometry L b S X
  GPFilament.tubePoint (fun s ↦ (𝒢 s v.2).1) (fun s ↦ (𝒢 s v.2).2.1) (fun s ↦ (𝒢 s v.2).2.2) v.1 (S.ε • y) := rfl

/-- A7: the exponent of the field of a stage in the tube: that of the inner field and the outer factor. -/
theorem stageExponent (w : ℝ → ℝ) (L : ℝ) (b : ℝ → GPFilament.Background) (S : GPFilament.StageSetting) (X : GPFilament.StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (v : ℝ × ℝ) (y : ℝ²) : GPFilament.stageExponent w L b S X Φ βₐ v y =
  GPFilament.innerExponent w S.ε S.R Φ βₐ v y + (Complex.I * X.α (GPFilament.stagePoint L b S X v y) v.2 - X.β (GPFilament.stagePoint L b S X v y) v.2) := rfl

/-- A7: the correction of the profile of a stage: the first correction and the sum of the later ones. -/
theorem stageCorrection {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → GPFilament.Background) (S : GPFilament.StageSetting) (X : GPFilament.StageData) (v : ℝ × ℝ) (y : ℝ²) : GPFilament.stageCorrection hw L b S X v y =
  let 𝒢 := GPFilament.stageGeometry L b S X
  GPFilament.cutProfile S.R (GPFilament.innerCorrection hw L S.ε (S.δ / S.ε) X.lam (fun s τ ↦ (𝒢 s τ).1) (fun s τ ↦ (𝒢 s τ).2.1) (fun s τ ↦ (𝒢 s τ).2.2)) v y + X.Θ v y := rfl

/-- A7: `Φ`, `βₐ` is the relative phase of the curve of a stage, with bounds of all orders up to `m`, so that the order may be lowered. -/
theorem isStagePhase (L ρ₀ : ℝ) (b : ℝ → GPFilament.Background) (C₀ : ℕ → ℝ) (S : GPFilament.StageSetting) (m : ℕ) (X : GPFilament.StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) : GPFilament.IsStagePhase L ρ₀ b C₀ S m X Φ βₐ ↔
  let 𝒢 := GPFilament.stageGeometry L b S X
  GPFilament.IsRelativePhase L ρ₀ (Icc 0 S.T) (fun s τ ↦ (𝒢 s τ).1) (fun s τ ↦ (𝒢 s τ).2.1) (fun s τ ↦ (𝒢 s τ).2.2) Φ βₐ ∧
    ∀ k ≤ m, GPFilament.IsPhaseBounded L ρ₀ k (C₀ k) (Icc 0 S.T) X.lam (fun s τ ↦ (𝒢 s τ).1) (fun s τ ↦ (𝒢 s τ).2.1) (fun s τ ↦ (𝒢 s τ).2.2) Φ βₐ := Iff.rfl

/-- A7: `U` is the field of a stage in its tube. The time of `U` is `t = c τ`. -/
theorem isStageField {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → GPFilament.Background) (S : GPFilament.StageSetting) (X : GPFilament.StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) : GPFilament.IsStageField hw L b S X Φ βₐ U ↔
  ∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 S.T, ∀ y ∈ Metric.ball 0 S.R,
    U (GPFilament.stagePoint L b S X v y) (S.c * v.2) = Complex.exp (GPFilament.stageExponent w L b S X Φ βₐ v y) * GPFilament.innerFactor w (GPFilament.stageCorrection hw L b S X v) y := Iff.rfl

/-- A7: the residual of the field `U` in the tube of a stage, divided by the exponential factors. -/
theorem fieldResidual {w : ℝ → ℝ} (hw : IsVortexProfile w) (L : ℝ) (b : ℝ → GPFilament.Background) (S : GPFilament.StageSetting) (X : GPFilament.StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (U : ℝ³ → ℝ → ℂ) (v : ℝ × ℝ) (y : ℝ²) : GPFilament.fieldResidual hw L b S X Φ βₐ U v y =
  GPFilament.gpResidual S.ε (S.c * S.T) U (GPFilament.stagePoint L b S X v y) (S.c * v.2) / Complex.exp (GPFilament.stageExponent w L b S X Φ βₐ v y + GPFilament.logPart w (GPFilament.stageCorrection hw L b S X v) y) := rfl

/-- A7: the properties of the curve, the outer factor and the corrections of a stage. The wave has the size `A`. All bounds hold for derivatives up to the order `m` in the point and the fast time. -/
theorem isStageBase (w : ℝ → ℝ) (L r₀ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (b : ℝ → GPFilament.Background)
    (S : GPFilament.StageSetting) (m : ℕ) (G A : ℝ) (X : GPFilament.StageData) : GPFilament.IsStageBase w L r₀ ρ₁ 𝔾 b S m G A X ↔
    (GPFilament.IsGraphFamily L r₀ (Icc 0 S.T) X.z ∧ GPFilament.IsChartFamily L ρ₁ (Icc 0 S.T) (fun τ ↦ b (S.c * τ)) X.z X.g X.lam) ∧
    (∀ s, X.z s 0 = S.u s 0) ∧
    (let h : ℝ → ℝ → ℝ² × ℝ := fun s τ ↦ X.z s τ - S.u s (S.c * τ)
     GPFilament.IsBoundedFamily m (fun _ ↦ S.ε ^ (5 / 4 : ℝ) * G) (Icc 0 S.T) h ∧ GPFilament.IsBoundedFamily m (fun _ ↦ S.c * S.ε ^ (5 / 4 : ℝ) * G) (Icc 0 S.T) (fun s ↦ derivWithin (h s) (Icc 0 S.T))) ∧
    (GPFilament.IsBoundedFamily m (fun _ ↦ S.ε * A * G) (Icc 0 S.T) X.D ∧ ∀ τ ∈ Icc 0 S.T, Function.Periodic (X.D · τ) L ∧ (∀ s, (X.D s τ).2 = (X.D 0 τ).2) ∧ ∀ s,
     GPFilament.chartDefect L S.c |Real.log S.ε|⁻¹ (GPFilament.coreConstant w (S.δ / S.ε)) S.T 𝔾 b X.z X.g X.lam X.α s τ = S.r s (S.c * τ) + X.D s τ) ∧
    ((ContDiffOn ℝ ∞ (Function.uncurry X.α) (univ ×ˢ Icc 0 S.T) ∧ ContDiffOn ℝ ∞ (Function.uncurry X.β) (univ ×ˢ Icc 0 S.T)) ∧
     ∀ k, 1 ≤ k → k ≤ m → ∀ p ∈ (univ : Set ℝ³) ×ˢ Icc 0 S.T, ‖iteratedFDerivWithin ℝ k (Function.uncurry X.α) (univ ×ˢ Icc 0 S.T) p‖ ≤ S.ε ^ (5 / 4 : ℝ) * G) ∧
    ((∀ v, X.Θ v 0 = 0) ∧ (∀ s τ y, X.Θ (s + L, τ) y = X.Θ (s, τ) y) ∧ (∀ v y, 15 / 32 * S.R ≤ ‖y‖ → X.Θ v y = 0) ∧ GPFilament.IsFieldSymbol w m (S.ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 S.T) S.R X.Θ) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ⟨h0, h1, h2, h3, h4, h5⟩

/-- A7: the properties of a stage, in the form in which the next step uses them. -/
theorem isStage {w : ℝ → ℝ} (hw : IsVortexProfile w) (L r₀ ρ₀ ρ₁ : ℝ) [Fact (0 < L)] (𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)) (b : ℝ → GPFilament.Background) (C₀ : ℕ → ℝ)
    (S : GPFilament.StageSetting) (m : ℕ) (G A : ℝ) (X : GPFilament.StageData) : GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X ↔
    GPFilament.IsStageBase w L r₀ ρ₁ 𝔾 b S m G A X ∧
    ((ContDiffOn ℝ ∞ (Function.uncurry X.U) (univ ×ˢ Icc 0 (S.c * S.T)) ∧ ContDiffOn ℝ ∞ (Function.uncurry X.χ) (univ ×ˢ Icc 0 (S.c * S.T))) ∧
     ∀ x, ∀ t ∈ Icc 0 (S.c * S.T), X.U x t = 0 → ∀ᶠ q in 𝓝[univ ×ˢ Icc 0 (S.c * S.T)] (x, t), Function.uncurry X.χ q = 1) ∧
    (let Γ : ℝ → ℝ → ℝ³ := fun s t ↦ (GPFilament.chartGeometry L b S.u S.gᵤ S.lamᵤ s t).1
     let γ : ℝ → ℝ → ℝ³ := fun s τ ↦ (GPFilament.chartGeometry L (fun τ ↦ b (S.c * τ)) X.z X.g X.lam s τ).1
     let H₁ : ℝ³ → ℝ → ℝ := fun x τ ↦ (GPFilament.cutResidual S.ε (S.c * S.T) X.χ X.U x (S.c * τ)).re
     let H₂ : ℝ³ → ℝ → ℝ := fun x τ ↦ (GPFilament.cutResidual S.ε (S.c * S.T) X.χ X.U x (S.c * τ)).im
     let F : ℝ³ → ℝ → ℝ := fun x τ ↦ GPFilament.cutSource S.ε (S.c * S.T) X.χ X.U x (S.c * τ)
     GPFilament.IsExteriorField L S.T S.c (2 / 3 * S.ϱ) Γ γ X.α X.β X.χ X.U ∧ GPFilament.IsExteriorWave L S.T S.ε (3 / 4 * S.ϱ) Γ γ X.α X.β H₁ H₂ X.a ∧
     ∃ B β₀ : ℝ, 0 ≤ B ∧ B ≤ S.ε ^ 2 * G ∧ B ≤ A * G ∧ 0 ≤ β₀ ∧ β₀ ≤ S.ε ^ 2 * G ∧ β₀ * B ≤ S.ε ^ 3 * A * G ∧ GPFilament.HasSlabBound S.T m β₀ X.β ∧ GPFilament.IsOuterWave S.ε S.T m A B (S.ε * A * G) F H₂ X.a X.b) ∧
    (∃ (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ), GPFilament.IsStagePhase L ρ₀ b C₀ S m X Φ βₐ ∧ GPFilament.IsStageField hw L b S X Φ βₐ X.U ∧
     (∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 S.T, ∀ y ∈ Metric.ball 0 S.R, X.χ (GPFilament.stagePoint L b S X v y) (S.c * v.2) = GPFilament.matchingCutoff 8 y) ∧
     GPFilament.IsFieldSymbol w m (S.ε ^ 2 * A * G) (-1) 0 (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ GPFilament.matchingCutoff 8 y * GPFilament.fieldResidual hw L b S X Φ βₐ X.U v y) ∧
     ∃ A' : ℝ, 0 ≤ A' ∧ A' ≤ 1 ∧ S.ε ^ 2 * A' ≤ A ∧
     GPFilament.IsSymbol m (S.ε ^ 4 * A' * G) 2 (univ ×ˢ Icc 0 S.T) (Metric.ball 0 S.R) (fun v y ↦ (GPFilament.cutResidual S.ε (S.c * S.T) X.χ X.U (GPFilament.stagePoint L b S X v y) (S.c * v.2)).im)) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, h2, h3⟩

/-- A7 (Lemma 6.4), first part of one step: the new curve. The states with the parameter `σ ∈ [0, A]` join the old curve to the new one. The defect of the curve equation changes by minus twice the
gradient of the new phase on the old curve, up to terms of size `ε A`. -/
theorem curve_step {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∀ m : ℕ, ∃ (m' p : ℕ) (C : ℝ), ∀ {S : GPFilament.StageSetting} {G A : ℝ} {X : GPFilament.StageData},
      GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m' G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ (X' : GPFilament.StageData) (gₛ : ℝ → ℝ × (Unit × ℝ) → ℝ) (lamₛ : ℝ × (Unit × ℝ) → ℝ) (Φ : ℝ → ℝ × (Unit × ℝ) → ℝ² → ℝ) (β : ℝ → ℝ × (Unit × ℝ) → ℝ),
        GPFilament.IsStageBase w L r₀ ρ₁ 𝔾 b S m (C * G ^ p) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧ X'.Θ = X.Θ ∧
        GPFilament.IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T) (X'.z - X.z) ∧ GPFilament.IsBoundedFamily m (fun _ ↦ C * S.c * A) (Icc 0 S.T) (fun s ↦ derivWithin ((X'.z - X.z) s) (Icc 0 S.T)) ∧
        let K : Set (ℝ × (Unit × ℝ)) := Icc 0 S.T ×ˢ (univ ×ˢ Icc 0 A)
        let 𝒢 := GPFilament.turnedGeometry L S.n (fun v : ℝ × (Unit × ℝ) ↦ b (S.c * v.1)) (fun s v ↦ X.z s v.1 + (v.2.2 / A) • (X'.z s v.1 - X.z s v.1)) gₛ lamₛ
        let γ : ℝ → ℝ × (Unit × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).1
        let e₁ : ℝ → ℝ × (Unit × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).2.1
        let e₂ : ℝ → ℝ × (Unit × ℝ) → ℝ³ := fun s v ↦ (𝒢 s v).2.2
        let f : ℝ → ℝ × (Unit × ℝ) → ℝ² := fun s v ↦ GPFilament.curveDefect w L (lamₛ v) S.ε (S.δ / S.ε) (γ · v) (e₁ · v) (e₂ · v) (fun s ↦ S.c⁻¹ • fderivWithin ℝ (γ s) K v (1, 0)) s
        (∀ τ ∈ Icc 0 S.T, (lamₛ (τ, ((), 0)) = X.lam τ ∧ lamₛ (τ, ((), A)) = X'.lam τ) ∧ ∀ s, 𝒢 s (τ, ((), 0)) = GPFilament.stageGeometry L b S X s τ ∧ 𝒢 s (τ, ((), A)) = GPFilament.stageGeometry L b S X' s τ) ∧
        GPFilament.IsTubeFamily L m M m₀ K lamₛ γ e₁ e₂ ∧ (∀ h ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × (Unit × ℝ) → ℝ³)), GPFilament.IsBoundedFamily m M K fun s v ↦ S.c⁻¹ • fderivWithin ℝ (h s) K v (1, 0)) ∧
        GPFilament.IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β ∧ (∀ k ≤ m, GPFilament.IsPhaseBounded L ρ₀ k (C₀ k) K lamₛ γ e₁ e₂ Φ β) ∧
        GPFilament.IsBoundedFamily m (fun _ ↦ C * G ^ p * S.ε * A) (Icc 0 S.T) fun s τ ↦ f s (τ, ((), A)) - f s (τ, ((), 0)) +
          (2 : ℝ) • GPFilament.normalComponents (e₁ · (τ, ((), 0))) (e₂ · (τ, ((), 0))) s (gradient (X.a · τ) (γ s (τ, ((), 0)))) :=
  GPFilament.curve_step hw hT₀ h𝔾 hb hc₀

/-- L8 (`linear-eq-liftbounds`): the size of the lifts. The mass and the derivative along the filament cost a logarithm. -/
theorem lift_energy {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ C, ∀ d ∈ Ioc (0 : ℝ) 1, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
    GPFilament.IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Function.Periodic a B.L →
      ∫ x, ‖B.lift t a x‖ ^ 2 ≤ C * |Real.log B.ε| * B.coeffSq a ∧ B.transverseEnergy t w (B.lift t a) ≤ C * B.coeffSq a ∧
        B.longForm t (B.lift t a) ≤ C * |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.ε ^ 2 * B.coeffSq a) :=
  GPFilament.lift_energy hw K P

/-- A7 (Lemma 6.4): the residual in the tube when the curve moves along a family with the parameter `σ' ∈ [0, A]`, while the outer factor `e^μ` is a fixed function in space and the correction `Θ` a
fixed function of the coordinates. The change is `i ε DW` of the change of the curve defect, up to terms of size `ε² A`. The background at the end is small again. -/
theorem tube_comparison {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M C₀ : ℕ → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ d > 0, ∀ n : ℕ, ∃ (n' q : ℕ) (C : ℝ), ∀ {ε a R R₁ T G A : ℝ} {K : Set P} {lam : ℝ × (P × ℝ) → ℝ} {γ e₁ e₂ : ℝ → ℝ × (P × ℝ) → ℝ³} {Φ : ℝ → ℝ × (P × ℝ) → ℝ² → ℝ} {β : ℝ → ℝ × (P × ℝ) → ℝ}
      {𝒯₀ 𝒯₁ : GPFilament.TubeCoefficients (ℝ × P)} {μ : ℝ × (ℝ × (P × ℝ)) → ℝ² → ℂ} {Θ : ℝ × (ℝ × P) → ℝ² → ℂ},
      let S : Set (ℝ × P) := Icc 0 T ×ˢ K
      let S' : Set (ℝ × (P × ℝ)) := Icc 0 T ×ˢ (K ×ˢ Icc 0 A)
      let ι : ℝ → ℝ × (ℝ × P) → ℝ × (ℝ × (P × ℝ)) := fun σ v ↦ (v.1, (v.2.1, (v.2.2, σ)))
      0 < T → 0 < A → A ≤ 1 → ε ≤ 1 / 2 → |Real.log ε| ≤ G → R ≤ R₁ → ε * R₁ ≤ d → a = 1 ∨ a = ε * |Real.log ε| / √2 → GPFilament.IsStageScale G ε R S → Convex ℝ K → UniqueDiffOn ℝ K → C * G ^ q * ε ≤ 1 →
      GPFilament.IsTubeFamily L n' M m S' lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × (P × ℝ) → ℝ³)), GPFilament.IsBoundedFamily n' M S' fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) S' v (1, 0)) →
      GPFilament.IsRelativePhase L ρ₀ S' γ e₁ e₂ Φ β → GPFilament.IsPhaseBounded L ρ₀ n' (C₀ n') S' lam γ e₁ e₂ Φ β →
      GPFilament.IsCurveOperator ε a R T K (fun s v ↦ γ s (v.1, (v.2, 0))) (fun s v ↦ e₁ s (v.1, (v.2, 0))) (fun s v ↦ e₂ s (v.1, (v.2, 0))) 𝒯₀ →
      GPFilament.IsCurveOperator ε a R T K (fun s v ↦ γ s (v.1, (v.2, A))) (fun s v ↦ e₁ s (v.1, (v.2, A))) (fun s v ↦ e₂ s (v.1, (v.2, A))) 𝒯₁ →
      ContDiffOn ℝ ∞ (Function.uncurry μ) ((univ ×ˢ S') ×ˢ Metric.ball 0 R) → GPFilament.IsSymbol n' (ε ^ 2 * G) 0 (univ ×ˢ S') (Metric.ball 0 R) (fun v y ↦ (μ v y).re) →
      (∀ j, GPFilament.IsSymbol n' (ε ^ 2 * G) 0 (univ ×ˢ S') (Metric.ball 0 R) (GPFilament.normalDeriv j μ)) → GPFilament.IsSymbol n' (ε * G) 0 (univ ×ˢ S') (Metric.ball 0 R) (GPFilament.alongDeriv μ) →
      (∀ u, ‖u‖ ≤ 1 → GPFilament.IsSymbol n' (ε * G) 0 (univ ×ˢ S') (Metric.ball 0 R) (GPFilament.paramDeriv S' u μ)) → GPFilament.IsFieldSymbol w n' (ε ^ 2 * G) 0 0 (univ ×ˢ S) R Θ →
      let κ : ℝ → ℝ × (ℝ × P) → ℝ² → ℂ := fun σ v y ↦ GPFilament.innerExponent w ε R Φ β (ι σ v) y + μ (ι σ v) y
      let Ξ : ℝ → ℝ × (ℝ × P) → ℝ² → ℂ := fun σ v y ↦ GPFilament.cutProfile R (GPFilament.innerCorrection hw L ε R₁ lam γ e₁ e₂) (ι σ v) y + Θ v y
      let f : ℝ → ℝ × (ℝ × P) → ℝ² := fun σ v ↦ let p : ℝ × (P × ℝ) := (ι σ v).2
        GPFilament.curveDefect w L (lam p) ε R₁ (γ · p) (e₁ · p) (e₂ · p) (fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) S' p (1, 0)) v.1
      GPFilament.IsSmallBackground w n (C * G ^ q) ε S R (κ 0) (Ξ 0) ∧ GPFilament.IsSmallBackground w n (C * G ^ q) ε S R (κ A) (Ξ A) ∧
        GPFilament.IsFieldSymbol w n (C * G ^ q * ε ^ 2 * A) (-1) 0 (univ ×ˢ S) R fun v y ↦
          GPFilament.stageResidual w 𝒯₁ S (κ A) (Ξ A) v y - GPFilament.stageResidual w 𝒯₀ S (κ 0) (Ξ 0) v y - Complex.I * ε * fderiv ℝ (GLSolvability.vortex w) y (f A v - f 0 v) :=
  GPFilament.tube_comparison hw hL hm M C₀ hρ₀

/-- A3: a correction in two parts: the first of the size `B`, which decays like `r⁻²`, the second of the size `ε B`, with a phase that grows at most like `r`. -/
theorem isSplitSymbol {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (w : ℝ → ℝ) (m : ℕ) (B ε : ℝ) (K : Set Q) (R : ℝ) (Ψ : Q → ℝ² → ℂ) : GPFilament.IsSplitSymbol w m B ε K R Ψ ↔
  ∃ Φ₁ Φ₂ : Q → ℝ² → ℂ, (∀ v ∈ K, ∀ y, Ψ v y = Φ₁ v y + Φ₂ v y) ∧ GPFilament.IsFieldSymbol w m B (-2) (-2) K R Φ₁ ∧ GPFilament.IsFieldSymbol w m (ε * B) 1 0 K R Φ₂ := Iff.rfl

/-- A3 (Lemma 6.2 (b)) with the two parts of the correction. -/
theorem radiative_batch_split {w : ℝ → ℝ} (hw : IsVortexProfile w) {J : ℕ} (hJ : 2 ≤ J) (m : ℕ) : ∃ (m' q : ℕ) (C : ℝ),
    ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R A : ℝ} {𝒯 : GPFilament.TubeCoefficients P} {κ Ξ : ℝ × P → ℝ² → ℂ} {c : ℝ × P → ℝ},
      GPFilament.IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → 0 ≤ A → A ≤ 1 → GPFilament.IsSmallOperator m' G ε K R 𝒯 → GPFilament.IsSmallBackground w m' G ε K R κ Ξ →
      GPFilament.IsSymbol m' (A * G) 0 (univ ×ˢ K) univ (fun v (_ : ℝ²) ↦ c v) →
      GPFilament.IsFieldSymbol w m' (ε ^ 2 * A * G) (-1) 0 (univ ×ˢ K) R (fun v y ↦ GPFilament.stageResidual w 𝒯 K κ Ξ v y -
        Complex.I * GLSolvability.vortex w y * (Complex.I * (√2 * ε * c v * (1 - w ‖y‖ ^ 2) : ℝ))) →
      ∃ Φ : ℝ × P → ℝ² → ℂ, ContDiffOn ℝ ∞ (Function.uncurry Φ) ((univ ×ˢ K) ×ˢ univ) ∧ (∀ v, Φ v 0 = 0) ∧
        (∀ u, GPFilament.IsStagePeriodic 𝒯 K R u κ Ξ → ∀ s, ∀ q ∈ K, ∀ y, Φ (s + u, q) y = Φ (s, q) y) ∧
        GPFilament.IsSplitSymbol w m (C * G ^ q * ε * A) ε (univ ×ˢ K) R Φ ∧ GPFilament.IsSplitSymbol w m (C * G ^ q * ε * A) ε (univ ×ˢ K) R (GPFilament.cutProfile R Φ) ∧
        GPFilament.IsFieldSymbol w m (C * G ^ q * ε ^ (J + 1) * A) (J - 2) (J - 1) (univ ×ˢ K) R (GPFilament.stageResidual w 𝒯 K κ fun v y ↦ Ξ v y + GPFilament.cutProfile R Φ v y) :=
  GPFilament.radiative_batch_split hw hJ m

/-- The bound of the sum of the two parts, in the form of `HasBatch`. -/
theorem IsSplitSymbol.sum {w : ℝ → ℝ} (m : ℕ) : ∃ C : ℝ, ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P} {G ε R B : ℝ} {Ψ : ℝ × P → ℝ² → ℂ},
    GPFilament.IsStageScale G ε R K → 0 ≤ B → GPFilament.IsSplitSymbol w m B ε (univ ×ˢ K) R Ψ → GPFilament.IsFieldSymbol w m (C * G * B) 0 (-1) (univ ×ˢ K) R Ψ :=
  GPFilament.IsSplitSymbol.sum m

/-- A9: an outer function that is smooth on the slab, with bounds of every order. No size is recorded. -/
theorem isOuterRegular (T : ℝ) (f : ℝ³ → ℝ → ℝ) : GPFilament.IsOuterRegular T f ↔
    (ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Icc 0 T)) ∧
    (∀ k, ∃ A, GPFilament.HasSlabBound T k A f ∧ (∀ j, GPFilament.HasSobolevBound T k A (GPFilament.slabDeriv f j)) ∧ GPFilament.HasSobolevBound T k A (GPFilament.slabRate T f)) := by
  constructor <;> exact fun ⟨h0, h1⟩ ↦ ⟨h0, h1⟩

/-- A9: at fixed `ε` all derivatives of the wave and of the field of a stage are bounded, those of the residual are square integrable, and the field has finite energy. -/
theorem stage_regular {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ (N : ℕ → ℝ) (ρ₀ : ℝ) (C₀ : ℕ → ℝ), ∃ d > 0, ∃ (m : ℕ), ∀ {S : GPFilament.StageSetting} {G A : ℝ} {X : GPFilament.StageData}, S.ϱ ≤ d → S.δ ≤ d → 0 < A →
      GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X → GPFilament.IsOuterRegular S.T X.α → GPFilament.IsOuterRegular S.T X.β → (∀ k, ∃ B, GPFilament.HasSobolevBound S.T k B X.β) →
        GPFilament.IsOuterRegular S.T X.a ∧ GPFilament.IsOuterRegular S.T X.b ∧ (∀ k, ∃ B, GPFilament.HasSobolevBound S.T k B X.b) ∧ GPFilament.IsSlabBounded T₀ X.U ∧ GPFilament.IsSlabSobolev T₀ (GPFilament.gpResidual S.ε T₀ X.U) ∧
        ∀ t ∈ Icc 0 T₀, MeasureTheory.MemLp (fderiv ℝ (X.U · t)) 2 ∧ MeasureTheory.MemLp (fun x ↦ 1 - ‖X.U x t‖ ^ 2) 2 :=
  GPFilament.stage_regular hw hT₀ h𝔾 hb hc₀

/-- L6: the properties of the curve, the phase `Θ` and `μ = log (v/W)` in the tube of radius `8 d/ε`. They do not depend on the velocity field `Y` and the gauge `θ`. The tangential velocity is
`O(1/|log ε|)`, and `μ` is real for `r ≥ 19 d/(4 ε)`. -/
theorem isTubeBackground (w : ℝ → ℝ) (K : ℝ) (P : ℕ) (B : GPFilament.FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ) (t : ℝ) : GPFilament.IsTubeBackground w K P B μ t ↔
    GPFilament.IsMovingTube K B ∧
    (B.L ≤ K ∧ 1 ≤ B.r₁ ∧ B.r₁ ≤ K ∧ t ∈ Icc 0 B.T) ∧
    (GPFilament.speed B.γ t ∈ Icc K⁻¹ K) ∧
    (∀ f ∈ ({B.γ, B.e₁, B.e₂} : Set (ℝ → ℝ → ℝ³)), ∀ k ≤ 4, ∀ q ≤ 2, ∀ s, ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 B.T) t‖ ≤ K) ∧
    (∀ s, |⟪derivWithin (B.γ s) (Icc 0 B.T) t, deriv (B.γ · t) s⟫_ℝ| ≤ K * |Real.log B.ε|⁻¹) ∧
    (ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.Θ p.1.1 p.1.2 p.2) ((univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ×ˢ Icc 0 B.T) ∧
      ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ B.v p.1.1 p.1.2 p.2) ((univ ×ˢ Metric.ball 0 (8 * B.d / B.ε)) ×ˢ Icc 0 B.T) ∧
      ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ μ p.1.1 p.1.2 p.2) ((univ ×ˢ {y | B.r₁ / 2 < ‖y‖ ∧ ‖y‖ < 8 * B.d / B.ε}) ×ˢ Icc 0 B.T)) ∧
    (∀ τ ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), B.V (B.point τ s y) τ = Complex.exp (Complex.I * B.Θ s y τ) * B.v s y τ ∧
      (B.r₁ / 2 < ‖y‖ → B.v s y τ = GLSolvability.vortex w y * Complex.exp (μ s y τ)) ∧ (19 / 4 * B.d / B.ε ≤ ‖y‖ → (μ s y τ).im = 0)) ∧
    (∀ τ ∈ Icc 0 B.T, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), Function.Periodic (fun s ↦ B.Θ s y τ) B.L) ∧
    (∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y ∈ Metric.closedBall (0 : ℝ²) (2 * B.r₁),
      max ‖GPFilament.tubeJet B.T (fun s y t ↦ B.v s y t - GLSolvability.vortex w y) i k q s y t‖ (if i = 0 then 0 else ‖GPFilament.tubeJet B.T B.Θ i k q s y t‖) ≤
      if q ≤ 1 then K * B.ε * |Real.log B.ε| else B.ε ^ (1 / 8 : ℝ)) ∧
    (∀ i k q, 1 ≤ i → i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε → ‖GPFilament.tubeJet B.T B.Θ i k q s y t‖ ≤
      if q ≤ 1 then K * B.ε * (if i = 1 then 1 + |Real.log (B.ε * ‖y‖)| else ‖y‖ ^ (1 - i : ℝ)) else B.ε ^ (1 / 8 : ℝ)) ∧
    (∀ k q, k ≤ 3 → q ≤ 2 → 1 ≤ k + q → ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (8 * B.d / B.ε), ‖GPFilament.tubeJet B.T B.Θ 0 k q s y t‖ ≤ if q ≤ 1 then K else B.ε ^ (-7 / 8 : ℝ)) ∧
    (∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s, ∀ y : ℝ², B.r₁ ≤ ‖y‖ → ‖y‖ < 8 * B.d / B.ε → ‖GPFilament.tubeJet B.T μ i k q s y t‖ ≤
      K * B.ε * (1 + Real.log ‖y‖) ^ P * ‖y‖ ^ (-1 - i : ℝ) + B.ε ^ (15 / 8 : ℝ) * ‖y‖ ^ (-i : ℝ)
      + if q = 0 then 0 else B.ε ^ (17 / 8 - q : ℝ) * (‖y‖ ^ (-2 - i : ℝ) + if i = 0 then 1 else B.ε * ‖y‖ ^ (1 - i : ℝ))) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ ↦ ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- L6: the modulus and the phase of the background at a distance at least `23 d/(4 ε)` from the filament. Each derivative in the variable `X` gains a factor `ε`. -/
theorem isOuterBackground (K : ℝ) (B : GPFilament.FilamentData) (t : ℝ) : GPFilament.IsOuterBackground K B t ↔
    (∀ x, 23 / 4 * B.d / B.ε ≤ B.dist t x → B.V x t ≠ 0 ∧ ∀ i ≤ 2, ∀ q ≤ 2,
      ‖iteratedFDeriv ℝ i (fun x ↦ iteratedDerivWithin q (fun t ↦ Real.log ‖B.V x t‖) (Icc 0 B.T) t) x‖ ≤ B.ε ^ (i + (if q = 0 then 15 / 8 else 17 / 8 - q) : ℝ)) ∧
    (∀ x, 23 / 4 * B.d / B.ε ≤ B.dist t x → ∀ u : ℝ³, ∀ i ≤ 1, ∀ q ≤ 1,
      ‖iteratedFDeriv ℝ i (fun x ↦ iteratedDerivWithin q (fun t ↦ GPFilament.phaseSlope (B.V · t) x u) (Icc 0 B.T) t) x‖ ≤ K * B.ε ^ (i + 1) * ‖u‖) ∧
    (∀ x, 23 / 4 * B.d / B.ε ≤ B.dist t x → |⟪Complex.I * B.V x t, derivWithin (B.V x) (Icc 0 B.T) t⟫_ℝ| ≤ K * ‖B.V x t‖ ^ 2) := by
  constructor <;> exact fun ⟨h0, h1, h2⟩ ↦ ⟨h0, h1, h2⟩

/-- L6: the velocity field `Y` moves the points of the tube of radius `5 d/ε` with fixed coordinates and is zero from `13 d/(2 ε)` on. The gauge `θ` is the rate of `Θ` in the tube of radius `5 d/ε`,
and the rate of the phase of `V` along `Y` from `19 d/(4 ε)` on. -/
theorem isGaugeBackground (K : ℝ) (B : GPFilament.FilamentData) (t : ℝ) : GPFilament.IsGaugeBackground K B t ↔
    ((∀ i : Fin 3, GPFilament.IsSlabBounded B.T fun x t ↦ ((B.Y x t i : ℝ) : ℂ)) ∧ GPFilament.IsSlabBounded B.T fun x t ↦ ((B.θ x t : ℝ) : ℂ)) ∧
    (∀ τ ∈ Icc 0 B.T, ∀ s, ∀ y ∈ Metric.ball (0 : ℝ²) (5 * B.d / B.ε), HasDerivWithinAt (fun τ ↦ B.point τ s y) (B.Y (B.point τ s y) τ) (Icc 0 B.T) τ ∧
      B.θ (B.point τ s y) τ = derivWithin (B.Θ s y) (Icc 0 B.T) τ) ∧
    (∀ x, (∀ i ≤ 2, ‖iteratedFDeriv ℝ i (B.Y · t) x‖ ≤ K * B.ε ^ (i - 1 : ℝ)) ∧ ∀ i ≤ 1, ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (B.Y x) (Icc 0 B.T) t) x‖ ≤ K * B.ε ^ (i - 1 : ℝ)) ∧
    (∀ τ ∈ Icc 0 B.T, ∀ x, 13 / 2 * B.d / B.ε ≤ B.dist τ x → B.Y x τ = 0) ∧
    (∀ x, |B.θ x t| ≤ K ∧ ‖fderiv ℝ (B.θ · t) x‖ ≤ K * B.ε * |Real.log B.ε| ∧ (B.dist t x ≤ 4 * B.r₁ → |derivWithin (B.θ x) (Icc 0 B.T) t| ≤ B.ε⁻¹)) ∧
    (∀ τ ∈ Icc 0 B.T, ∀ x, 19 / 4 * B.d / B.ε ≤ B.dist τ x → GPFilament.phaseMotion B.T B.V B.Y B.θ x τ = 0) := by
  constructor <;> exact fun ⟨h0, h1, h2, h3, h4, h5⟩ ↦ ⟨h0, h1, h2, h3, h4, h5⟩

/-- A7 (Lemma 6.4), second part of one step: the wave is inserted, the curve moves, and a batch of `J` inner corrections removes the residual in the tube. Every field with the new form in the tube has
the small residual. -/
theorem tube_step {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∃ d > 0, ∀ (J m : ℕ), 2 ≤ J → ∃ (m' p : ℕ) (C : ℝ), ∀ {S : GPFilament.StageSetting} {G A : ℝ} {X : GPFilament.StageData},
      S.δ ≤ d → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m' G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ (X' : GPFilament.StageData) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ),
        GPFilament.IsStageBase w L r₀ ρ₁ 𝔾 b S m (C * G ^ p) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧
        GPFilament.IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T) (X'.z - X.z) ∧ GPFilament.IsBoundedFamily m (fun _ ↦ C * S.c * A) (Icc 0 S.T) (fun s ↦ derivWithin ((X'.z - X.z) s) (Icc 0 S.T)) ∧
        GPFilament.IsSplitSymbol w m (C * G ^ p * S.ε * A) S.ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ X'.Θ v y - X.Θ v y) ∧ GPFilament.IsStagePhase L ρ₀ b C₀ S m X' Φ βₐ ∧
        GPFilament.IsSmallBackground w m (C * G ^ p) S.ε (Icc 0 S.T) S.R (GPFilament.stageExponent w L b S X' Φ βₐ) (GPFilament.stageCorrection hw L b S X') ∧
        ∀ V : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (Function.uncurry V) (univ ×ˢ Icc 0 (S.c * S.T)) → GPFilament.IsStageField hw L b S X' Φ βₐ V →
          GPFilament.IsFieldSymbol w m (C * G ^ p * S.ε ^ (J + 1) * A) (J - 2) (J - 1) (univ ×ˢ Icc 0 S.T) S.R (GPFilament.fieldResidual hw L b S X' Φ βₐ V) :=
  GPFilament.tube_step hw hT₀ h𝔾 hb hc₀

/-- L8 (`linear-eq-betaderivative`, `linear-eq-twoprojections`, `linear-eq-auxX`): the two projections to the translations. The auxiliary coefficients `β` come from the measurements in the core,
the symplectic ones, `b`, from the equation. The field `u` is `h` without its auxiliary translation. -/
theorem compare_projections {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}, GPFilament.IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h →
      let β := B.coreCoeff t w χ h
      let b := B.symplecticCoeff t h
      let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
      let E := B.transverseEnergy t w u
      (∀ a ∈ ({β, b} : Set (ℝ → ℝ²)), ContDiff ℝ ∞ a ∧ Function.Periodic a B.L) ∧ GPFilament.IsSobolevSmooth u ∧ (∀ j s, B.coreMoment t w χ u j s = 0) ∧ B.farForm t u = B.farForm t h ∧
        B.coeffSq (fun s ↦ β s - b s) ≤ C * |Real.log B.ε| * (E + B.farForm t h) ∧
        B.coeffSq (fun s ↦ B.ε • deriv β s) ≤ C * (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + E)) ∧
        B.auxEnergy t w u ≤ C * (E + |Real.log B.ε| * B.longForm t h + B.c * B.coeffSq β + B.c ^ 2 * ∫ x, ‖h x‖ ^ 2) :=
  GPFilament.compare_projections hw hχ hχ₀ hχ₁ hχ₂ K P

/-- A6, the slow part: the curve of the first stage and the field in its tube. The states `u₀` solve the curve equation, the states `u` solve it with a slow forcing `r` of size `ε`, which removes the
translation moments of the residual. Then a batch of `J` slow corrections makes the residual in the tube small. The time is `t`. -/
theorem seed_curve {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ (J m : ℕ), 2 ≤ J → ∃ (p : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∃ (u u₀ r : ℝ → ℝ → ℝ² × ℝ) (gᵤ g₀ : ℝ → ℝ → ℝ) (lamᵤ lam₀ : ℝ → ℝ) (n : ℤ) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (Θ : ℝ × ℝ → ℝ² → ℂ),
          let S : GPFilament.StageSetting := ⟨ε, T₀ / (ε * |Real.log ε| / √2), ϱ, δ, u, r, gᵤ, lamᵤ, n⟩
          let G : ℝ := C * |Real.log ε| ^ p
          let 𝒢 := GPFilament.turnedGeometry L n b u gᵤ lamᵤ
          let γ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).1
          let e₁ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).2.1
          let e₂ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).2.2
          let Y : ℝ × ℝ → ℝ² → ℝ³ := fun v y ↦ GPFilament.tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
          let κ : ℝ × ℝ → ℝ² → ℂ := GPFilament.innerExponent w ε S.R Φ βₐ
          let Ξ : ℝ × ℝ → ℝ² → ℂ := fun v y ↦ GPFilament.cutProfile S.R (GPFilament.innerCorrection hw L ε (δ / ε) lamᵤ γ e₁ e₂) v y + Θ v y
          GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S ∧ (∀ s, ∀ t ∈ Icc 0 T₀, GPFilament.chartDefect L 1 |Real.log ε|⁻¹ (GPFilament.coreConstant w (δ / ε)) T₀ 𝔾 b u gᵤ lamᵤ 0 s t = r s t) ∧
          (∀ s, u₀ s 0 = 0 ∧ u s 0 = 0) ∧ GPFilament.IsGraphFamily L r₀ (Icc 0 T₀) u₀ ∧ GPFilament.IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ ∧
          (∀ s, ∀ t ∈ Icc 0 T₀, GPFilament.chartDefect L 1 |Real.log ε|⁻¹ (GPFilament.coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) ∧ GPFilament.IsBoundedFamily m (fun _ ↦ C * |Real.log ε| ^ p * ε) (Icc 0 T₀) (u - u₀) ∧
          GPFilament.IsTubeFamily L m M m₀ (Icc 0 T₀) lamᵤ γ e₁ e₂ ∧ GPFilament.IsRelativePhase L ρ₀ (Icc 0 T₀) γ e₁ e₂ Φ βₐ ∧ (∀ k ≤ m, GPFilament.IsPhaseBounded L ρ₀ k (C₀ k) (Icc 0 T₀) lamᵤ γ e₁ e₂ Φ βₐ) ∧
          (∀ v, Θ v 0 = 0) ∧ (∀ s t y, Θ (s + L, t) y = Θ (s, t) y) ∧ (∀ v y, 15 / 32 * S.R ≤ ‖y‖ → Θ v y = 0) ∧ GPFilament.IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ ∧
          GPFilament.IsSmallBackground w m G ε (Icc 0 T₀) S.R κ Ξ ∧
          ∀ V : ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (Function.uncurry V) (univ ×ˢ Icc 0 T₀) →
            (∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 T₀, ∀ y ∈ Metric.ball 0 S.R, V (Y v y) v.2 = Complex.exp (κ v y) * GPFilament.innerFactor w (Ξ v) y) →
            GPFilament.IsFieldSymbol w m (G * ε ^ (J + 1)) (J - 3) (J - 1) (univ ×ˢ Icc 0 T₀) S.R (fun v y ↦ GPFilament.gpResidual ε T₀ V (Y v y) v.2 / Complex.exp (κ v y + GPFilament.logPart w (Ξ v) y)) :=
  GPFilament.seed_curve hw hT₀ h𝔾 hb hflow hc₀

/-- A7 (Lemma 6.4): one step of the iteration. The wave is inserted, the curve moves, a batch of inner corrections removes the residual in the tube, and the next wave has the size `ε^(1/4) A`. -/
theorem improve_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) → ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ m : ℕ, ∃ (m' p : ℕ) (C : ℝ), ∀ {S : GPFilament.StageSetting} {G A : ℝ} {X : GPFilament.StageData},
      S.ϱ = ϱ → S.δ ≤ d → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m' G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m' G A X →
      ∃ X' : GPFilament.StageData, GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m (C * G ^ p) (S.ε ^ (1 / 4 : ℝ) * A) X' ∧ X'.α = X.α + X.a ∧ X'.β = X.β + X.b ∧
        GPFilament.IsBoundedFamily m (fun _ ↦ C * A) (Icc 0 S.T) (X'.z - X.z) ∧
        GPFilament.IsSplitSymbol w m (C * G ^ p * S.ε * A) S.ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ X'.Θ v y - X.Θ v y) :=
  GPFilament.improve_stage hw hT₀ h𝔾 hb hc₀

/-- A6: the first stage of the iteration, with a wave of the size `ε^(5/4)`. Its curve is close to the curve `u₀` of the corrected law. -/
theorem second_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ m : ℕ, ∃ (p : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∃ (S : GPFilament.StageSetting) (X : GPFilament.StageData) (u₀ : ℝ → ℝ → ℝ² × ℝ) (g₀ : ℝ → ℝ → ℝ) (lam₀ : ℝ → ℝ), S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m (C * |Real.log ε| ^ p) S ∧
          GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m (C * |Real.log ε| ^ p) (ε ^ (5 / 4 : ℝ)) X ∧ X.α = 0 ∧ X.β = 0 ∧
          (∃ Θ₀ : ℝ × ℝ → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ y, X.Θ (s, τ) y = Θ₀ (s, S.c * τ) y) ∧ GPFilament.IsFieldSymbol w m (ε ^ 2 * (C * |Real.log ε| ^ p)) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ₀) ∧
          (∀ s, u₀ s 0 = 0 ∧ S.u s 0 = 0) ∧ GPFilament.IsGraphFamily L r₀ (Icc 0 T₀) u₀ ∧ GPFilament.IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ ∧
          (∀ s, ∀ t ∈ Icc 0 T₀, GPFilament.chartDefect L 1 |Real.log ε|⁻¹ (GPFilament.coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) ∧ GPFilament.IsBoundedFamily m (fun _ ↦ C * |Real.log ε| ^ p * ε) (Icc 0 T₀) (S.u - u₀) :=
  GPFilament.second_stage hw hT₀ h𝔾 hb hflow hc₀

/-- A8: the orders of the stages. If a step from the order `F n` with the constant `G` gives the order `n` with the constant `C n * G ^ p n`, then for each number `K` of steps and each final order `m`
there are orders for all stages, and for small `ε` every step is admissible. The constants of all stages are at most a power of `|log ε|`. -/
theorem stage_orders (F p : ℕ → ℕ) {C : ℕ → ℝ} (hC : ∀ n, 1 ≤ C n) (p₀ : ℕ → ℕ) {C₀ : ℕ → ℝ} (hC₀ : ∀ n, 1 ≤ C₀ n) (K m : ℕ) :
    ∃ μ : ℕ → ℕ, (∀ k ≤ K, m ≤ μ k) ∧ (∀ k < K, F (μ (k + 1)) ≤ μ k ∧ μ (k + 1) ≤ μ k) ∧ ∃ (q : ℕ) (D : ℝ), 1 ≤ D ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ G : ℕ → ℝ, G 0 = C₀ (μ 0) * |Real.log ε| ^ p₀ (μ 0) ∧ (∀ k < K, G (k + 1) = C (μ (k + 1)) * G k ^ p (μ (k + 1)) ∧ G (k + 1) * ε ^ (1 / 4 : ℝ) ≤ 1) ∧
        ∀ k ≤ K, 1 ≤ G k ∧ G k ≤ D * |Real.log ε| ^ q ∧ ε * G k ≤ 1 :=
  GPFilament.stage_orders F p hC p₀ hC₀ K m

/-- A9: all stages of the iteration. The wave of the stage `k` has the size `ε^((k+5)/4)`. One constant, a power of `|log ε|`, bounds the logarithms in all stages. -/
theorem stage_induction {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₀ : ℕ → ℝ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ K m : ℕ, ∃ (p : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∃ (S : GPFilament.StageSetting) (X : ℕ → GPFilament.StageData) (u₀ : ℝ → ℝ → ℝ² × ℝ) (g₀ : ℝ → ℝ → ℝ) (lam₀ : ℝ → ℝ),
        let G : ℝ := C * |Real.log ε| ^ p
        let A : ℕ → ℝ := fun k ↦ ε ^ ((k + 5) / 4 : ℝ)
        S.ε = ε ∧ S.ϱ = ϱ ∧ S.δ = δ ∧ GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S ∧ (∀ k ≤ K, GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) ∧ (X 0).α = 0 ∧ (X 0).β = 0 ∧
        (∀ k < K, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b ∧ GPFilament.IsBoundedFamily m (fun _ ↦ G * A k) (Icc 0 S.T) ((X (k + 1)).z - (X k).z) ∧
          GPFilament.IsSplitSymbol w m (G * ε * A k) ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ (X (k + 1)).Θ v y - (X k).Θ v y)) ∧
        (∃ Θ₀ : ℝ × ℝ → ℝ² → ℂ, (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ y, (X 0).Θ (s, τ) y = Θ₀ (s, S.c * τ) y) ∧ GPFilament.IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ₀) ∧
        (∀ s, u₀ s 0 = 0 ∧ S.u s 0 = 0) ∧ GPFilament.IsGraphFamily L r₀ (Icc 0 T₀) u₀ ∧ GPFilament.IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ ∧
        (∀ s, ∀ t ∈ Icc 0 T₀, GPFilament.chartDefect L 1 |Real.log ε|⁻¹ (GPFilament.coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) ∧ GPFilament.IsBoundedFamily m (fun _ ↦ G * ε) (Icc 0 T₀) (S.u - u₀) :=
  GPFilament.stage_induction hw hT₀ h𝔾 hb hflow hc₀

/-- L6, first part: the curve of a stage and its relative phase in the slow time `t = c τ`. The state is a slow one plus `h` with `h = O(ε^(5/4))`, `h_τ = O(c ε^(5/4))`, so two derivatives in `t` are bounded. -/
theorem stage_slow {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∀ C₀ : ℕ → ℝ, ∃ M : ℕ → ℝ, ∀ n : ℕ, ∃ (m p : ℕ) (C : ℝ), ∀ {S : GPFilament.StageSetting} {G A : ℝ} {X : GPFilament.StageData},
      GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
        let 𝒢 := fun s t ↦ GPFilament.stageGeometry L b S X s (t / S.c)
        (∀ f ∈ ({fun s t ↦ (𝒢 s t).1, fun s t ↦ (𝒢 s t).2.1, fun s t ↦ (𝒢 s t).2.2} : Set (ℝ → ℝ → ℝ³)), ∀ k ≤ n, ∀ q ≤ 2, ∀ s, ∀ t ∈ Icc 0 T₀,
          ‖iteratedDerivWithin q (fun t ↦ iteratedDeriv k (f · t) s) (Icc 0 T₀) t‖ ≤ M n) ∧
        ∀ {Φ : ℝ → ℝ → ℝ² → ℝ} {βₐ : ℝ → ℝ → ℝ}, GPFilament.IsStagePhase L ρ₀ b C₀ S m X Φ βₐ →
          (∀ k ≤ n, ∀ q ≤ 2, 1 ≤ k + q → ∀ s, ∀ t ∈ Icc 0 T₀, |iteratedDerivWithin q (fun t ↦ iteratedDeriv k (fun s ↦ βₐ s (t / S.c)) s) (Icc 0 T₀) t| ≤ M n) ∧
          ∀ i k q, i + k ≤ n → q ≤ 2 → ∀ s, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ → ∀ t ∈ Icc 0 T₀,
            ‖GPFilament.tubeJet T₀ (fun s z t ↦ Φ s (t / S.c) z - βₐ s (t / S.c)) i k q s z t‖ ≤ M n * ‖z‖ ^ (1 - i : ℝ) * (if i ≤ 1 then 1 + |Real.log ‖z‖| else 1) :=
  GPFilament.stage_slow hw hT₀ h𝔾 hb hc₀

/-- A9: the field and the residual of a stage in the norms of the physical variables. Each derivative costs a factor `ε⁻¹`, also one in the time `t`. -/
theorem stage_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ, ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ n : ℕ, ∃ (m p : ℕ) (C : ℝ), ∀ {S : GPFilament.StageSetting} {G A : ℝ} {X : GPFilament.StageData}, S.ϱ = ϱ → S.δ ≤ d →
      0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
        ∀ t ∈ Icc 0 T₀, (∀ j ≤ n, GPFilament.hNorm n (fun x ↦ iteratedDerivWithin j (GPFilament.gpResidual S.ε T₀ X.U x) (Icc 0 T₀) t) ≤ C * G ^ p * A / S.ε ^ (n + j + 2)) ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k (X.U · t) x‖ ≤ C * G ^ p / S.ε ^ k :=
  GPFilament.stage_residual hw hT₀ h𝔾 hb hc₀

/-- L6 (Lemma 8.5): the sum of the outer amplitudes in the slow time `t`. A derivative in `t` costs `ε⁻¹`, but the parts that are not slow are small. The same holds for the derivatives along a bounded
velocity field `Y`. -/
theorem amplitude_time (K n : ℕ) (κ : ℝ) : ∃ C : ℝ, ∀ {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ r₀ ρ₀ ρ₁ : ℝ} [Fact (0 < L)] {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} {N C₀ : ℕ → ℝ} {b : ℝ → GPFilament.Background}
    {S : GPFilament.StageSetting} {m : ℕ} {G : ℝ} {X : ℕ → GPFilament.StageData}, n + 2 ≤ m → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → (∀ k ≤ K, GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (S.ε ^ ((k + 5) / 4 : ℝ)) (X k)) →
      (X 0).β = 0 → (∀ k < K, (X (k + 1)).β = (X k).β + (X k).b) → ∀ k ≤ K, let B : ℝ³ → ℝ → ℝ := fun x t ↦ (X k).β x (t / S.c)
        (∀ t ∈ Icc 0 T₀, ∀ x, ‖iteratedFDeriv ℝ n (B · t) x‖ ≤ C * G * S.ε ^ 2 ∧ ‖iteratedFDeriv ℝ n (fun x ↦ derivWithin (B x) (Icc 0 T₀) t) x‖ ≤ C * G * S.ε ^ (5 / 4 : ℝ) ∧
          ‖iteratedFDeriv ℝ n (fun x ↦ iteratedDerivWithin 2 (B x) (Icc 0 T₀) t) x‖ ≤ C * G * S.ε ^ (1 / 4 : ℝ)) ∧
        ∀ Y : ℝ³ → ℝ → ℝ³, ContDiffOn ℝ ∞ (Function.uncurry Y) (univ ×ˢ Icc 0 T₀) →
          (∀ i ≤ n + 1, ∀ t ∈ Icc 0 T₀, ∀ x, ‖iteratedFDeriv ℝ i (Y · t) x‖ ≤ κ ∧ ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (Y x) (Icc 0 T₀) t) x‖ ≤ κ) → ∀ t ∈ Icc 0 T₀, ∀ x,
            ‖iteratedFDeriv ℝ n (GPFilament.scalarMotion T₀ Y B · t) x‖ ≤ C * G * S.ε ^ (5 / 4 : ℝ) ∧ ‖iteratedFDeriv ℝ n (GPFilament.scalarMotion T₀ Y (GPFilament.scalarMotion T₀ Y B) · t) x‖ ≤ C * G * S.ε ^ (1 / 4 : ℝ) :=
  GPFilament.amplitude_time K n κ

/-- The objects of section 9 for a stage, in the time `t`: the field, the curve with its turned frame, and the phase at the curve, which is the axis phase plus the outer phase. -/
theorem stageTerminal (L : ℝ) (b : ℝ → GPFilament.Background) (S : GPFilament.StageSetting) (X : GPFilament.StageData) (βₐ : ℝ → ℝ → ℝ) : GPFilament.stageTerminal L b S X βₐ =
    { U := X.U
      Γ := fun s t ↦ (GPFilament.stageGeometry L b S X s (t / S.c)).1
      e₁ := fun s t ↦ (GPFilament.stageGeometry L b S X s (t / S.c)).2.1
      e₂ := fun s t ↦ (GPFilament.stageGeometry L b S X s (t / S.c)).2.2
      β := fun s t ↦ βₐ s (t / S.c) + X.α (GPFilament.stageGeometry L b S X s (t / S.c)).1 (t / S.c) } := rfl

/-- A10: a solution of the chart equation without forcing is the curve of the refined motion law. -/
theorem corrected_chart {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T₀ γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background} (hbc : ∀ t, (b t).c = (γ₀ · t))
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {u₀ : ℝ → ℝ → ℝ² × ℝ} {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ}, ContDiffOn ℝ ∞ (Function.uncurry u₀) (univ ×ˢ Icc 0 T₀) → (∀ s, u₀ s 0 = 0) →
      GPFilament.IsGraphFamily L r₁ (Icc 0 T₀) u₀ → GPFilament.IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ →
      (∀ s, ∀ t ∈ Icc 0 T₀, GPFilament.chartDefect L 1 |Real.log ε|⁻¹ (GPFilament.coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) →
        ∃ a : ℝ → ℝ → ℝ, GPFilament.SolvesRefinedLaw L T₀ δ ε w γ₀ (fun s t ↦ (GPFilament.chartGeometry L b u₀ g₀ lam₀ s t).1) a :=
  GPFilament.corrected_chart hγ₀ hw h𝔾 hbc hb hc₀

/-- A10: the curve of a stage in the time `t` is an embedded family with an oriented normal frame. Its derivatives are bounded, and it is close to the curve of the states `u₀`. -/
theorem terminal_curve {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∀ n : ℕ, ∃ (m p : ℕ) (C : ℝ), ∀ {ρ₀ : ℝ} {C₀ : ℕ → ℝ} {S : GPFilament.StageSetting} {G A : ℝ} {X : GPFilament.StageData} {u₀ : ℝ → ℝ → ℝ² × ℝ} {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ},
      0 < ρ₀ → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
      GPFilament.IsGraphFamily L r₀ (Icc 0 T₀) u₀ → GPFilament.IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ → GPFilament.IsBoundedFamily m (fun _ ↦ G * S.ε) (Icc 0 T₀) (S.u - u₀) →
        ∀ βₐ : ℝ → ℝ → ℝ, let D := GPFilament.stageTerminal L b S X βₐ
          IsEmbeddedFamily L T₀ D.Γ ∧ IsOrientedNormalFrame L T₀ D.Γ D.e₁ D.e₂ ∧ GPFilament.IsTubeFamily L n M m₀ (Icc 0 S.T) X.lam (fun s τ ↦ D.Γ s (S.c * τ)) (fun s τ ↦ D.e₁ s (S.c * τ)) (fun s τ ↦ D.e₂ s (S.c * τ)) ∧
            ∀ k ≤ n, ∀ t ∈ Icc 0 T₀, ∀ s, ‖iteratedDeriv k (fun s ↦ D.Γ s t - (GPFilament.chartGeometry L b u₀ g₀ lam₀ s t).1) s‖ ≤ C * G ^ p * S.ε :=
  GPFilament.terminal_curve hw hT₀ h𝔾 hb hc₀

/-- I8: the vortex with a small correction that vanishes at the origin has no other zero. -/
theorem innerFactor_eq_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) : ∃ c > 0, ∀ {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {K : Set Q} {B : ℝ} {Ξ : Q → ℝ² → ℂ}, B ≤ c →
    GPFilament.IsSymbol 1 B 0 K (Metric.ball 0 5) Ξ → (∀ v ∈ K, Ξ v 0 = 0) → ∀ v ∈ K, ∀ y, GPFilament.innerFactor w (Ξ v) y = 0 ↔ y = 0 :=
  GPFilament.innerFactor_eq_zero hw

/-- I8 (§5.1, §6.2): the inner field of a family of curves vanishes exactly on the curve. -/
theorem inner_factor {w : ℝ → ℝ} (hw : IsVortexProfile w) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M C₀ : ℕ → ℝ) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ d > 0, ∃ (q : ℕ) (C : ℝ), ∀ {ε R R₁ G : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³} {Φ : ℝ → P → ℝ² → ℝ} {β : ℝ → P → ℝ},
      ε ≤ 1 / 2 → |Real.log ε| ≤ G → R ≤ R₁ → ε * R₁ ≤ d → GPFilament.IsStageScale G ε R K → C * G ^ q * ε ≤ 1 → GPFilament.IsTubeFamily L 6 M m K lam γ e₁ e₂ → GPFilament.IsRelativePhase L ρ₀ K γ e₁ e₂ Φ β →
      GPFilament.IsPhaseBounded L ρ₀ 6 (C₀ 6) K lam γ e₁ e₂ Φ β → ∀ s, ∀ v ∈ K, ∀ y ∈ Metric.ball 0 R,
        Complex.exp (GPFilament.innerExponent w ε R Φ β (s, v) y) * GPFilament.innerFactor w (GPFilament.cutProfile R (GPFilament.innerCorrection hw L ε R₁ lam γ e₁ e₂) (s, v)) y = 0 ↔ y = 0 :=
  GPFilament.inner_factor hw hL hm M C₀ hρ₀

/-- A10: the field of a stage. It vanishes on the curve and is there, without the phase at the curve, the vortex up to `ε`. Its modulus is bounded below by that of the vortex. Away from the curve it has
nearly the modulus one, and the gradient of its phase is nearly the Biot–Savart field. -/
theorem terminal_field {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ, ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ n : ℕ, ∃ (m p : ℕ) (C : ℝ), ∀ {S : GPFilament.StageSetting} {G A : ℝ} {X : GPFilament.StageData}, S.ϱ = ϱ → S.δ ≤ d →
      0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
        ∃ βₐ : ℝ → ℝ → ℝ, let D := GPFilament.stageTerminal L b S X βₐ
          (ContDiffOn ℝ ∞ (Function.uncurry D.β) (univ ×ˢ Icc 0 T₀) ∧ ∀ t ∈ Icc 0 T₀, Function.Periodic (D.β · t) L ∧ ∀ k ≤ n, 1 ≤ k → ∀ s, |iteratedDeriv k (D.β · t) s| ≤ C * G ^ p) ∧
          (∀ t ∈ Icc 0 T₀, ∀ s, D.U (D.Γ s t) t = 0) ∧
          (∀ k ≤ n, ∀ t ∈ Icc 0 T₀, ∀ s, ∀ y : ℝ², ‖y‖ < S.R / 4 → ‖iteratedFDeriv ℝ k (fun z : ℝ × ℝ² ↦ D.profile S.ε z.1 t z.2 - GPFilament.vortex w z.2) (s, y)‖ ≤ C * G ^ p * S.ε * (1 + ‖y‖)) ∧
          (∀ t ∈ Icc 0 T₀, ∀ x, w (Metric.infDist x (range (D.Γ · t)) / S.ε) / 2 - C * G ^ p * S.ε ≤ ‖D.U x t‖) ∧
          ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ x, r ≤ Metric.infDist x (range (D.Γ · t)) →
            |‖D.U x t‖ - 1| + ‖fderiv ℝ (D.U · t) x - (Complex.I * D.U x t) • Complex.ofRealCLM.comp (innerSL ℝ (GPFilament.loopBiotSavart L (D.Γ · t) x))‖ ≤ C * G ^ p * S.ε / r ^ 3 :=
  GPFilament.terminal_field hw hT₀ h𝔾 hb hc₀

/-- L6: the curve and the field of the last stage in its tube. The constant `𝒦` and the power `P` are fixed before the number of steps. -/
theorem terminal_tube {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∀ C₀ : ℕ → ℝ, ∃ d₀ > 0, ∀ δ ∈ Ioc 0 d₀, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ (𝒦 : ℝ) (P : ℕ), ∀ K : ℕ, ∃ m : ℕ, ∀ (p : ℕ) (C : ℝ), ∃ ε₀ > 0,
      ∀ {S : GPFilament.StageSetting} {X : ℕ → GPFilament.StageData} {Θ₀ : ℝ × ℝ → ℝ² → ℂ},
        let G : ℝ := C * |Real.log S.ε| ^ p
        let A : ℕ → ℝ := fun k ↦ S.ε ^ ((k + 5) / 4 : ℝ)
        S.ε < ε₀ → S.ϱ = ϱ → S.δ = δ → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → (∀ k ≤ K, GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) → (X 0).α = 0 → (X 0).β = 0 →
        (∀ k < K, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b ∧
          GPFilament.IsSplitSymbol w m (G * S.ε * A k) S.ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ (X (k + 1)).Θ v y - (X k).Θ v y)) →
        (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ y, (X 0).Θ (s, τ) y = Θ₀ (s, S.c * τ) y) → GPFilament.IsFieldSymbol w m (S.ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ₀ →
          ∃ (Θ : ℝ → ℝ² → ℝ → ℝ) (v μ : ℝ → ℝ² → ℝ → ℂ), ∀ (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ), ∀ t ∈ Icc 0 T₀, GPFilament.IsTubeBackground w 𝒦 P
            ⟨L, T₀, S.ε, ϱ / 8, 4, fun s t ↦ (GPFilament.stageGeometry L b S (X K) s (t / S.c)).1, fun s t ↦ (GPFilament.stageGeometry L b S (X K) s (t / S.c)).2.1,
            fun s t ↦ (GPFilament.stageGeometry L b S (X K) s (t / S.c)).2.2, Θ, v, fun x t ↦ (X K).U (S.ε • x) t, Y, θ⟩ μ t :=
  GPFilament.terminal_tube hw hT₀ h𝔾 hb hc₀

/-- L6: the field of the last stage outside its tube. -/
theorem terminal_outer {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∀ C₀ : ℕ → ℝ, ∃ d₀ > 0, ∀ δ ∈ Ioc 0 d₀, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ 𝒦 : ℝ, ∀ K : ℕ, ∃ m : ℕ, ∀ (p : ℕ) (C : ℝ), ∃ ε₀ > 0,
      ∀ {S : GPFilament.StageSetting} {X : ℕ → GPFilament.StageData},
        let G : ℝ := C * |Real.log S.ε| ^ p
        let A : ℕ → ℝ := fun k ↦ S.ε ^ ((k + 5) / 4 : ℝ)
        S.ε < ε₀ → S.ϱ = ϱ → S.δ = δ → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → (∀ k ≤ K, GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) → (X 0).α = 0 → (X 0).β = 0 →
        (∀ k < K, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b) →
          ∀ (Θ : ℝ → ℝ² → ℝ → ℝ) (v : ℝ → ℝ² → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ), ∀ t ∈ Icc 0 T₀, GPFilament.IsOuterBackground 𝒦
            ⟨L, T₀, S.ε, ϱ / 8, 4, fun s t ↦ (GPFilament.stageGeometry L b S (X K) s (t / S.c)).1, fun s t ↦ (GPFilament.stageGeometry L b S (X K) s (t / S.c)).2.1,
            fun s t ↦ (GPFilament.stageGeometry L b S (X K) s (t / S.c)).2.2, Θ, v, fun x t ↦ (X K).U (S.ε • x) t, Y, θ⟩ t :=
  GPFilament.terminal_outer hw hT₀ h𝔾 hb hc₀

/-- L6: the velocity field and the gauge of a background exist. -/
theorem gauge_field (w : ℝ → ℝ) (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) {d : ℝ} (hd : 0 < d) : ∃ K' : ℝ, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ}, B.d = d → B.ε < ε₀ →
    GPFilament.IsSlabBounded B.T B.V → (∀ t ∈ Icc 0 B.T, GPFilament.IsTubeBackground w K P B μ t ∧ GPFilament.IsOuterBackground K B t) →
      ∃ (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ), ∀ t ∈ Icc 0 B.T, GPFilament.IsGaugeBackground K' {B with Y := Y, θ := θ} t :=
  GPFilament.gauge_field w hw K P hd

/-- L5 (Lemma 8.4): for each number `Λ` the number of stages can be taken so large that the residual of the last stage and its first two derivatives along a bounded velocity field `Y` are at most `ε^Λ`
in the Sobolev norm of order `n`. With `Y = 0` these are the derivatives in time at fixed points. -/
theorem residual_reserve {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∀ ρ₀ > 0, ∀ C₀ : ℕ → ℝ, ∃ d > 0, ∀ ϱ ∈ Ioc 0 d, ∀ (n : ℕ) (Λ κ : ℝ), ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ m : ℕ, ∀ (p : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ {S : GPFilament.StageSetting} {X : GPFilament.StageData}, S.ε < ε₀ →
      S.ϱ = ϱ → S.δ ≤ d → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m (C * |Real.log S.ε| ^ p) S → GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m (C * |Real.log S.ε| ^ p) (S.ε ^ ((K + 5) / 4 : ℝ)) X →
        ∀ Y : ℝ³ → ℝ → ℝ³, ContDiffOn ℝ ∞ (Function.uncurry Y) (univ ×ˢ Icc 0 T₀) →
          (∀ i ≤ n + 1, ∀ t ∈ Icc 0 T₀, ∀ x, ‖iteratedFDeriv ℝ i (Y · t) x‖ ≤ κ ∧ ‖iteratedFDeriv ℝ i (fun x ↦ derivWithin (Y x) (Icc 0 T₀) t) x‖ ≤ κ) →
            let D : (ℝ³ → ℝ → ℂ) → ℝ³ → ℝ → ℂ := fun f ↦ GPFilament.backgroundDefect T₀ f Y 0
            ∀ t ∈ Icc 0 T₀, ∀ j ≤ 2, GPFilament.hNorm n (D^[j] (GPFilament.gpResidual S.ε T₀ X.U) · t) ≤ S.ε ^ Λ :=
  GPFilament.residual_reserve hw hT₀ h𝔾 hb hc₀

/-- L6: the properties of the background that §8 uses follow from those in the tube, those outside, and those of the velocity field and the gauge. The constant does not depend on the comparison radius `d'`. -/
theorem lift_background (w : ℝ → ℝ) (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) {d : ℝ} (hd : 0 < d) : ∃ K' : ℝ, ∀ d' ∈ Ioc 0 d, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ}, B.d = d → B.ε < ε₀ →
    GPFilament.IsSlabBounded B.T B.V → (∀ t ∈ Icc 0 B.T, GPFilament.IsTubeBackground w K P B μ t ∧ GPFilament.IsOuterBackground K B t ∧ GPFilament.IsGaugeBackground K B t ∧
      ∀ n ≤ 3, ∀ x, ‖iteratedFDerivWithin ℝ n (Function.uncurry (GPFilament.rescaledResidual B.c B.T B.V)) (univ ×ˢ Icc 0 B.T) (x, t)‖ ≤ B.ε ^ 10) →
      ∀ t ∈ Icc 0 B.T, GPFilament.IsLiftBackground w K' P {B with d := d'} μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K' :=
  GPFilament.lift_background w hw K P hd

/-- L6: the field of the last stage has the properties that §8 uses. The constants `𝒦`, `P` and the radius `d₁` are fixed before the number `K` of steps and all orders. -/
theorem terminal_background {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∀ C₀ : ℕ → ℝ, ∃ d₀ > 0, ∀ δ ∈ Ioc 0 d₀, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ (𝒦 : ℝ) (P : ℕ), ∃ d₁ > 0, ∃ K₀ : ℕ, ∀ d ∈ Ioc 0 d₁, ∀ K ≥ K₀, ∃ m : ℕ, ∀ (p : ℕ) (C : ℝ), ∃ ε₀ > 0,
      ∀ {S : GPFilament.StageSetting} {X : ℕ → GPFilament.StageData} {Θ₀ : ℝ × ℝ → ℝ² → ℂ},
        let G : ℝ := C * |Real.log S.ε| ^ p
        let A : ℕ → ℝ := fun k ↦ S.ε ^ ((k + 5) / 4 : ℝ)
        S.ε < ε₀ → S.ϱ = ϱ → S.δ = δ → GPFilament.IsStageSetting L T₀ r₀ ρ₁ N b m G S → (∀ k ≤ K, GPFilament.IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G (A k) (X k)) → (X 0).α = 0 → (X 0).β = 0 →
        (∀ k < K, (X (k + 1)).α = (X k).α + (X k).a ∧ (X (k + 1)).β = (X k).β + (X k).b ∧
          GPFilament.IsSplitSymbol w m (G * S.ε * A k) S.ε (univ ×ˢ Icc 0 S.T) S.R (fun v y ↦ (X (k + 1)).Θ v y - (X k).Θ v y)) →
        (∀ s, ∀ τ ∈ Icc 0 S.T, ∀ y, (X 0).Θ (s, τ) y = Θ₀ (s, S.c * τ) y) → GPFilament.IsFieldSymbol w m (S.ε ^ 2 * G) 0 0 (univ ×ˢ Icc 0 T₀) S.R Θ₀ →
        GPFilament.IsSlabBounded T₀ (X K).U → GPFilament.IsOuterRegular S.T (X K).α →
          ∃ (B : GPFilament.FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), B.L = L ∧ B.T = T₀ ∧ B.ε = S.ε ∧ B.d = d ∧ (∀ x t, B.V x t = (X K).U (S.ε • x) t) ∧
            (∀ s t, (B.γ s t, B.e₁ s t, B.e₂ s t) = GPFilament.stageGeometry L b S (X K) s (t / S.c)) ∧ ∀ t ∈ Icc 0 T₀, GPFilament.IsLiftBackground w 𝒦 P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ 𝒦 :=
  GPFilament.terminal_background hw hT₀ h𝔾 hb hc₀

/-- A10 (Theorem 3 of the paper): approximations of every order over a given flow. The radius `δ` of the refined law and the constants `𝒦`, `P`, `d₁` of the background structure are fixed before
the orders `N`, `M`. -/
theorem arbitrary_approximation {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∃ (𝒦 : ℝ) (P : ℕ), ∃ d₁ > 0, ∀ d ∈ Ioc 0 d₁, ∀ (N : ℕ) (M : ℝ), ∃ (B ε₀ : ℝ) (p : ℕ) (D : ℝ → GPFilament.TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < ε₀ ∧
      GPFilament.IsConstruction L T γ₀ w N M B p ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, (GPFilament.SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧ ∀ t ∈ Icc 0 T, GPFilament.sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ p) ∧
        ∃ (F : GPFilament.FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), F.T = T ∧ F.ε = ε ∧ F.d = d ∧ (∀ x, ∀ t ∈ Icc 0 T, F.V x t = (D ε).U (ε • x) t) ∧
          ∀ t ∈ Icc 0 T, GPFilament.IsLiftBackground w 𝒦 P F μ t ∧ ∀ x, F.c * |F.θ x t| ≤ 𝒦 :=
  GPFilament.arbitrary_approximation hγ₀ hw hr

/-- I7 (Proposition 5.6): the first global approximation `U` over a curve of the corrected motion law. In the tube it is the inner field, outside the phase of the curve, both with the outer factor
`exp (iψ₁ - ψ₂)`. The time is `t`; the derivatives of `ψ₁`, `ψ₂` and of the residual are taken in `x` and the fast time `τ = t/c`. -/
theorem first_improvement {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet)}
    {𝔾 : C(AddCircle L, GPFilament.StateJet × GPFilament.BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : GPFilament.IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → GPFilament.Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → GPFilament.IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |GPFilament.coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∃ (p : ℕ → ℝ → ℕ) (C e : ℕ → ℝ → ℝ), (∀ m R₀, 0 < e m R₀) ∧ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      ∀ {u : ℝ → ℝ → ℝ² × ℝ} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}, GPFilament.IsGraphFamily L r₀ (Icc 0 T₀) u → GPFilament.IsChartFamily L ρ₁ (Icc 0 T₀) b u g lam → (∀ j, GPFilament.IsBoundedFamily j N (Icc 0 T₀) u) →
      (∀ s, ∀ t ∈ Icc 0 T₀, GPFilament.chartDefect L 1 |Real.log ε|⁻¹ (GPFilament.coreConstant w (δ / ε)) T₀ 𝔾 b u g lam 0 s t = 0) →
        ∃ (n : ℤ) (Φ : ℝ → ℝ → ℝ² → ℝ) (βₐ : ℝ → ℝ → ℝ) (ψ₁ ψ₂ : ℝ³ → ℝ → ℝ) (V : ℝ³ → ℝ → ℂ),
          let c : ℝ := ε * |Real.log ε| / √2
          let Rₜ : ℝ := 5 * ϱ / (4 * ε)
          let 𝒢 := GPFilament.turnedGeometry L n b u g lam
          let γ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).1
          let e₁ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).2.1
          let e₂ : ℝ → ℝ → ℝ³ := fun s t ↦ (𝒢 s t).2.2
          let Y : ℝ × ℝ → ℝ² → ℝ³ := fun v y ↦ GPFilament.tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
          let ψ : ℝ³ → ℝ → ℂ := fun x t ↦ Complex.I * ψ₁ x t - ψ₂ x t
          GPFilament.IsRelativePhase L ρ₀ (Icc 0 T₀) γ e₁ e₂ Φ βₐ ∧ ContDiffOn ℝ ∞ (Function.uncurry V) (univ ×ˢ Icc 0 T₀) ∧ ContDiffOn ℝ ∞ (Function.uncurry ψ₁) (univ ×ˢ Icc 0 T₀) ∧ ContDiffOn ℝ ∞ (Function.uncurry ψ₂) (univ ×ˢ Icc 0 T₀) ∧
          (∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 T₀, ∀ y ∈ Metric.ball 0 Rₜ,
            V (Y v y) v.2 = Complex.exp (GPFilament.innerExponent w ε Rₜ Φ βₐ v y + ψ (Y v y) v.2) * GPFilament.innerFactor w (GPFilament.cutProfile Rₜ (GPFilament.innerCorrection hw L ε (δ / ε) lam γ e₁ e₂) v) y) ∧
          (∀ x, ∀ t ∈ Icc 0 T₀, (∀ s, 2 / 3 * ϱ ≤ ‖x - γ s t‖) → V x t = GPFilament.loopPhase L (γ · t) x * Complex.exp (ψ x t)) ∧
          (∀ t ∈ Icc 0 T₀, ∀ s, V (γ s t) t = 0) ∧ ∀ (m : ℕ) (R₀ : ℝ), ε < e m R₀ →
            let H : ℝ := C m R₀ * |Real.log ε| ^ p m R₀
            GPFilament.HasSlabBound (T₀ / c) m (ε ^ 2 * H) (fun x τ ↦ ψ₁ x (c * τ)) ∧ GPFilament.HasSlabBound (T₀ / c) m (ε ^ 2 * H) (fun x τ ↦ ψ₂ x (c * τ)) ∧
            (∀ i j : ℕ, i + j ≤ m → ∀ x, ∀ τ ∈ Icc 0 (T₀ / c),
              ‖iteratedFDeriv ℝ j (fun x' ↦ iteratedDerivWithin i (fun τ' ↦ GPFilament.gpResidual ε T₀ V x' (c * τ')) (Icc 0 (T₀ / c)) τ) x‖ ≤ ε ^ 2 * H / ε ^ j) ∧
            (∀ x, ∀ t ∈ Icc 0 T₀, (∀ s, 5 / 4 * ϱ ≤ ‖x - γ s t‖) → ‖GPFilament.gpResidual ε T₀ V x t‖ ≤ H * (ε ^ 4 / (1 + ‖x‖) ^ 4 + ε ^ 5 / (1 + ‖x‖))) ∧
            ∃ Φ₁ : ℝ × ℝ → ℝ² → ℂ, ContDiffOn ℝ ∞ (Function.uncurry Φ₁) ((univ ×ˢ Icc 0 T₀) ×ˢ Metric.ball 0 R₀) ∧ ∀ v ∈ (univ : Set ℝ) ×ˢ Icc 0 T₀, ∀ y ∈ Metric.ball (0 : ℝ²) R₀,
              (∀ k ≤ m, ‖iteratedFDerivWithin ℝ k (Function.uncurry Φ₁) ((univ ×ˢ Icc 0 T₀) ×ˢ Metric.ball 0 R₀) (v, y)‖ ≤ H) ∧
              ‖V (Y v y) v.2 - Complex.exp (Complex.I * βₐ v.1 v.2) * (GLSolvability.vortex w y + ε * Φ₁ v y)‖ ≤ ε ^ 2 * H :=
  GPFilament.first_improvement hw hT₀ h𝔾 hb hc₀

/-- L12: the square of the derivative along the filament in the form, polarised. -/
theorem FilamentData.longPairing (B : GPFilament.FilamentData) (t : ℝ) (h u : ℝ³ → ℂ) : B.longPairing t h u =
    (B.longForm t (fun x ↦ h x + u x) - B.longForm t h - B.longForm t u) / 2 := rfl

/-- L10, L12 (`linear-eq-Jacobiestimates`, `linear-eq-staticblocks`): the form on the lifts without the square of the derivative along the filament. On a lift it is small, because the translations
are zero modes of the vortex. The number `A'` is the norm of the derivative of `a`. -/
theorem lift_static {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
    GPFilament.IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Function.Periodic a B.L →
      let A : ℝ := √(B.coeffSq a)
      let A' : ℝ := √(B.coeffSq fun s ↦ B.ε • deriv a s)
      let 𝔟 : (ℝ³ → ℂ) → (ℝ³ → ℂ) → ℝ := GPFilament.movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
      |𝔟 (B.lift t a) (B.lift t a) - B.longForm t (B.lift t a)| ≤ C * (B.c * A ^ 2 + B.ε * A * A') ∧
        ∀ {u : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth u →
          |𝔟 (B.lift t a) u - B.longPairing t (B.lift t a) u| ≤ C * B.ε * (A + |Real.log B.ε| * A') * √(B.transverseEnergy t w u + B.farForm t u) :=
  GPFilament.lift_static hw K P

/-- L11, L13 (`linear-eq-zetabound`, first part): the derivative along the motion of a lift with a coefficient `a` that does not depend on the time. Its mass costs a logarithm, and its pairing with a
field is small. -/
theorem lift_time {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
    GPFilament.IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Function.Periodic a B.L →
      let Z : ℝ³ → ℂ := (GPFilament.movingDeriv B.T B.Y B.θ (fun x t ↦ B.lift t a x) · t)
      GPFilament.IsSobolevSmooth Z ∧ ∫ x, ‖Z x‖ ^ 2 ≤ C * |Real.log B.ε| * B.coeffSq a ∧
        ∀ {u : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth u → B.c * |∫ x, ⟪Complex.I * Z x, u x⟫_ℝ| ≤ C * B.ε * √(B.coeffSq a) * √(B.transverseEnergy t w u + B.farForm t u) :=
  GPFilament.lift_time hw K P

/-- L13 (`linear-eq-sympderivative`): the derivative of the symplectic coefficients along the filament, and their size. Only the derivative along the filament of the complete field enters. -/
theorem symplectic_deriv {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}, GPFilament.IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h →
      let β := B.coreCoeff t w χ h
      let b := B.symplecticCoeff t h
      let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
      B.coeffSq (fun s ↦ B.ε • deriv b s) ≤ C * |Real.log B.ε| * (B.longForm t h + B.transverseEnergy t w u + B.c * (B.coeffSq β + B.coeffSq b)) ∧
        B.coeffSq b ≤ C * |Real.log B.ε| * ∫ x, ‖h x‖ ^ 2 :=
  GPFilament.symplectic_deriv hw hχ hχ₀ hχ₁ hχ₂ K P

/-- L14 (Lemma 8.11, `linear-eq-projectedenergy`), with a forcing: the symplectic coefficients change slowly along the linearised equation. -/
theorem symplectic_energy {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {F Φ : ℝ³ → ℝ → ℂ}, (∀ t ∈ Icc 0 B.T, GPFilament.IsLiftBackground w K P B μ t) → B.d = d → B.ε ≤ ε₀ →
      GPFilament.IsSlabSobolev B.T F → GPFilament.IsSlabSobolev B.T Φ → GPFilament.IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2) (fun x t ↦ -B.V x t ^ 2) F Φ → ∀ t ∈ Icc 0 B.T,
        let β := B.coreCoeff t w χ (Φ · t)
        let b := B.symplecticCoeff t (Φ · t)
        let u : ℝ³ → ℂ := fun x ↦ Φ x t - B.lift t β x
        ∃ D : ℝ, HasDerivWithinAt (fun t ↦ B.coeffSq (B.symplecticCoeff t (Φ · t))) D (Icc 0 B.T) t ∧
          B.c * |D| ≤ C * (|Real.log B.ε| * (B.transverseEnergy t w u + B.longForm t (Φ · t) + B.c * (B.coeffSq β + B.coeffSq b))
            + √(|Real.log B.ε| * B.coeffSq b) * √(∫ x, ‖F x t‖ ^ 2)) :=
  GPFilament.symplectic_energy hw hχ hχ₀ hχ₁ hχ₂ K P

/-- L15 (`linear-eq-Qintro`): the form with the correction for the translations and the mass term, both with the factor `g`. -/
theorem FilamentData.fullEnergy (B : GPFilament.FilamentData) (t g : ℝ) (h : ℝ³ → ℂ) : B.fullEnergy t g h =
    GPFilament.movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h + g * B.c * B.coeffSq (B.symplecticCoeff t h) + g * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 := rfl

/-- L15 (`linear-eq-Qstrong`, `linear-eq-Qintrocomparisons`): the full energy is positive. It controls the complement, the derivative along the filament and the translations, and lies between `c²` times
the square of the norm of `H¹` and this square. -/
theorem positive_form {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ g > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}, GPFilament.IsLiftBackground w K P B μ t → (∀ x, B.c * |B.θ x t| ≤ K) → B.d = d → B.ε ≤ ε₀ →
      ∀ {h : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth h →
        let β := B.coreCoeff t w χ h
        let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
        let Q : ℝ := B.fullEnergy t g h
        B.transverseEnergy t w u + B.longForm t h + B.c * (B.coeffSq β + B.coeffSq (B.symplecticCoeff t h)) + B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 ≤ C * Q ∧
          B.c ^ 2 * GPFilament.hNorm 1 h ^ 2 ≤ C * Q ∧ Q ≤ C * GPFilament.hNorm 1 h ^ 2 ∧
          ∀ {k : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth k → |GPFilament.movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h k| ≤ C * √Q * GPFilament.hNorm 1 k :=
  GPFilament.positive_form hw hχ hχ₀ hχ₁ hχ₂ K P

/-- A10 (Theorem 3, without variations of the initial curve): the finite sequence of approximations. `D 0` is the first approximation of section 5, `D k` is the approximation `k + 1` of the paper.
All of them vanish on their curves and start from the given curve, they agree with the vortex near the curve up to `ε` times a power of the logarithm, and the last one has any order. -/
theorem approximation_sequence {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo 0 r, ∀ (N : ℕ) (M : ℝ), ∃ (K : ℕ) (B ε₀ : ℝ) (p : ℕ) (D : ℕ → ℝ → GPFilament.TerminalStage) (a : ℝ → ℝ → ℝ → ℝ), 0 < K ∧ 0 < ε₀ ∧ GPFilament.IsConstruction L T γ₀ w N M B p ε₀ (D K) ∧
      (∀ ε ∈ Ioo 0 ε₀, GPFilament.SolvesRefinedLaw L T δ ε w γ₀ (D 0 ε).Γ (a ε) ∧
        (∀ j ≤ N, ∀ t ∈ Icc 0 T, ∀ x, ‖iteratedFDeriv ℝ j (GPFilament.gpResidual ε T (D 0 ε).U · t) x‖ ≤ B * |Real.log ε| ^ p * ε ^ 2 / ε ^ j) ∧
        (∀ k ≤ K, ContDiffOn ℝ ∞ (Function.uncurry (D k ε).U) (univ ×ˢ Icc 0 T) ∧ GPFilament.IsConstantSpeedFamily L T (D k ε).Γ ∧ IsOrientedNormalFrame L T (D k ε).Γ (D k ε).e₁ (D k ε).e₂ ∧
          (∀ s, (D k ε).Γ s 0 = γ₀ s 0) ∧ ∀ t ∈ Icc 0 T, (∀ s, (D k ε).U ((D k ε).Γ s t) t = 0) ∧ GPFilament.sobolevNorm L N (fun s ↦ (D k ε).Γ s t - (D 0 ε).Γ s t) ≤ B * ε * |Real.log ε| ^ p) ∧
        ∀ t ∈ Icc 0 T, ∀ x, (D K ε).U x t = 0 ↔ x ∈ range ((D K ε).Γ · t)) ∧
      ∀ R₀ : ℝ, ∃ (C : ℝ) (q : ℕ), ∃ ε₁ ∈ Ioc 0 ε₀, ∀ ε ∈ Ioo 0 ε₁, ∀ t ∈ Icc 0 T, ∀ s,
        (∀ k ≤ K, ‖fderiv ℝ ((D k ε).profile ε s t) 0 - fderiv ℝ (GLSolvability.vortex w) 0‖ ≤ C * ε * |Real.log ε| ^ q) ∧ ∀ j ≤ N, ∀ y : ℝ², ‖y‖ ≤ R₀ →
          (∀ k ≤ K, ‖iteratedFDeriv ℝ j (fun y ↦ (D k ε).profile ε s t y - GLSolvability.vortex w y) y‖ ≤ C * ε * |Real.log ε| ^ q) ∧
          ∀ k < K, ‖iteratedFDeriv ℝ j (fun y ↦ (D (k + 1) ε).profile ε s t y - (D k ε).profile ε s t y) y‖ ≤ C * ε * |Real.log ε| ^ q :=
  GPFilament.approximation_sequence hγ₀ hw hr

/-- L11, L12 (`linear-eq-dotdiagonal`, `linear-eq-dotmixed`): the coefficient derivative of the form on the lifts, for a coefficient `a` that does not depend on the time. -/
theorem lift_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
    (∀ t ∈ Icc 0 B.T, GPFilament.IsLiftBackground w K P B μ t) → B.d = d → B.ε ≤ ε₀ → ∀ t ∈ Icc 0 B.T, ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Function.Periodic a B.L →
      let E : ℝ := |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.c * B.coeffSq a)
      let 𝔯 : (ℝ³ → ℂ) → ℝ := GPFilament.formRate B.c B.T B.V B.Y B.θ t
      |𝔯 (B.lift t a)| ≤ C * E ∧ ∀ {u : ℝ³ → ℂ}, GPFilament.IsSobolevSmooth u → |𝔯 (fun x ↦ B.lift t a x + u x) - 𝔯 (B.lift t a) - 𝔯 u| ≤ C * (B.auxEnergy t w u + E) :=
  GPFilament.lift_rate hw K P

/-- L16 (`linear-eq-Qintroderivative`): along the linearised equation the full energy grows at most at the rate `|log ε|`, up to one pairing with the forcing. -/
theorem forced_energy {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ g > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {F Φ : ℝ³ → ℝ → ℂ},
      (∀ t ∈ Icc 0 B.T, GPFilament.IsLiftBackground w K P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K) → B.d = d → B.ε ≤ ε₀ →
      GPFilament.IsSlabSobolev B.T F → GPFilament.IsSlabSobolev B.T Φ → GPFilament.IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2) (fun x t ↦ -B.V x t ^ 2) F Φ →
        let Q : ℝ → ℝ := fun t ↦ B.fullEnergy t g (Φ · t)
        ((∀ x, Φ x 0 = 0) → Q 0 = 0) ∧ ∀ t ∈ Icc 0 B.T, 0 ≤ Q t ∧ B.c ^ 2 * GPFilament.hNorm 1 (Φ · t) ^ 2 ≤ C * Q t ∧
          ∃ Q' : ℝ, HasDerivWithinAt Q Q' (Icc 0 B.T) t ∧ Q' ≤ C * (|Real.log B.ε| * Q t + B.c⁻¹ * √(Q t) * GPFilament.hNorm 1 (F · t)) :=
  GPFilament.forced_energy hw K P

/-- L17 (Lemma 8.12): the linear estimate about a family of approximations with a common background structure. The rate `Λ` depends only on the constants `K`, `P` of this structure and on
the radius `d`, so it does not depend on the orders of the approximation. -/
theorem uniform_growth {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ Λ ≥ 0, ∀ {T ε₁ : ℝ} {D : ℝ → GPFilament.TerminalStage}, 0 < T → 0 < ε₁ →
    (∀ ε ∈ Ioo 0 ε₁, ∃ (B : GPFilament.FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ), B.T = T ∧ B.ε = ε ∧ B.d = d ∧ (∀ x, ∀ t ∈ Icc 0 T, B.V x t = (D ε).U (ε • x) t) ∧
      ∀ t ∈ Icc 0 T, GPFilament.IsLiftBackground w K P B μ t ∧ ∀ x, B.c * |B.θ x t| ≤ K) →
      ∃ ε₀ ∈ Ioc 0 ε₁, ∃ C, GPFilament.HasStageLinearBound T Λ C ε₀ D :=
  GPFilament.uniform_growth hw K P

/-- L18, for smooth solutions: the approximations of every order can be taken with one rate `Λ` in the linear estimate. The main theorems use this version
through `linear_estimate_of_growth`; Theorem 4 of the paper, with general forcings, is `linear_estimate_mild`. -/
theorem linear_estimate {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ Λ ≥ 0, ∀ (N : ℕ) (M : ℝ), ∃ (δ B ε₀ : ℝ) (P : ℕ) (D : ℝ → GPFilament.TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < r ∧ 0 < ε₀ ∧
      GPFilament.IsConstruction L T γ₀ w N M B P ε₀ D ∧ GPFilament.HasStageLinearBound T Λ B ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, GPFilament.SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
        ∀ t ∈ Icc 0 T, GPFilament.sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ P :=
  GPFilament.linear_estimate hγ₀ hw hr

/-- L18: the estimate of Theorem 4 for general forcings about the rescaled approximation, meant for `T > 0` and `ε₀ ≤ 1`. -/
theorem hasStageMildBound (T Λ C ε₀ : ℝ) (D : ℝ → GPFilament.TerminalStage) : GPFilament.HasStageMildBound T Λ C ε₀ D ↔
    ∀ ε ∈ Ioo 0 ε₀, ∀ (F : ℝ → H^{1}(ℝ³)) (S : ℝ), AEStronglyMeasurable F (volume.restrict (Icc 0 T)) →
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ‖F t‖ ≤ S) →
        ∃ Φ : ℝ → H^{1}(ℝ³), ContinuousOn Φ (Icc 0 T) ∧
          GPFilament.IsMildSolution (ε ^ 2 * |Real.log ε|) T (fun X t ↦ 1 - 2 * ‖(D ε).U (ε • X) t‖ ^ 2) (fun X t ↦ -(D ε).U (ε • X) t ^ 2) F Φ ∧
          (∀ t ∈ Icc 0 T, ‖Φ t‖ ≤ C * ε ^ (-(4 + Λ * T)) * S) ∧
          ∀ Ψ : ℝ → H^{1}(ℝ³), ContinuousOn Ψ (Icc 0 T) →
            GPFilament.IsMildSolution (ε ^ 2 * |Real.log ε|) T (fun X t ↦ 1 - 2 * ‖(D ε).U (ε • X) t‖ ^ 2) (fun X t ↦ -(D ε).U (ε • X) t ^ 2) F Ψ →
              EqOn Ψ Φ (Icc 0 T) := Iff.rfl

/-- L18 (Theorem 4 of the paper): the approximations of every order can be taken with one rate `Λ` and one constant `C` in the linear estimate for general forcings. -/
theorem linear_estimate_mild {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ Λ > 0, ∃ C > 0, ∀ (N : ℕ) (M : ℝ), ∃ (δ B ε₀ : ℝ) (P : ℕ) (D : ℝ → GPFilament.TerminalStage) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < r ∧ 0 < ε₀ ∧ ε₀ ≤ Real.exp (-1) ∧
      GPFilament.IsConstruction L T γ₀ w N M B P ε₀ D ∧ GPFilament.HasStageMildBound T Λ C ε₀ D ∧ ∀ ε ∈ Ioo 0 ε₀, GPFilament.SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧
        ∀ t ∈ Icc 0 T, GPFilament.sobolevNorm L N (fun s ↦ (D ε).Γ s t - γ₁ ε s t) ≤ B * ε * |Real.log ε| ^ P :=
  GPFilament.linear_estimate_mild hγ₀ hw hr

/-- F10: the refined motion law. -/
theorem vortex_filament_refined (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) (ρ₀ : ℝ) (hρ₀ : GPFilament.IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) (q : ℕ) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧ GPFilament.HasFilament L T γ₀ ρ₀ w C ε₀ F ∧
      ∃ (δ Cq bq : ℝ) (γ₁ : ℝ → ℝ → ℝ → ℝ³) (a : ℝ → ℝ → ℝ → ℝ), 0 < δ ∧ δ < ρ₀ / 2 ∧ 0 < Cq ∧ 0 ≤ bq ∧ ∀ ε ∈ Ioo 0 ε₀,
        GPFilament.SolvesRefinedLaw L T δ ε w γ₀ (γ₁ ε) (a ε) ∧ ∀ t ∈ Icc 0 T, GPFilament.sobolevNorm L q (fun s ↦ F.γ ε s t - γ₁ ε s t) ≤ Cq * ε * |Real.log ε| ^ bq :=
  GPFilament.vortex_filament_refined L T γ₀ hγ₀ ρ₀ hρ₀ w hw q

/-- **Theorem 1** of the paper. Let `γ₀` be an admissible flow, `ρ₀` a uniform tube
radius for `γ₀`, and `w` the degree-one profile. Then there are constants `C > 0` and
`0 < ε₀ < e⁻²` and, for each `0 < ε < ε₀`, a finite-energy solution `u_ε`, a filament `γ_ε`, a
normal frame along it and a phase `β_ε`, with the properties listed in `HasFilament`. -/
theorem vortex_filament (L T : ℝ) (γ₀ : ℝ → ℝ → ℝ³) (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀)
    (ρ₀ : ℝ) (hρ₀ : GPFilament.IsUniformTubeRadius L T γ₀ ρ₀) (w : ℝ → ℝ) (hw : IsVortexProfile w) :
    ∃ (C ε₀ : ℝ) (F : FilamentFamily), 0 < C ∧ 0 < ε₀ ∧ ε₀ < Real.exp (-2) ∧
      GPFilament.HasFilament L T γ₀ ρ₀ w C ε₀ F :=
  GPFilament.vortex_filament L T γ₀ hγ₀ ρ₀ hρ₀ w hw

/-- L11 (`linear-lem-connection`, `linear-eq-connectionbound`): the material connection on a lift, for a coefficient `a` that does not depend on the time, and its derivative in time. -/
theorem material_connection {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B : GPFilament.FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
    (∀ t ∈ Icc 0 B.T, GPFilament.IsLiftBackground w K P B μ t) → B.d ≤ 1 → B.ε ≤ ε₀ → ∀ t ∈ Icc 0 B.T, ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Function.Periodic a B.L →
      let 𝔠 : ℝ → ℝ := fun t ↦ ∫ x, ⟪Complex.I * (B.c : ℂ) * GPFilament.movingDeriv B.T B.Y B.θ (fun x t ↦ B.lift t a x) x t, B.lift t a x⟫_ℝ
      DifferentiableWithinAt ℝ 𝔠 (Icc 0 B.T) t ∧ |𝔠 t| + |derivWithin 𝔠 (Icc 0 B.T) t| ≤ C * B.c * B.coeffSq a :=
  GPFilament.material_connection hw K P

/-- A11: the curve `Γ` is the curve `η` in another parametrisation, with the same orientation and one turn for one turn. -/
theorem isReparametrisation (L : ℝ) (η Γ : ℝ → ℝ³) : GPFilament.IsReparametrisation L η Γ ↔
    ∃ σ : ℝ → ℝ, StrictMono σ ∧ ContDiff ℝ ∞ σ ∧ (∀ s, σ (s + L) = σ s + L) ∧ ∀ s, Γ s = η (σ s) := Iff.rfl

/-- A11: a family of approximations that is smooth in the parameter, the point and the time together. -/
theorem isSmoothStageFamily {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (V : Set P) (T : ℝ) (D : P → GPFilament.TerminalStage) : GPFilament.IsSmoothStageFamily V T D ↔
    ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ (D z.1).U z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T) ∧
      ContDiffOn ℝ ∞ (fun z : P × ℝ × ℝ ↦ ((D z.1).Γ z.2.1 z.2.2, (D z.1).e₁ z.2.1 z.2.2, (D z.1).e₂ z.2.1 z.2.2, (D z.1).β z.2.1 z.2.2)) (V ×ˢ univ ×ˢ Icc 0 T) := Iff.rfl

/-- A11: the derivatives of `f` in the parameter up to the order `n`, at a fixed point and time and in directions of length at most one, are at most `B / ε^j` with their derivatives of order `j ≤ n` in the point. -/
theorem hasPhysicalJets {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (V : Set P) (T : ℝ) (n : ℕ) (ε B : ℝ) (f : P → ℝ³ → ℝ → ℂ) : GPFilament.HasPhysicalJets V T n ε B f ↔
    ∀ i ≤ n, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ n, ∀ x,
      ‖iteratedFDeriv ℝ j (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ f q x t) V p v) x‖ ≤ B / ε ^ j := Iff.rfl

/-- A11: near the curves, and with the phase at the centre removed, the approximations are the vortex up to `B (1 + |y|)`, with all derivatives up to the order `n` in the point of the curve, the parameter and the variable `y` of the core together. -/
theorem hasProfileBound {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (w : ℝ → ℝ) (V : Set P) (T ϱ : ℝ) (n : ℕ) (ε B : ℝ) (D : P → GPFilament.TerminalStage) : GPFilament.HasProfileBound w V T ϱ n ε B D ↔
    ∀ t ∈ Icc 0 T, ∀ s, ∀ p ∈ V, ∀ y : ℝ², ε * ‖y‖ < ϱ → ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i (fun z : ℝ × P × ℝ² ↦ (D z.2.1).profile ε z.1 t z.2.2 - GLSolvability.vortex w z.2.2) (univ ×ˢ V ×ˢ univ) (s, p, y)‖ ≤ B * (1 + ‖y‖) := Iff.rfl

/-- A11 (Theorem 3 with the variations of the initial curve, along families). The initial curves are `γ₀(·, 0) + h(·, ε p)`, where `h` is small with `k₀` derivatives, in a size that does not depend on `ε`, `N` or `M`. The
constants use the bounds `Mh` of `s` derivatives of `h` only, where `s` depends on `Mh`, the order `N`, the accuracy `M` and `κ`; the higher derivatives of each family must be bounded, but these bounds do not enter. A
derivative of order `i` in `p` is `ε^i` times the derivative in the parameter `ε p` of `h`; for a family that is affine in a chart of initial curves these are the weights of the paper. Each family has its own
approximations. The conclusions are those of `stage_variations`, with the radius `δ / 5` for the profile. -/
theorem stage_variations_neighbourhood {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L T : ℝ} {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : GPFilament.IsAdmissibleFlow L T γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {r : ℝ} (hr : 0 < r) :
    ∃ a > 0, ∃ k₀ : ℕ, ∀ (Mh : ℕ → ℝ) (N : ℕ) (M κ : ℝ), ∃ s : ℕ, ∃ δ ∈ Ioo 0 r, ∃ (K : ℕ) (B ε₀ : ℝ) (q : ℕ), 0 < K ∧ 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀,
          ∀ {V' : Set P} {h : ℝ → P → ℝ³}, IsOpen V' → Convex ℝ V' → V'.Nonempty →
            (∀ p ∈ V', Function.Periodic (h · p) L) → GPFilament.IsBoundedFamily k₀ (fun _ ↦ a) V' h → GPFilament.IsBoundedFamily s Mh V' h →
            (∀ n, ∃ C, GPFilament.IsBoundedFamily n (fun _ ↦ C) V' h) →
            let V : Set P := {p | ε • p ∈ V'}
            ∃ (D : ℕ → P → GPFilament.TerminalStage) (a : P → ℝ → ℝ → ℝ), let H : ℝ := B * |Real.log ε| ^ q
              (∀ p ∈ V, GPFilament.SolvesRefinedLaw L T δ ε w (fun s _ ↦ (D 0 p).Γ s 0) (D 0 p).Γ (a p)) ∧
              (∀ k ≤ K, GPFilament.IsSmoothStageFamily V T (D k) ∧ GPFilament.HasPhysicalJets V T N ε H (fun p ↦ (D k p).U) ∧ GPFilament.HasProfileBound w V T (δ / 5) N ε (H * ε) (D k) ∧
                (∀ t ∈ Icc 0 T, GPFilament.IsBoundedFamily N (fun _ ↦ H * ε) V (fun s p ↦ (D k p).Γ s t - (D 0 p).Γ s t)) ∧
                ∀ p ∈ V, GPFilament.IsConstantSpeedFamily L T (D k p).Γ ∧ IsOrientedNormalFrame L T (D k p).Γ (D k p).e₁ (D k p).e₂ ∧ (∀ s, (D k p).Γ s 0 = (D 0 p).Γ s 0) ∧
                  GPFilament.IsReparametrisation L (fun s ↦ γ₀ s 0 + h s (ε • p)) ((D k p).Γ · 0) ∧ ∀ t ∈ Icc 0 T, ∀ s, (D k p).U ((D k p).Γ s t) t = 0) ∧
              GPFilament.HasPhysicalJets V T N ε (H * ε ^ 2) (fun p ↦ GPFilament.gpResidual ε T (D 0 p).U) ∧ (∀ p ∈ V, ∀ t ∈ Icc 0 T, ∀ x, (D K p).U x t = 0 ↔ x ∈ range ((D K p).Γ · t)) ∧
              ∀ Y : P → ℝ³ → ℝ → ℝ³, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ Y z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T) →
                (∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ l ≤ N + 1, ∀ x, ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ Y q x t) V p v) x‖ ≤ κ ∧
                  ‖iteratedFDeriv ℝ l (fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ derivWithin (Y q x) (Icc 0 T) t) V p v) x‖ ≤ κ) →
                ∀ i ≤ N, ∀ p ∈ V, ∀ v : Fin i → P, (∀ l, ‖v l‖ ≤ 1) → ∀ t ∈ Icc 0 T, ∀ j ≤ 2,
                  let F : ℝ³ → ℂ := fun x ↦ iteratedFDerivWithin ℝ i (fun q ↦ (fun f : ℝ³ → ℝ → ℂ ↦ GPFilament.backgroundDefect T f (Y q) 0)^[j] (GPFilament.gpResidual ε T (D K q).U) x t) V p v
                  ContDiff ℝ ∞ F ∧ (∀ l ≤ N, Integrable fun x ↦ ‖iteratedFDeriv ℝ l F x‖ ^ 2) ∧ GPFilament.hNorm N F ≤ ε ^ M :=
  GPFilament.stage_variations_neighbourhood hγ₀ hw hr

end GPSignatures

end
