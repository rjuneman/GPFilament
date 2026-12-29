/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurveFamilyScaled

/-! # The prepared seed for initial graphs of size `ε` -/

@[expose] public noncomputable section

open Set
open scoped Matrix ContDiff

namespace GPFilament

open SeedCurve CurveStep ModulationTime PhaseKernel ProfileUpdate WaveResidual
open TubeStep TubeComparison InnerField SymbolCalculus RelativePhase MotionTaylor ChartForcing TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

namespace SeedCurve

/-- At the original amplitude scale the fixed low-order test follows by decreasing the threshold. -/
theorem seed_legacy_radius {e a M : ℝ} (he : 0 < e) (ha : 0 < a) :
    ∃ η > 0, ∀ ε ∈ Ioo 0 η, ε ∈ Ioo 0 e ∧ ε ∈ Ioc 0 1 ∧ M*ε ≤ a := by
  let η := min e (min 1 (a/(1+max 0 M)))
  have hM : 0 ≤ max 0 M := le_max_left _ _
  refine ⟨η,lt_min he (lt_min one_pos (div_pos ha (by positivity))),?_⟩
  intro ε hε
  have h := (le_div_iff₀ (show 0 < 1+max 0 M by positivity)).mp
    (hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,
    ⟨hε.1,hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))⟩,?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_right 0 M) hε.1.le).trans (by nlinarith only [h,hε.1.le])

end SeedCurve

set_option maxHeartbeats 6000000 in
/-- A11: `seed_curve` for a family of initial curves. The curves `u₀` and `u` have the same initial graph `g`. All bounds hold for the derivatives in the parameter too, and the constants depend on the family only
through the bounds `Mg` of the initial graphs. -/
theorem seed_curve_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hflow : ∀ t ∈ Icc 0 T₀, ∀ s, (b t).c' s = deriv (b t).c s ×ₑ deriv (deriv (b t).c) s)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) (Mg : ℕ → ℝ) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∃ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∃ ρₘ > 0, ∀ ρ₀ ∈ Ioc 0 ρₘ, ∃ C₁ : ℕ → ℝ, ∀ C₀ : ℕ → ℝ, (∀ n, C₁ n ≤ C₀ n) →
      ∃ d > 0, ∀ δ ∈ Ioc 0 d, ∀ ϱ ∈ Ioc 0 (4 / 5 * δ), ∀ (J m : ℕ), 2 ≤ J → ∃ (k : ℕ) (C : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        ∀ {V : Set P} {g : ℝ → P → ℝ² × ℝ}, IsOpen V → Convex ℝ V → V.Nonempty → IsInitialGraph L Mg ε V g →
        ∃ (u u₀ r : ℝ → ℝ × P → ℝ² × ℝ) (gᵤ g₀ : ℝ → ℝ × P → ℝ) (lamᵤ lam₀ : ℝ × P → ℝ) (n : ℤ) (Φ : ℝ → ℝ × P → ℝ² → ℝ) (βₐ : ℝ → ℝ × P → ℝ) (Θ : ℝ × (ℝ × P) → ℝ² → ℂ),
          let S : SettingFamily P := ⟨ε, T₀ / (ε * |Real.log ε| / √2), ϱ, δ, u, r, gᵤ, lamᵤ, n⟩
          let G : ℝ := C * |Real.log ε| ^ k
          let K : Set (ℝ × P) := Icc 0 T₀ ×ˢ V
          let 𝒢 := turnedGeometry L n (fun v : ℝ × P ↦ b v.1) u gᵤ lamᵤ
          let γ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).1
          let e₁ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).2.1
          let e₂ : ℝ → ℝ × P → ℝ³ := fun s v ↦ (𝒢 s v).2.2
          let Y : ℝ × (ℝ × P) → ℝ² → ℝ³ := fun v y ↦ tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
          let κ : ℝ × (ℝ × P) → ℝ² → ℂ := innerExponent w ε S.R Φ βₐ
          let Ξ : ℝ × (ℝ × P) → ℝ² → ℂ := fun v y ↦ cutProfile S.R (innerCorrection hw L ε (δ / ε) lamᵤ γ e₁ e₂) v y + Θ v y
          IsSettingFamily V L T₀ r₀ ρ₁ N b m G S ∧ HasSlowVariation V T₀ m (ε * G) u ∧ (∀ p ∈ V, ∀ s, u₀ s (0, p) = g s p ∧ u s (0, p) = g s p) ∧
          (∀ p ∈ V, ∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u s (t, p)) (fun s t ↦ gᵤ s (t, p)) (fun t ↦ lamᵤ (t, p)) 0 s t = r s (t, p) ∧
            chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b (fun s t ↦ u₀ s (t, p)) (fun s t ↦ g₀ s (t, p)) (fun t ↦ lam₀ (t, p)) 0 s t = 0) ∧
          IsGraphFamily L r₀ K u₀ ∧ IsChartFamily L ρ₁ K (fun v ↦ b v.1) u₀ g₀ lam₀ ∧ (∀ j, IsBoundedFamily j N K u₀ ∧ HasSlowVariation V T₀ j (ε * N j) u₀) ∧ IsBoundedFamily m (fun _ ↦ G * ε) K (u - u₀) ∧
          IsTubeFamily L m M m₀ K lamᵤ γ e₁ e₂ ∧ IsRelativePhase L ρ₀ K γ e₁ e₂ Φ βₐ ∧ (∀ k ≤ m, IsPhaseBounded L ρ₀ k (C₀ k) K lamᵤ γ e₁ e₂ Φ βₐ) ∧
          (∀ v, Θ v 0 = 0) ∧ (∀ s v y, Θ (s + L, v) y = Θ (s, v) y) ∧ (∀ v y, 15 / 32 * S.R ≤ ‖y‖ → Θ v y = 0) ∧ IsFieldSymbol w m (ε ^ 2 * G) 0 0 (univ ×ˢ K) S.R Θ ∧ IsSmallBackground w m G ε K S.R κ Ξ ∧
          ∀ W : P → ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ W z.1 z.2.1 z.2.2) (V ×ˢ univ ×ˢ Icc 0 T₀) →
            (∀ v ∈ (univ : Set ℝ) ×ˢ K, ∀ y ∈ Metric.ball 0 S.R, W v.2.2 (Y v y) v.2.1 = Complex.exp (κ v y) * innerFactor w (Ξ v) y) →
            IsFieldSymbol w m (G * ε ^ (J + 1)) (J - 3) (J - 1) (univ ×ˢ K) S.R (fun v y ↦ gpResidual ε T₀ (W v.2.2) (Y v y) v.2.1 / Complex.exp (κ v y + logPart w (Ξ v) y)) := by
  obtain ⟨r₁,hr₁,h⟩ := seed_curve_family_scaled (P := P) hw hT₀ h𝔾 hb hflow hc₀
  refine ⟨r₁,hr₁,?_⟩
  intro r₀ hr₀
  obtain ⟨k_g,a_g,ha_g,h⟩ := h r₀ hr₀
  obtain ⟨N,m₀,hm₀,M,ρₘ,hρₘ,h⟩ := h Mg
  refine ⟨N,m₀,hm₀,M,ρₘ,hρₘ,?_⟩
  intro ρ₀ hρ₀
  obtain ⟨C₁,h⟩ := h ρ₀ hρ₀
  refine ⟨C₁,?_⟩
  intro C₀ hC₀
  obtain ⟨d,hd,h⟩ := h C₀ hC₀
  refine ⟨d,hd,?_⟩
  intro δ hδ ϱ hϱ J m hJ
  obtain ⟨k,C,e,he,h⟩ := h δ hδ ϱ hϱ J m hJ
  obtain ⟨η,hη,hSmall⟩ := seed_legacy_radius (M := Mg k_g) he ha_g
  refine ⟨k,C,η,hη,?_⟩
  intro ε hε V g ho hv hne hg
  obtain ⟨he',he₁,hgSmall⟩ := hSmall ε hε
  have hInit : IsSmallInitialGraph L k_g a_g ε Mg V g :=
    ⟨hg.shape,CurveStep.finite_family_mono (hg.bound k_g) le_rfl (fun _ _ ↦ hgSmall),hg.bound⟩
  have hDomain : {p : P | p ∈ V} = V := Set.ext fun _ ↦ Iff.of_eq mem_ofPred_eq
  simpa only [one_smul,hDomain] using
    h ε he' (paramScale := 1) ho hv hne he₁ ⟨one_pos,le_rfl⟩ (by rw [mul_one]) hInit

end GPFilament
