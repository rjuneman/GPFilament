/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperatorIdentity
public import GPFilament.Approximation.TubeOperatorSmall

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff Real

namespace GPFilament

open TubeOperator PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A7, first part: the residual in the tube is an operator of second order with small coefficients. The time is `t = a τ`, where `τ` is the first component of
the parameters; `a = 1` for slow data and `a = ε|log ε|/√2` for radiative data. The radius `d` of the tube does not depend on `ε`. -/
theorem tube_operator {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) : ∃ d > 0, ∀ k : ℕ, ∃ C : ℝ,
    ∀ {ε a R T G : ℝ} {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K → 0 < T → 0 < ε → ε ≤ 1 / 2 → 1 ≤ R → ε * R ≤ d →
      |Real.log ε| ≤ G → a = 1 ∨ a = ε * |Real.log ε| / √2 → IsTubeFamily L (k + 3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ, e₁, e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily k M (Icc 0 T ×ˢ K) fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1, 0)) →
      ∃ 𝒯 : TubeCoefficients (ℝ × P), IsSmallOperator k (C * G) ε (Icc 0 T ×ˢ K) R 𝒯 ∧ IsStagePeriodic 𝒯 (Icc 0 T ×ˢ K) R L 0 0 ∧
        𝒯.τ = (1, 0) ∧ (a = 1 → 𝒯.σ = 0) ∧ (a ≠ 1 → 𝒯.σ = √2 * ε) ∧
        ∀ {g : ℝ × (ℝ × P) → ℝ² → ℂ}, ContDiffOn ℝ ∞ (uncurry g) ((univ ×ˢ (Icc 0 T ×ˢ K)) ×ˢ Metric.ball 0 R) →
          ∀ s, ∀ τ ∈ Icc 0 T, ∀ q ∈ K, ∀ y ∈ Metric.ball 0 R,
            tubeResidual ε (a * T) (fun s t ↦ γ s (t / a, q)) (fun s t ↦ e₁ s (t / a, q)) (fun s t ↦ e₂ s (t / a, q)) (fun s y t ↦ g (s, (t / a, q)) y) s y (a * τ) =
              𝒯.apply (Icc 0 T ×ˢ K) g (s, (τ, q)) y + (1 - ‖g (s, (τ, q)) y‖ ^ 2 : ℝ) * g (s, (τ, q)) y := by
  let d := m^2/(4*(m^2+|M 2|))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : d ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 4*(m^2+|M 2|))).mpr
    nlinarith [sq_nonneg m,abs_nonneg (M 2)]
  refine ⟨d,hd,fun k ↦ ?_⟩
  obtain ⟨B,hB,hData⟩ := data_bound (P := P) k M
  obtain ⟨C,hSmall⟩ := small_coefficients (P := P) k hm hB
  refine ⟨C,?_⟩
  intro ε a R T G K lam γ e₁ e₂ _ hK hT hε hε' _ hR hG ha hf hV
  let S := Icc 0 T ×ˢ K
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod hK
  let u := sample a S γ e₁ e₂
  have hu : JetBound k (univ ×ˢ S) u B := hData hS hf.curve hf.fst hf.snd hV
  have ht (p : ℝ × (ℝ × P)) (hp : p ∈ univ ×ˢ S) : m ≤ ‖tangent (u p)‖ := by
    change m ≤ ‖deriv (γ · p.2) p.1‖
    rw [(hf.framed p.2 hp.2).speed]
    exact chord_speed_lower hL hf hp.2 p.1
  have hF (p : ℝ × (ℝ × P)) (hp : p ∈ univ ×ˢ S) (y : ℝ²) (hy : y ∈ ball 0 R) :
      1/2 ≤ factor (u p) (ε • y) := by
    apply factor_lower hL hm hS hf hp.2
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hε.le).trans hR
  refine ⟨coefficients ε a u,hSmall hS hu hε hε' hR hd' hG ht hF,
    coefficients_periodic hf.periodic,rfl,?_,?_,?_⟩
  · intro h
    simp [coefficients,h]
  · intro h
    simp [coefficients,h]
  · intro g hg s τ hτ q hq y hy
    exact operator_identity hT hε hε' ha hf hF hg s τ hτ q hq y hy

end GPFilament
