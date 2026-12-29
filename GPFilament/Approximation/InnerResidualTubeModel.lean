/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldBackground
public import GPFilament.Approximation.InnerResidualOperator

/-! # The specified tube coefficients and their model bounds -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace Matrix

namespace GPFilament.InnerField

open PhaseKernel TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem inner_operator_model {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ d > 0, d ≤ 1 ∧ ∀ n : ℕ, ∃ A ≥ 0, ∃ B, ∀ {ε a R T G : ℝ} {K : Set P}
      {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³},
      UniqueDiffOn ℝ K → 0 < T → 0 < ε → ε ≤ 1/2 → ε*R ≤ d → |Real.log ε| ≤ G →
      (a = 1 ∨ a = ε * |Real.log ε| / √2) →
      IsTubeFamily L (n+3) M m (Icc 0 T ×ˢ K) lam γ e₁ e₂ →
      (∀ f ∈ ({γ,e₁,e₂} : Set (ℝ → ℝ × P → ℝ³)), IsBoundedFamily n M (Icc 0 T ×ˢ K)
        fun s v ↦ a⁻¹ • fderivWithin ℝ (f s) (Icc 0 T ×ˢ K) v (1,0)) →
      let S := Icc 0 T ×ˢ K
      let u := sample a S γ e₁ e₂
      let T₀ := coefficients ε a u
      JetBound n (univ ×ˢ S) u A ∧ IsSmallOperator n (B*G) ε S R T₀ ∧
        IsCurveOperator ε a R T K γ e₁ e₂ T₀ ∧
        (∀ v ∈ univ ×ˢ S, m ≤ ‖tangent (u v)‖) ∧
        (∀ v ∈ univ ×ˢ S, ∀ y ∈ ball (0:ℝ²) R, 1/2 ≤ factor (u v) (ε • y)) := by
  let d := m^2/(4*(m^2+|M 2|))
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 4*(m^2+|M 2|))).mpr
    nlinarith [sq_nonneg m,abs_nonneg (M 2)]
  refine ⟨d,hd,hd',?_⟩
  intro n
  obtain ⟨A,hA,hData⟩ := data_bound (P := P) n M
  obtain ⟨B,hSmall⟩ := small_coefficients (P := P) n hm hA
  refine ⟨A,hA,B,?_⟩
  intro ε a R T G K lam γ e₁ e₂ hK hT hε hε' hR hG ha hTube hVel
  dsimp only
  let S := Icc 0 T ×ˢ K
  let u := sample a S γ e₁ e₂
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod hK
  have hu : JetBound n (univ ×ˢ S) u A := hData hS hTube.curve hTube.fst hTube.snd hVel
  have ht (v : ℝ × (ℝ × P)) (hv : v ∈ univ ×ˢ S) : m ≤ ‖tangent (u v)‖ := by
    change m ≤ ‖deriv (γ · v.2) v.1‖
    rw [(hTube.framed v.2 hv.2).speed]
    exact chord_speed_lower hL hTube hv.2 v.1
  have hF (v : ℝ × (ℝ × P)) (hv : v ∈ univ ×ˢ S) (y : ℝ²) (hy : y ∈ ball 0 R) :
      1/2 ≤ factor (u v) (ε • y) := by
    apply factor_lower hL hm hS hTube hv.2
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le hε.le).trans hR
  exact ⟨hu,hSmall hS hu hε hε' hR hd' hG ht hF,
    fun g hg s τ hτ q hq y hy ↦ operator_identity hT hε hε' ha hTube hF hg s τ hτ q hq y hy,ht,hF⟩

theorem sample_frame_drift {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : Set (ℝ × P)} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    {L m a : ℝ} {N : ℕ} {M : ℕ → ℝ}
    (hTube : IsTubeFamily L N M m K lam γ e₁ e₂) {v : ℝ × (ℝ × P)} (hv : v ∈ univ ×ˢ K) :
    let u := sample a K γ e₁ e₂ v
    (!₂[TubeOperator.curvature u 0,TubeOperator.curvature u 1] : ℝ²) = frameCurvature lam γ e₁ e₂ v ∧
      (!₂[⟪velocity u,firstFrame u⟫_ℝ,⟪velocity u,secondFrame u⟫_ℝ] : ℝ²) =
        normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (timeVelocity a K γ v.1 v.2) := by
  dsimp only
  constructor
  · ext j
    have H := curvature_sample (a := a) (K := K) (hTube.framed v.2 hv.2) v.1 j
    fin_cases j <;> exact H
  · rfl

theorem model_time_scale {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {ε a : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (ha : a = 1 ∨ a = ε * |Real.log ε| / √2) (u : ℝ × (ℝ × P) → Data) :
    0 < a ∧ (coefficients ε a u).τ = (1,0) ∧
      ((coefficients ε a u).σ = 0 ∨ (coefficients ε a u).σ*a = ε^2*|Real.log ε|) := by
  have hLog : 0 < |Real.log ε| := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le
    (log_lower hε hε')
  have ha₀ : 0 < a := by
    rcases ha with rfl | rfl
    · norm_num
    · positivity
  refine ⟨ha₀,rfl,?_⟩
  by_cases h : a = 1
  · exact Or.inl (by simp [coefficients,h])
  · right
    rw [show (coefficients ε a u).σ = √2*ε by simp [coefficients,h],ha.resolve_left h]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)]

end GPFilament.InnerField
