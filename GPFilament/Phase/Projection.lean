/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ProjectionBase
public import GPFilament.Phase.ProjectionIdentity
public import GPFilament.Phase.ProjectionIntegral
public import GPFilament.Phase.ProjectionRemainder
public import GPFilament.Phase.ProjectionSource

@[expose] public noncomputable section

open Set MeasureTheory Function
open scoped ContDiff InnerProductSpace Real Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- P5. The first translation moments give the curve defect, with a remainder
of order `ε |log ε|` through the prescribed parameter derivative order. -/
theorem moment_velocity {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (M : ℕ → ℝ) :
    ∃ ρ₀ > 0, ∀ N, ∃ C, ∀ {K : Set P} {lam : P → ℝ}
      {γ e₁ e₂ X : ℝ → P → ℝ³}, Convex ℝ K → UniqueDiffOn ℝ K →
      IsTubeFamily L (N+5) M m K lam γ e₁ e₂ →
      ∀ {δ ε : ℝ}, 0 < δ → δ < ρ₀ → 0 < ε → ε ≤ Real.exp (-1) → 2*ε ≤ δ →
        let E := fun p : ℝ × P ↦
          translationMoment w (δ/ε)
            (firstSource w L (lam p.2) ε (γ · p.2) (e₁ · p.2) (e₂ · p.2) (X · p.2) p.1) -
          (π * w (δ/ε)^2) • rotPlane
            (curveDefect w L (lam p.2) ε (δ/ε) (γ · p.2) (e₁ · p.2) (e₂ · p.2) (X · p.2) p.1)
        ContDiffOn ℝ N E (univ ×ˢ K) ∧ ∀ n ≤ N, ∀ p ∈ univ ×ˢ K,
          ‖iteratedFDerivWithin ℝ n E (univ ×ˢ K) p‖ ≤ C * ε * |Real.log ε| := by
  obtain ⟨ρ,hρ,hP2⟩ := biot_savart_expansion (P := P) hL hm M
  refine ⟨ρ,hρ,fun N ↦ ?_⟩
  obtain ⟨C,hC⟩ := hP2 N
  let A : ℝ →L[ℝ] ℝ² := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 1 2)
  let B : ℝ →L[ℝ] ℝ² := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (-2))
  -- The constants in the component bound are explicit in the symbol and family bounds.
  obtain ⟨D,hD,hDb⟩ := projection_radial_decay hw
  let G (y : ℝ²) := (1+|Real.log ‖y‖|)/(1+‖y‖)^3
  let C₀ := projectionBound N |C| M * D * (∫ y, G y)
  refine ⟨(‖A‖+‖B‖)*C₀,?_⟩
  intro K lam γ e₁ e₂ X hK hu hf δ ε hδ hδρ hε hε₁ _hδε
  let S : Set (ℝ × P) := univ ×ˢ K
  let R := δ/ε
  let V : Set ℝ² := Metric.ball 0 R \ {0}
  let f (s : ℝ) (v : P) (z : ℝ²) :=
    loopBiotSavart L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) -
      biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z
  have hsym : IsTubeSymbol N |C| ρ 1 1 K f := by
    have H := (hC hK hu hf).2
    exact ⟨H.smooth,fun n k hnk s v hv z hz hz' ↦
      (H.bound n k hnk s v hv z hz hz').trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity))⟩
  have hframe (e : ℝ → P → ℝ³) (h : IsBoundedFamily (N+5) M K e) :
      IsBoundedFamily N M K e :=
    ⟨h.smooth,fun n hn ↦ h.bound n (by omega)⟩
  let a (y : ℝ²) := w ‖y‖ * deriv w ‖y‖ / ‖y‖
  let F (e : ℝ → P → ℝ³) (p : ℝ × P) (y : ℝ²) := a y * ⟪f p.1 p.2 (ε • y),e p.1 p.2⟫_ℝ
  let U (e : ℝ → P → ℝ³) (p : ℝ × P) := ∫ y in Metric.ball 0 R, F e p y
  have H (e : ℝ → P → ℝ³) (he : IsBoundedFamily N M K e) :
      (∀ p ∈ S, IntegrableOn (F e p) (Metric.ball 0 R)) ∧ ContDiffOn ℝ N (U e) S ∧
        ∀ n ≤ N, ∀ p ∈ S, ‖iteratedFDerivWithin ℝ n (U e) S p‖ ≤ C₀*ε*|Real.log ε| :=
    projection_integral_component_explicit hw (abs_nonneg C) hK hu hsym he hD hDb hε hε₁ hδρ
  have H₁ := H e₁ (hframe e₁ hf.fst)
  have H₂ := H e₂ (hframe e₂ hf.snd)
  let E := fun p : ℝ × P ↦
    translationMoment w R (firstSource w L (lam p.2) ε (γ · p.2) (e₁ · p.2) (e₂ · p.2) (X · p.2) p.1) -
    (π * w R^2) • rotPlane (curveDefect w L (lam p.2) ε R (γ · p.2) (e₁ · p.2) (e₂ · p.2) (X · p.2) p.1)
  have hR : 0 < R := div_pos hδ hε
  have hz (y : ℝ²) (hy : y ∈ V) : y ≠ 0 ∧ ε*‖y‖ < ρ := by
    refine ⟨fun h ↦ hy.2 (by simp [h]),?_⟩
    have H := Metric.mem_ball.mp hy.1
    rw [dist_zero_right] at H
    exact (by nlinarith [(lt_div_iff₀ hε).mp H] : ε*‖y‖ < δ).trans hδρ
  have hE : EqOn E (fun p ↦ A (U e₁ p) + B (U e₂ p)) S := by
    intro p hp
    let T (y : ℝ²) := normalComponents (e₁ · p.2) (e₂ · p.2) p.1 (f p.1 p.2 (ε • y))
    have hTc : ContinuousOn T V := by
      have hc : Continuous (fun y : ℝ² ↦ (p, ε • y)) := by fun_prop
      have hm : MapsTo (fun y : ℝ² ↦ (p, ε • y)) V
          (S ×ˢ {z : ℝ² | 0 < ‖z‖ ∧ ‖z‖ < ρ}) := by
        intro y hy
        refine ⟨hp, ?_⟩
        change 0 < ‖ε • y‖ ∧ ‖ε • y‖ < ρ
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
        exact ⟨mul_pos hε (norm_pos_iff.mpr (hz y hy).1), (hz y hy).2⟩
      have H := hsym.smooth.continuousOn.comp hc.continuousOn hm
      change ContinuousOn (fun y ↦ normalComponents (e₁ · p.2) (e₂ · p.2) p.1
        (f p.1 p.2 (ε • y))) V
      exact (continuous_normalComponents _ _ _).comp_continuousOn H
    have hTb (y : ℝ²) (hy : y ∈ V) :
        ‖T y‖ ≤ (4*|C| *ε*|Real.log ε|)*(‖y‖*(1+|Real.log ‖y‖|)) := by
      exact projection_remainder_pointwise (abs_nonneg C) hsym p.1 hp.2 (hf.framed _ hp.2)
        hε hε₁ y (hz y hy).1 (hz y hy).2
    let Dp (y : ℝ²) := a y • T y
    have hDp (y : ℝ²) : Dp y = F e₁ p y • EuclideanSpace.single 0 1 +
        F e₂ p y • EuclideanSpace.single 1 1 := by
      ext j
      fin_cases j <;> simp [Dp,F,T,normalComponents]
    have hDi : IntegrableOn Dp (Metric.ball 0 R) := by
      rw [funext hDp]
      exact ((H₁.1 p hp).smul_const _).add ((H₂.1 p hp).smul_const _)
    have hI := projection_exact_identity hw hL hε hR (hf.framed _ hp.2) (X · p.2) p.1 T
      (fun _ ↦ rfl) hTc hDi
      (fun j ↦ projection_source_integrable hw hL hε hR (hf.framed _ hp.2)
        (X · p.2) p.1 T (fun _ ↦ rfl) hTc (by positivity) hTb j)
    change E p = _ at hI
    rw [hI]
    change (2:ℝ) • rotPlane (∫ y in Metric.ball 0 R, Dp y) = _
    rw [funext hDp]
    rw [integral_add ((H₁.1 p hp).smul_const _) ((H₂.1 p hp).smul_const _),
      integral_smul_const,integral_smul_const]
    ext j
    fin_cases j <;> simp [rotPlane,A,B,U,mul_comm]
  have hA := A.contDiff.comp_contDiffOn H₁.2.1
  have hB := B.contDiff.comp_contDiffOn H₂.2.1
  refine ⟨(hA.add hB).congr hE,?_⟩
  intro n hn p hp
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hu
  rw [iteratedFDerivWithin_congr hE hp n]
  have hC₀ : 0 ≤ C₀ := mul_nonneg
    (mul_nonneg (projectionBound_nonneg (abs_nonneg C) M) hD)
    (integral_nonneg (fun y ↦ by dsimp [G]; positivity))
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  change ‖(iteratedFDerivWithin ℝ n ((A ∘ U e₁) + (B ∘ U e₂)) S p) v‖ ≤ _
  have hnN : (n : WithTop ℕ∞) ≤ N := by exact_mod_cast hn
  rw [iteratedFDerivWithin_add_apply ((hA.of_le hnN) p hp)
    ((hB.of_le hnN) p hp) hS hp,
    A.iteratedFDerivWithin_comp_left ((H₁.2.1.of_le hnN) p hp) hS hp le_rfl,
    B.iteratedFDerivWithin_comp_left ((H₂.2.1.of_le hnN) p hp) hS hp le_rfl]
  change ‖A ((iteratedFDerivWithin ℝ n (U e₁) S p) v) +
    B ((iteratedFDerivWithin ℝ n (U e₂) S p) v)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have h₁ := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((iteratedFDerivWithin ℝ n (U e₁) S p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (H₁.2.2 n hn p hp) (by positivity))) (norm_nonneg A))
  have h₂ := (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((iteratedFDerivWithin ℝ n (U e₂) S p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (H₂.2.2 n hn p hp) (by positivity))) (norm_nonneg B))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end GPFilament
