/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.SeedCurvePhysical
public import GPFilament.Approximation.TubeStepFamilyResidual
import GPFilament.Approximation.ParamJetCalculus
import GPFilament.Approximation.InnerResidualUpdate
import GPFilament.Approximation.TubeComparisonBackground

/-! # From a family of corrected tube profiles to the physical residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.SeedCurve

open InnerField WaveResidual TubeOperator ProfileUpdate PhaseKernel SymbolCalculus
open TubeStep TubeComparison

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem finish_seed_family_tube {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T ε R m₀ G H D : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hm₀ : 0 < m₀) {m J p : ℕ} {M : ℕ → ℝ}
    {V : Set P} (hV : UniqueDiffOn ℝ V)
    {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    (hTube : IsTubeFamily L (m+3) M m₀ (Icc 0 T ×ˢ V) lam γ e₁ e₂)
    (hR : ε * R ≤ m₀^2/(4*(m₀^2+|M 2|))) (hR₀ : 20 ≤ R)
    {op : TubeCoefficients (ℝ × P)} (hOp : IsCurveOperator ε 1 R T V γ e₁ e₂ op)
    {κ Ξ : Family (ℝ × P)} (hH : IsStageScale H ε R (Icc 0 T ×ˢ V))
    (hG : D*H^p ≤ G)
    (hBatch :
      IsStageScale H ε R (Icc 0 T ×ˢ V) →
      ∃ Θ : Family (ℝ × P), (∀ v, Θ v 0 = 0) ∧ (∀ s t y, Θ (s+L,t) y = Θ (s,t) y) ∧
        (∀ v y, 15/32*R ≤ ‖y‖ → Θ v y = 0) ∧
        IsFieldSymbol w m (ε^2*(D*H^p)) 0 0 (uSet (Icc 0 T ×ˢ V)) R Θ ∧
        IsSmallBackground w m (D*H^p) ε (Icc 0 T ×ˢ V) R κ (Ξ+Θ) ∧
        IsFieldSymbol w m ((D*H^p)*ε^(J+1)) (J-3) (J-1) (uSet (Icc 0 T ×ˢ V)) R
          (stageResidual w op (Icc 0 T ×ˢ V) κ (Ξ+Θ))) :
    let Y (v : ℝ × (ℝ × P)) (y : ℝ²) := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
    ∃ Θ : Family (ℝ × P),
      (∀ v, Θ v 0 = 0) ∧ (∀ s t y, Θ (s+L,t) y = Θ (s,t) y) ∧
      (∀ v y, 15/32*R ≤ ‖y‖ → Θ v y = 0) ∧
      IsFieldSymbol w m (ε^2*G) 0 0 (uSet (Icc 0 T ×ˢ V)) R Θ ∧
      IsSmallBackground w m G ε (Icc 0 T ×ˢ V) R κ (Ξ+Θ) ∧
      ∀ W : P → ℝ³ → ℝ → ℂ, ContDiffOn ℝ ∞ (fun z : P × ℝ³ × ℝ ↦ W z.1 z.2.1 z.2.2)
          (V ×ˢ univ ×ˢ Icc 0 T) →
        (∀ v ∈ uSet (Icc 0 T ×ˢ V), ∀ y ∈ ball 0 R,
          W v.2.2 (Y v y) v.2.1 = Complex.exp (κ v y)*innerFactor w ((Ξ+Θ) v) y) →
        IsFieldSymbol w m (G*ε^(J+1)) (J-3) (J-1) (uSet (Icc 0 T ×ˢ V)) R
          (fun v y ↦ gpResidual ε T (W v.2.2) (Y v y) v.2.1 /
            Complex.exp (κ v y + logPart w ((Ξ+Θ) v) y)) := by
  intro Y
  obtain ⟨Θ,hΘ₀,hΘP,hΘS,hΘB,hBg,hErr⟩ := hBatch hH
  have hε := hH.scales.2.1
  refine ⟨Θ,hΘ₀,hΘP,hΘS,field_mono hΘB le_rfl (mul_le_mul_of_nonneg_left hG (sq_nonneg _)),
    small_background_mono le_rfl hG hε.le hBg,?_⟩
  intro W hW he
  have hWp : ∀ q ∈ V, ContDiffOn ℝ ∞ (uncurry (W q)) (univ ×ˢ Icc 0 (1*T)) := by
    intro q hq
    rw [one_mul]
    exact hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz ↦ show (q,z) ∈ V ×ˢ univ ×ˢ Icc 0 T from ⟨hq,hz⟩)
  have he' : ∀ v ∈ uSet (Icc 0 T ×ˢ V), ∀ y ∈ ball 0 R,
      W v.2.2 (pulled ε γ e₁ e₂ (fun x _ ↦ x) v y) (1*v.2.1) =
        Complex.exp (κ v y)*innerFactor w ((Ξ+Θ) v) y := by
    simpa only [one_mul,pulled,Y] using he
  refine field_congr (field_mono hErr le_rfl
    (mul_le_mul_of_nonneg_right hG (pow_nonneg hε.le (J+1)))) (by linarith) ?_
  intro v hv y hy
  have h := family_normalized_residual hw hL hm₀ (c := 1) zero_lt_one hT hε hV hTube hR
    hWp hBg.smooth (background_smooth hw hBg) hOp he' hv hy
  simpa only [one_mul,pulled,Y] using h.symm

end GPFilament.SeedCurve

end
