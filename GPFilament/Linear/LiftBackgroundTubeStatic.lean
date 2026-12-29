/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundDrift
public import GPFilament.Linear.LiftBackgroundModulus
import GPFilament.Linear.PhaseFormJets

/-! # Static slope estimates in the tube and the sharper tangential drift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem tube_static_bounds {w : ℝ → ℝ} {K A : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (hb : IsTubeBackground w K P B μ t) (hg : IsGaugeBackground K B t)
    (he₁ : B.ε ≤ 1) (hLog : 1 ≤ |Real.log B.ε|)
    (hSmall : modulusConstant K P B.d * B.ε ≤ 1)
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ < 8 * B.d/B.ε) (hA : 0 ≤ A)
    (hSl : |modulusSlope (B.V · t) (B.point t s y) (B.tangent t s)| ≤ A*B.ε ∧
      |phaseSlope (B.V · t) (B.point t s y) (B.tangent t s)| ≤ A*B.ε ∧
      (∀ u : ℝ²,
        |modulusSlope (B.V · t) (B.point t s y) (B.normalVector t u s) -
          logDeriv w ‖y‖ * (⟪y,u⟫_ℝ / ‖y‖)| ≤ A*B.ε*‖u‖ ∧
        |phaseSlope (B.V · t) (B.point t s y) (B.normalVector t u s) -
          ⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖^2| ≤ A*B.ε*|Real.log B.ε| * ‖u‖)) :
    let x := B.point t s y
    |‖B.v s y t‖ / w ‖y‖ - 1| ≤ Real.exp 1 * modulusConstant K P B.d * B.ε ∧
    |phaseDrift B.c (B.V · t) (B.Y · t) x (B.tangent t s)| ≤ (2*A+K)*B.ε*|Real.log B.ε| ∧
    (∀ u : ℝ², |phaseDrift B.c (B.V · t) (B.Y · t) x (B.normalVector t u s) -
      2 * (⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖^2)| ≤ (2*A+K)*B.ε*|Real.log B.ε| * ‖u‖) ∧
    (‖y‖ < 5*B.d/B.ε → |phaseDrift B.c (B.V · t) (B.Y · t) x (B.tangent t s)| ≤
      (2*A+K^2+2*K)*(B.ε+B.c*‖y‖)) := by
  intro x
  have he := hb.positive.2.2.1
  have hK := hb.positive.1.le.trans hb.scales.1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hTube := (hb.tubes t hb.scales.2.2.2).framed
  have hθ : |phaseSlope (B.V · t) x (B.tangent t s)| ≤ A*B.ε := hSl.2.1
  have hDr (u : ℝ³) :
      |phaseDrift B.c (B.V · t) (B.Y · t) x u| ≤
        2*|phaseSlope (B.V · t) x u| + B.c*|⟪B.Y x t,u⟫_ℝ| := by
    unfold phaseDrift
    exact (abs_sub _ _).trans_eq (by
      rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)])
  have hAℓ := le_mul_of_one_le_right (show 0 ≤ A*B.ε by positivity) hLog
  refine ⟨tube_modulus_error hw hb he₁ hSmall s y hr hy,?_,?_,?_⟩
  · have H := c_velocity_le hg he x (B.tangent t s)
    rw [show ‖B.tangent t s‖ = 1 from hTube.norm_tangent s,mul_one] at H
    exact ((hDr _).trans (add_le_add (mul_le_mul_of_nonneg_left (hθ.trans hAℓ) (by norm_num))
      H)).trans_eq (by ring)
  · intro u
    let n := B.normalVector t u s
    have H := c_velocity_le hg he x n
    have hn : ‖n‖ = ‖u‖ := hTube.normal_norm s u
    rw [hn] at H
    have hAng := (hSl.2.2 u).2
    rw [phaseDrift,show 2 * phaseSlope (B.V · t) x n - B.c * ⟪B.Y x t,n⟫_ℝ -
        2 * (⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖^2) =
      2 * (phaseSlope (B.V · t) x n - ⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖^2) -
        B.c * ⟪B.Y x t,n⟫_ℝ by ring]
    have H₁ : |2 * (phaseSlope (B.V · t) x n - ⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖^2)| ≤
        2*(A*B.ε*|Real.log B.ε| * ‖u‖) := by
      rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hAng (by norm_num)
    have H₂ := H
    rw [← abs_of_nonneg hc,← abs_mul] at H₂
    exact ((abs_sub _ _).trans (add_le_add H₁ H₂)).trans_eq (by ring)
  · intro hy'
    have H := c_velocity_tangent (s := s) hb hg hLog hy'
    refine ((hDr _).trans (add_le_add (mul_le_mul_of_nonneg_left hθ (by norm_num)) H)).trans ?_
    nlinarith only [mul_nonneg (sq_nonneg K) (mul_nonneg hc (norm_nonneg y)),
      mul_nonneg (show 0 ≤ 2*K by positivity) he.le,
      mul_nonneg (show 0 ≤ 2*A by positivity) (mul_nonneg hc (norm_nonneg y))]

end GPFilament.LiftBackground
