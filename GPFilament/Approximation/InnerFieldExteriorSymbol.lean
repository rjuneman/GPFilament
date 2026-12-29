/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldCutoffPhase

/-! # Tube symbols on the exterior part of the inner disc -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.InnerField

open PhaseKernel SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev exteriorDisc (R : ℝ) : Set ℝ² := {y | 3 < ‖y‖ ∧ ‖y‖ < R}

theorem exteriorDisc_open (R : ℝ) : IsOpen (exteriorDisc R) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem exteriorDisc_subset (R : ℝ) : exteriorDisc R ⊆ ball 0 R :=
  fun _ hy ↦ mem_ball_zero_iff.mpr hy.2

theorem exterior_tube_symbol {n : ℕ} {a : ℤ} {b : ℕ} {ε C ρ R G : ℝ} {K : Set P}
    {f : ℝ → P → ℝ² → F} (hK : UniqueDiffOn ℝ K) (hε : 0 < ε)
    (hρ : ε*R ≤ ρ) (hρ₁ : ρ ≤ 1) (hG : 1 ≤ G) (hlog : |Real.log ε| ≤ G)
    (hf : IsTubeSymbol n C ρ a b K f) :
    IsSymbol n ((6:ℝ)^n*max 0 C*(2:ℝ)^a.natAbs*(3:ℝ)^b * ε^a * G^b) a
      (univ ×ˢ K) (exteriorDisc R) (fun v y ↦ f v.1 v.2 (ε • y)) := by
  let V := exteriorDisc R
  let S : Set (ℝ × P) := univ ×ˢ K
  have H := scaled_tube_envelope (D := V) hK (exteriorDisc_open R) hε
    (fun y hy ↦ (by norm_num : (1:ℝ)/2 ≤ 3).trans hy.1.le)
    (fun y hy ↦ (mul_lt_mul_of_pos_left hy.2 hε).trans_le hρ) hf
  refine Envelope.toSymbol (H.mono ?_)
  intro y hy
  have hr : 0 < ‖y‖ := (by norm_num : (0:ℝ) < 3).trans hy.1
  have hr' : ‖y‖ ≤ scale y := le_add_of_nonneg_left zero_le_one
  have hs : scale y ≤ 2*‖y‖ := by unfold scale; linarith [hy.1]
  have hερ : ε * ‖y‖ ≤ 1 := (((mul_lt_mul_of_pos_left hy.2 hε).le).trans hρ).trans hρ₁
  have hL : 1+|Real.log (ε*‖y‖)| ≤ 3*G :=
    scaled_log_bound hε hG hlog (by linarith [hy.1]) hερ
  have hpow : ‖y‖^a ≤ (2:ℝ)^a.natAbs * scale y ^ (a:ℝ) := by
    cases a with
    | ofNat a =>
      change ‖y‖ ^ (a:ℤ) ≤ (2:ℝ)^a * scale y ^ (a:ℝ)
      rw [zpow_natCast,Real.rpow_natCast]
      exact (pow_le_pow_left₀ hr.le hr' a).trans (le_mul_of_one_le_left
        (by positivity [scale_pos y]) (one_le_pow₀ (by norm_num)))
    | negSucc a =>
      have hae : Int.negSucc a = -((a+1:ℕ):ℤ) := by omega
      rw [hae,Int.natAbs_neg,zpow_neg,zpow_natCast,Int.cast_neg,Int.cast_natCast,
        Real.rpow_neg (scale_pos y).le,Real.rpow_natCast]
      change (‖y‖^(a+1))⁻¹ ≤ (2:ℝ)^(a+1) * (scale y^(a+1))⁻¹
      have h := pow_le_pow_left₀ (scale_pos y).le hs (a+1)
      rw [mul_pow] at h
      rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (scale_pos y) _),mul_comm,← div_eq_mul_inv,
        div_le_iff₀ (pow_pos hr _)]
      exact h
  have hC : 0 ≤ max 0 C := le_max_left _ _
  have hA : 0 ≤ ε^a := zpow_nonneg hε.le _
  have hP : 0 ≤ scale y ^ (a:ℝ) := Real.rpow_nonneg (scale_pos y).le _
  rw [norm_smul,Real.norm_of_nonneg hε.le,mul_zpow]
  calc
    _ ≤ (6:ℝ)^n*(max 0 C*(ε^a*((2:ℝ)^a.natAbs*scale y^(a:ℝ)))*((3*G)^b)) := by
      have h₁ : 0 ≤ (2:ℝ)^a.natAbs*scale y^(a:ℝ) := by positivity
      gcongr
      exact le_max_right _ _
    _ = _ := by rw [mul_pow]; ring

end GPFilament.InnerField
