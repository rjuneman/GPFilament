/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateBudget
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalAuxiliary

/-! # Conversion of the radial and longitudinal estimates into the rate energy -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The derivative part of the rate energy controls a mixed pairing with the scaled coefficient derivative. -/
theorem derivative_mixed_budget {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    (hl : 1 ≤ |Real.log B.ε|) (a : ℝ → ℝ²) {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) :
    √(B.coeffSq (fun s ↦ B.ε • deriv a s))*√(B.transverseEnergy t w u+B.farForm t u) ≤
      B.auxEnergy t w u+energy B a := by
  let E := energy B a
  let U := B.auxEnergy t w u
  let A := B.coeffSq (fun s ↦ B.ε • deriv a s)
  have he := H.scales.2.2.2.1
  have hL := H.scales.1.le
  have hU := Regional.auxEnergy_nonneg H u
  have hA := Projections.coeffSq_nonneg he.le hL (fun s ↦ B.ε • deriv a s)
  have ha := Projections.coeffSq_nonneg he.le hL a
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hAe : A ≤ E := (le_add_of_nonneg_right (mul_nonneg hc ha)).trans
    (le_mul_of_one_le_left (add_nonneg hA (mul_nonneg hc ha)) hl)
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (transverse_far_le_aux H hm hV hu)) (Real.sqrt_nonneg A)
  exact h.trans (by nlinarith only [Real.sq_sqrt hA,Real.sq_sqrt hU,sq_nonneg (√A-√U),hAe,hU,hA])

/-- The diagonal pairing of a first coefficient derivative fits the rate energy. -/
theorem derivative_diagonal_budget {w K B t} (H : IsStaticBackground w K B t)
    (hl : 1 ≤ |Real.log B.ε|) (a : ℝ → ℝ²) :
    B.ε*|Real.log B.ε| * √(B.coeffSq a)*√(B.coeffSq (fun s ↦ B.ε • deriv a s)) ≤ energy B a := by
  let E := energy B a
  let A := B.coeffSq a
  let D := B.coeffSq (fun s ↦ B.ε • deriv a s)
  have he := H.scales.2.2.2.1
  have hL := H.scales.1.le
  have hA := Projections.coeffSq_nonneg he.le hL a
  have hD := Projections.coeffSq_nonneg he.le hL (fun s ↦ B.ε • deriv a s)
  have hC : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hl
  have hh : B.ε*√A*√D ≤ D+B.c*A := by
    have hb := mul_le_mul_of_nonneg_right hC hA
    have h₀ : (B.ε*√A)^2 = B.ε^2*A := by rw [mul_pow,Real.sq_sqrt hA]
    nlinarith only [sq_nonneg (B.ε*√A-√D),Real.sq_sqrt hD,h₀,hb,hD,mul_nonneg ((sq_nonneg _).trans hC) hA]
  calc
    _ = |Real.log B.ε| * (B.ε*√A*√D) := by ring
    _ ≤ E := mul_le_mul_of_nonneg_left hh (abs_nonneg _)

theorem derivative_square_budget {w K B t} (H : IsStaticBackground w K B t) (a : ℝ → ℝ²) :
    |Real.log B.ε| * B.coeffSq (fun s ↦ B.ε • deriv a s) ≤ energy B a := by
  have ha := Projections.coeffSq_nonneg H.scales.2.2.2.1.le H.scales.1.le a
  unfold energy
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by unfold FilamentData.c; positivity)) (abs_nonneg _)

theorem basis_mixed_budget {w K B t} (H : IsStaticBackground w K B t)
    {m : ℝ} (hm : 0 < m) (hV : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    (a : ℝ → ℝ²) {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) :
    (B.c/B.ε)*√(B.coeffSq a)*√(B.transverseEnergy t w u+B.farForm t u) ≤
      B.auxEnergy t w u+energy B a := by
  let E := energy B a
  let A := B.coeffSq a
  let U := B.auxEnergy t w u
  let ℓ := |Real.log B.ε|
  have hε := H.scales.2.2.2.1
  have hA := Projections.coeffSq_nonneg hε.le H.scales.1.le a
  have hD := Projections.coeffSq_nonneg hε.le H.scales.1.le (fun s ↦ B.ε • deriv a s)
  have hU := Regional.auxEnergy_nonneg H u
  have hc : B.c/B.ε = B.ε*ℓ := by unfold FilamentData.c ℓ; field_simp [hε.ne']
  have hs : ((B.ε*ℓ)*√A)^2 ≤ E := by
    rw [mul_pow,Real.sq_sqrt hA,mul_pow]
    unfold E energy FilamentData.c
    have h₀ : B.ε^2*ℓ^2*A = ℓ*(B.ε^2*ℓ*A) := by ring
    rw [h₀]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) (abs_nonneg _)
  rw [hc]
  have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (transverse_far_le_aux H hm hV hu))
    (by positivity : 0 ≤ B.ε*ℓ*√A)
  exact h.trans (by nlinarith only [sq_nonneg ((B.ε*ℓ)*√A-√U),Real.sq_sqrt hU,hs,hU,energy_nonneg H a])

end GPFilament.LiftRate

end
