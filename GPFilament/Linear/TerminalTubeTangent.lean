/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.ChartVariationMotion
import GPFilament.Approximation.ModulationForcing
import GPFilament.Curve.CurveExistenceVelocity

/-! # The tangential velocity of a perturbed constant-speed lift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.TerminalTube

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem abs_primitive_le {L : ℝ} [Fact (0 < L)] {g : ℝ → ℝ} {M : ℝ}
    (hg : Continuous g) (hp : Periodic g L) (hM : 0 ≤ M) (hb : ∀ s, |g s| ≤ M) (s : ℝ) :
    |meanPrimitive L g s| ≤ ‖ChartPrimitive.primitive (L := L)‖ * M := by
  let G := toCircle L g
  have hG : ‖G‖ ≤ M := by
    refine (ContinuousMap.norm_le _ hM).mpr ?_
    intro x
    obtain ⟨u,rfl⟩ := Quotient.exists_rep x
    simpa only [G, toCircle_apply hg hp, Real.norm_eq_abs] using hb u
  have he : ChartPrimitive.primitive G (s : AddCircle L) = meanPrimitive L g s := by
    rw [ChartPrimitive.primitive_apply]
    congr 1
    funext u
    exact toCircle_apply hg hp u
  rw [← he, ← Real.norm_eq_abs]
  exact ((ChartPrimitive.primitive G).norm_coe_le_norm _).trans
    ((ChartPrimitive.primitive (L := L)).le_opNorm G |>.trans
      (mul_le_mul_of_nonneg_left hG (norm_nonneg _)))

theorem lift_tangent_bound {L ell δ d A B F : ℝ} [Fact (0 < L)]
    {γ e₁ e₂ Y Z : ℝ → ℝ³}
    (hγ : IsFramedCurve ell γ e₁ e₂) (hp : Periodic γ L)
    (hY : IsSmoothPeriodic L Y) (hYn : ∀ s, ⟪deriv γ s,Y s⟫_ℝ = 0)
    (hN : IsSmoothPeriodic L (loopField L γ))
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hγ₂ : ∀ s, ‖deriv (deriv γ) s‖ ≤ A)
    (hN₀ : ∀ s, ‖loopField L γ s‖ ≤ B)
    (hY₀ : ∀ s, ‖Y s‖ ≤ δ * F) (s : ℝ) :
    |⟪constantSpeedLift L ell γ (fun u ↦ loopVelocity L δ d ell γ u + Y u) s + Z s, deriv γ s⟫_ℝ| ≤
      ‖ChartPrimitive.primitive (L := L)‖ * (δ * A * (2 * B + F)) + ell * ‖Z s‖ := by
  let V (u : ℝ) := loopVelocity L δ d ell γ u + Y u
  let H (u : ℝ) := loopField L γ u - (tangentialField L ell γ u / ell) • deriv γ u
  let g (u : ℝ) := ⟪deriv (deriv γ) u, V u⟫_ℝ / ell
  have hT : IsSmoothPeriodic L (deriv γ) := (show IsSmoothPeriodic L γ from ⟨hγ.smooth,hp⟩).deriv
  have hH : IsSmoothPeriodic L H := by
    let T (u : ℝ) := ell⁻¹ • deriv γ u
    have hTs : ContDiff ℝ ∞ T := hT.smooth.const_smul _
    have hTp : Periodic T L := fun u ↦ congrArg (ell⁻¹ • ·) (hT.periodic u)
    have hC : ContDiff ℝ ∞ (fun u ↦ tangentialField L ell γ u / ell) :=
      (hN.smooth.inner ℝ hTs).div_const _
    refine ⟨hN.smooth.sub (hC.smul hT.smooth), fun u ↦ ?_⟩
    change loopField L γ (u+L) - (⟪loopField L γ (u+L),T (u+L)⟫_ℝ / ell) • deriv γ (u+L) =
      loopField L γ u - (⟪loopField L γ u,T u⟫_ℝ / ell) • deriv γ u
    rw [hN.periodic u,hTp u,hT.periodic u]
  have hH₀ (u : ℝ) : ‖H u‖ ≤ 2 * B := by
    have hNt := abs_real_inner_le_norm (loopField L γ u) (framedTangent ell γ u)
    rw [hγ.norm_tangent, mul_one] at hNt
    have hD : ‖(tangentialField L ell γ u / ell) • deriv γ u‖ ≤ B := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hγ.pos, hγ.speed,
        div_mul_cancel₀ _ hγ.pos.ne']
      exact hNt.trans (hN₀ u)
    exact (norm_sub_le _ _).trans (by linarith [hN₀ u])
  have hg (u : ℝ) :
      g u = ⟪deriv (deriv γ) u, δ • H u + Y u⟫_ℝ / ell := by
    have hcross : ⟪deriv (deriv γ) u, Field.cross (deriv γ u) (deriv (deriv γ) u)⟫_ℝ = 0 := by
      simp [Field.cross_apply, PiLp.inner_apply, Fin.sum_univ_three, crossProduct]
      ring
    simp only [g,V,loopVelocity,← Field.cross_apply,inner_add_right,real_inner_smul_right,
      hcross,mul_zero,zero_add,H]
  have hgC : Continuous g := (continuous_congr hg).mpr
    ((hT.deriv.smooth.inner ℝ ((hH.smooth.const_smul δ).add hY.smooth)).continuous.div_const _)
  have hgP : Periodic g L := fun u ↦ by
    rw [hg,hg,hT.deriv.periodic u,hH.periodic u,hY.periodic u]
  have hg₀ (u : ℝ) : |g u| ≤ δ * A * (2 * B + F) / ell := by
    rw [hg, abs_div, abs_of_pos hγ.pos]
    apply div_le_div_of_nonneg_right _ hγ.pos.le
    calc
      _ ≤ ‖deriv (deriv γ) u‖ * ‖δ • H u + Y u‖ := abs_real_inner_le_norm _ _
      _ ≤ A * (δ * (2 * B) + δ * F) := by
        apply mul_le_mul (hγ₂ u) _ (norm_nonneg _) hA
        refine (norm_add_le _ _).trans (add_le_add ?_ (hY₀ u))
        rw [norm_smul, Real.norm_of_nonneg hδ]
        exact mul_le_mul_of_nonneg_left (hH₀ u) hδ
      _ = _ := by ring
  have hL₀ := abs_primitive_le hgC hgP (div_nonneg (by positivity) hγ.pos.le) hg₀ s
  have hv : ⟪V s, deriv γ s⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_add_right, CurveExistence.loopVelocity_normal hγ.pos hγ.speed, hYn,
      add_zero]
  have hLift : ⟪constantSpeedLift L ell γ V s, deriv γ s⟫_ℝ = ell * meanPrimitive L g s := by
    rw [constantSpeedLift, inner_add_left, hv, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hγ.speed]
    change meanPrimitive L g s / ell * ell^2 = _
    field_simp [hγ.pos.ne']
  change |⟪constantSpeedLift L ell γ V s + Z s, deriv γ s⟫_ℝ| ≤ _
  rw [inner_add_left,hLift]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos hγ.pos]
    refine (mul_le_mul_of_nonneg_left hL₀ hγ.pos.le).trans_eq ?_
    field_simp [hγ.pos.ne']
  · simpa only [hγ.speed,mul_comm] using abs_real_inner_le_norm (Z s) (deriv γ s)

end GPFilament.TerminalTube
