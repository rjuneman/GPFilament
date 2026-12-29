/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAngle
public import GPFilament.Phase.Expansion

/-! # The relative phase and a turn of the normal frame -/

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ContDiff InnerProductSpace Matrix Real

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The explicit first terms of the relative phase near the axis. -/
def phaseJet (L lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ :=
  (1 / 2 : ℝ) * (⟪rotPlane (normalCurvature lam c e₁ e₂ s), z⟫_ℝ * Real.log (L * lam / ‖z‖) +
    ⟪loopField L c s, z 0 • e₁ s + z 1 • e₂ s⟫_ℝ)

/-- The normal frame turned by the angle `-2π n s / L`. -/
def turnFrame (L : ℝ) (n : ℤ) (e₁ e₂ : ℝ → ℝ³) : (ℝ → ℝ³) × (ℝ → ℝ³) :=
  let α := fun s : ℝ ↦ -(2 * Real.pi * n / L) * s
  (fun s ↦ Real.cos (α s) • e₁ s + Real.sin (α s) • e₂ s,
    fun s ↦ -Real.sin (α s) • e₁ s + Real.cos (α s) • e₂ s)

namespace RelativePhase

/-- Derivatives of the two vector fields in a turned frame. -/
theorem turn_first_derivative {q : ℝ} {e₁ e₂ : ℝ → ℝ³} {s : ℝ}
    (h₁ : DifferentiableAt ℝ e₁ s) (h₂ : DifferentiableAt ℝ e₂ s) :
    HasDerivAt (fun t ↦ Real.cos (q*t) • e₁ t + Real.sin (q*t) • e₂ t)
      ((-Real.sin (q*s)*q) • e₁ s + Real.cos (q*s) • deriv e₁ s +
        ((Real.cos (q*s)*q) • e₂ s + Real.sin (q*s) • deriv e₂ s)) s := by
  have H := (hasDerivAt_id s).const_mul q
  exact ((H.cos.smul h₁.hasDerivAt).add (H.sin.smul h₂.hasDerivAt)).congr_deriv (by simp only [mul_one,id_eq]; abel)

end RelativePhase

theorem turnFrame_connection {L lam : ℝ} (n : ℤ) {c e₁ e₂ : ℝ → ℝ³}
    (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) :
    frameConnection (turnFrame L n e₁ e₂).1 (turnFrame L n e₁ e₂).2 s =
      frameConnection e₁ e₂ s - 2 * Real.pi * n / L := by
  let q := -(2 * Real.pi * n / L)
  let a := Real.cos (q*s)
  let b := Real.sin (q*s)
  have he₁ := h.smooth_fst.differentiable (by simp)
  have he₂ := h.smooth_snd.differentiable (by simp)
  have hnorm₁ (t : ℝ) : ‖e₁ t‖ = 1 := (h.orthonormal t).norm_eq_one 0
  have hnorm₂ (t : ℝ) : ‖e₂ t‖ = 1 := (h.orthonormal t).norm_eq_one 1
  have e₁₁ : ⟪e₁ s,e₁ s⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,hnorm₁ s,one_pow]
  have e₂₂ : ⟪e₂ s,e₂ s⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,hnorm₂ s,one_pow]
  have e₁₂ (t : ℝ) : ⟪e₁ t,e₂ t⟫_ℝ = 0 :=
    (h.orthonormal t).inner_eq_zero (i := 0) (j := 1) (by decide)
  have e₂₁ : ⟪e₂ s,e₁ s⟫_ℝ = 0 := (real_inner_comm _ _).trans (e₁₂ s)
  have d₁₁ : ⟪deriv e₁ s,e₁ s⟫_ℝ = 0 := by
    have H := deriv_inner_of_const he₁ he₁ (fun t ↦ by
      rw [real_inner_self_eq_norm_sq,hnorm₁ t,one_pow]) s
    rw [real_inner_comm (deriv e₁ s) (e₁ s)] at H
    linarith
  have d₂₂ : ⟪deriv e₂ s,e₂ s⟫_ℝ = 0 := by
    have H := deriv_inner_of_const he₂ he₂ (fun t ↦ by
      rw [real_inner_self_eq_norm_sq,hnorm₂ t,one_pow]) s
    rw [real_inner_comm (deriv e₂ s) (e₂ s)] at H
    linarith
  have d₂₁ : ⟪deriv e₂ s,e₁ s⟫_ℝ = -⟪deriv e₁ s,e₂ s⟫_ℝ := by
    have H := deriv_inner_of_const he₁ he₂ e₁₂ s
    rw [real_inner_comm (deriv e₂ s) (e₁ s)] at H
    linarith
  have hd := (RelativePhase.turn_first_derivative (q := q) (he₁ s) (he₂ s)).deriv
  unfold frameConnection
  change ⟪deriv (fun t ↦ Real.cos (q*t) • e₁ t + Real.sin (q*t) • e₂ t) s,
    -b • e₁ s + a • e₂ s⟫_ℝ = ⟪deriv e₁ s,e₂ s⟫_ℝ + q
  rw [hd]
  change ⟪((-b*q) • e₁ s + a • deriv e₁ s) +
    ((a*q) • e₂ s + b • deriv e₂ s), -b • e₁ s + a • e₂ s⟫_ℝ = _
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    e₁₁,e₂₂,e₁₂,e₂₁,d₁₁,d₂₂,d₂₁,mul_one,mul_zero,zero_add,add_zero]
  have htrig : b^2 + a^2 = 1 := Real.sin_sq_add_cos_sq _
  linear_combination (q + ⟪deriv e₁ s,e₂ s⟫_ℝ) * htrig

/-- A real relative phase in the punctured tube, with axis phase `β`. -/
structure IsRelativePhase {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L ρ₀ : ℝ) (K : Set P) (γ e₁ e₂ : ℝ → P → ℝ³)
    (Φ : ℝ → P → ℝ² → ℝ) (β : ℝ → P → ℝ) : Prop where
  phase : ∀ v ∈ K, ∀ s, ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ →
    loopPhase L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) =
      ((z 0 : ℂ) + (z 1 : ℂ) * Complex.I) / (‖z‖ : ℂ) * Complex.exp (Complex.I * (Φ s v z : ℂ))
  periodic : ∀ v ∈ K, ∀ s, β (s + L) v = β s v ∧
    ∀ z : ℝ², 0 < ‖z‖ → ‖z‖ < ρ₀ → Φ (s + L) v z = Φ s v z
  smooth_axis : ContDiffOn ℝ ∞ (uncurry β) (univ ×ˢ K)

/-- Bounds for the axis phase and the remainder after subtracting the first terms. -/
structure IsPhaseBounded {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (L ρ₀ : ℝ) (N : ℕ) (C : ℝ) (K : Set P) (lam : P → ℝ) (γ e₁ e₂ : ℝ → P → ℝ³)
    (Φ : ℝ → P → ℝ² → ℝ) (β : ℝ → P → ℝ) : Prop where
  axis : ∀ j, 1 ≤ j → j ≤ N → ∀ p ∈ univ ×ˢ K,
    ‖iteratedFDerivWithin ℝ j (uncurry β) (univ ×ˢ K) p‖ ≤ C
  rest : IsTubeSymbol N C ρ₀ 2 1 K
    fun s v z ↦ Φ s v z - β s v - phaseJet L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z

end GPFilament

end
