/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticFlux
public import GPFilament.Linear.LiftStaticLongitudinal
import GPFilament.Linear.MovingCalculus

/-! # The longitudinal pairing density in the horizontal coordinates -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem longPairingDensity_coord {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B)
    {f u : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u)
    (hV : B.cut ‖p.2‖ ≠ 0 → B.V (B.point t p.1 p.2) t ≠ 0) :
    let T := tangentDirection B t
    let V := (B.V · t) ∘ uncurry (B.point t)
    let f₀ := f ∘ uncurry (B.point t)
    let u₀ := u ∘ uncurry (B.point t)
    let f₁ (p : Q) := f₀ p / V p
    let u₁ (p : Q) := u₀ p / V p
    longPairingDensity B t f u p =
      (Regional.lam B t * tubeMetric B t p) *
        ((1 - B.cut ‖p.2‖) * ⟪along T f₀ p,along T u₀ p⟫_ℝ +
          B.cut ‖p.2‖ * (‖V p‖ ^ 2 * ⟪along T f₁ p,along T u₁ p⟫_ℝ)) := by
  intro T V f₀ u₀ f₁ u₁
  let R (h : ℝ³ → ℂ) := fun x ↦ h x / B.V x t
  let x := B.point t p.1 p.2
  let d := B.tangent t p.1
  let b := B.cut ‖p.2‖
  have he (h : ℝ³ → ℂ) : quotient (B.V · t) h = fun x ↦ (-Complex.I) * R h x := by
    funext x
    unfold quotient R
    rw [div_eq_mul_inv,mul_inv,show Complex.I⁻¹ = -Complex.I from Complex.inv_I,
      div_eq_mul_inv]
    ring
  have hi (a b : ℂ) : ⟪-Complex.I * a,-Complex.I * b⟫_ℝ = ⟪a,b⟫_ℝ := by
    simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im]
    ring
  have hf₀ : along T f₀ p = fderiv ℝ f x d :=
    along_tangentDirection H hp (hf.differentiable (by simp) x)
  have hu₀ : along T u₀ p = fderiv ℝ u x d :=
    along_tangentDirection H hp (hu.differentiable (by simp) x)
  unfold longPairingDensity
  change (Regional.lam B t * tubeMetric B t p) * ((1 - b) *
    ⟪fderiv ℝ f x d,fderiv ℝ u x d⟫_ℝ + b * _) =
    (Regional.lam B t * tubeMetric B t p) * ((1 - b) *
      ⟪along T f₀ p,along T u₀ p⟫_ℝ + b * (‖V p‖ ^ 2 * ⟪along T f₁ p,along T u₁ p⟫_ℝ))
  rw [hf₀,hu₀]
  by_cases hb : b = 0
  · simp only [hb,zero_mul,add_zero]
  · have hd (h : ℝ³ → ℂ) (hh : ContDiff ℝ ∞ h) : DifferentiableAt ℝ (R h) x := by
      have hV' := (Regional.slice_smooth H).differentiable (by simp) x
      have hinv := (((hasFDerivAt_inv (hV hb)).restrictScalars ℝ).comp x hV'.hasFDerivAt).differentiableAt
      unfold R
      simp_rw [div_eq_mul_inv]
      exact (hh.differentiable (by simp) x).mul hinv
    have hg₁ : along T f₁ p = fderiv ℝ (R f) x d :=
      along_tangentDirection H hp (hd f hf)
    have hg₂ : along T u₁ p = fderiv ℝ (R u) x d :=
      along_tangentDirection H hp (hd u hu)
    have hq (h : ℝ³ → ℂ) (hh : ContDiff ℝ ∞ h) :
        fderiv ℝ (quotient (B.V · t) h) x d = -Complex.I * fderiv ℝ (R h) x d := by
      rw [he h]
      exact congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A d)
        ((hd h hh).hasFDerivAt.const_mul (-Complex.I)).fderiv
    rw [hg₁,hg₂,hq f hf,hq u hu,hi]
    rfl

end GPFilament.LiftStatic

end
