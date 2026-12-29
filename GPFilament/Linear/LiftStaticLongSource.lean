/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticTubeOperator
import GPFilament.Linear.LiftStaticAxial
import GPFilament.Linear.RegionalCoreEnergy

/-! # The source of a polarised longitudinal square -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem along_horizontal_tangent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w K B t} (H : IsStaticBackground w K B t) {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B)
    (f : Q → E) :
    along (horizontal (B.e₁ · t) (B.e₂ · t)) f p =
      (Regional.lam B t * tubeMetric B t p) • along (tangentDirection B t) f p := by
  have hn := (mul_pos H.tube.framed.pos (tubeMetric_pos H hp)).ne'
  let a := Regional.lam B t * tubeMetric B t p
  let d := fderiv ℝ f p
  change d (horizontal (B.e₁ · t) (B.e₂ · t) p) =
    a • d (a⁻¹ • horizontal (B.e₁ · t) (B.e₂ · t) p)
  rw [map_smul,smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem long_flux_identity {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) {f g : Q → ℂ} {m : Q → ℝ}
    (hF : DifferentiableAt ℝ (along (tangentDirection B t) f) p)
    (hg : DifferentiableAt ℝ g p) (hm : DifferentiableAt ℝ m p) :
    let T := tangentDirection B t
    let j := Regional.lam B t * tubeMetric B t p
    j * (m p * ⟪along T f p,along T g p⟫_ℝ) =
      -(j * ⟪along T (fun q ↦ m q • along T f q) p,g p⟫_ℝ) +
        along (horizontal (B.e₁ · t) (B.e₂ · t)) (fun q ↦ ⟪m q • along T f q,g q⟫_ℝ) p := by
  intro T j
  have hh : DifferentiableAt ℝ (fun q ↦ m q • along T f q) p := hm.smul hF
  rw [along_horizontal_tangent H hp,along_inner hh hg,real_inner_smul_left]
  change _ = -(j * _) + j * (_ + _)
  ring

set_option maxHeartbeats 1000000 in
theorem integrate_long_flux {w K B t} (H : IsStaticBackground w K B t) {r : ℝ} (hr : r < B.R)
    {f g : Q → ℂ} {m : Q → ℝ}
    (hF : ∀ p : Q, ‖p.2‖ ≤ B.R → DifferentiableAt ℝ (along (tangentDirection B t) f) p)
    (hg : Differentiable ℝ g) (hm : Differentiable ℝ m)
    (hc : ContDiff ℝ ∞ (fun p ↦ ⟪m p • along (tangentDirection B t) f p,g p⟫_ℝ))
    (hperiod : ∀ y, Periodic (fun s ↦ ⟪m (s,y) • along (tangentDirection B t) f (s,y),g (s,y)⟫_ℝ) B.L)
    (hs : ∀ s y, r ≤ ‖y‖ → ⟪m (s,y) • along (tangentDirection B t) f (s,y),g (s,y)⟫_ℝ = 0)
    (hI₁ : let T := tangentDirection B t
      IntegrableOn (fun p ↦ (Regional.lam B t * tubeMetric B t p) *
        (m p * ⟪along T f p,along T g p⟫_ℝ)) (Ioc 0 B.L ×ˢ ball 0 B.R))
    (hI₂ : let T := tangentDirection B t
      IntegrableOn (fun p ↦ -(Regional.lam B t * tubeMetric B t p) *
        ⟪along T (fun q ↦ m q • along T f q) p,g p⟫_ℝ) (Ioc 0 B.L ×ˢ ball 0 B.R)) :
    let T := tangentDirection B t
    (∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R, (Regional.lam B t * tubeMetric B t (s,y)) *
      (m (s,y) * ⟪along T f (s,y),along T g (s,y)⟫_ℝ)) =
    ∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R, -(Regional.lam B t * tubeMetric B t (s,y)) *
      ⟪along T (fun q ↦ m q • along T f q) (s,y),g (s,y)⟫_ℝ := by
  intro T
  let V := ball (0 : ℝ²) B.R
  let A (p : Q) := (Regional.lam B t * tubeMetric B t p) *
    (m p * ⟪along T f p,along T g p⟫_ℝ)
  let B₀ (p : Q) := -(Regional.lam B t * tubeMetric B t p) *
    ⟪along T (fun q ↦ m q • along T f q) p,g p⟫_ℝ
  let J (s : ℝ) (y : ℝ²) := ⟪m (s,y) • along T f (s,y),g (s,y)⟫_ℝ
  have he (s : ℝ) {y : ℝ²} (hy : y ∈ V) :
      A (s,y) = B₀ (s,y) + horizontalDeriv (B.e₁ · t) (B.e₂ · t) J s y := by
    have hy' := (mem_ball_zero_iff.mp hy).le
    have hR : B.R ≤ Regional.radius B := by
      rw [Regional.radius]
      unfold FilamentData.R
      exact div_le_div_of_nonneg_right (by linarith [H.scales.2.2.2.2.1]) H.scales.2.2.2.1.le
    have h := long_flux_identity H (p := (s,y)) (hy'.trans hR) (f := f) (g := g) (m := m)
      (hF (s,y) hy') (hg (s,y)) (hm (s,y))
    dsimp only at h
    change A (s,y) = -( (Regional.lam B t * tubeMetric B t (s,y)) *
      ⟪along T (fun q ↦ m q • along T f q) (s,y),g (s,y)⟫_ℝ) +
      along (horizontal (B.e₁ · t) (B.e₂ · t)) (uncurry J) (s,y) at h
    rw [along_horizontal_eq (g := J) (hc.differentiable (by simp) (s,y))] at h
    simpa only [A,B₀,neg_mul] using h
  have hz : (∫ s in (0 : ℝ)..B.L, ∫ y in V, horizontalDeriv (B.e₁ · t) (B.e₂ · t) J s y) = 0 :=
    axial_integral_zero H.scales.1 hr hc hperiod hs
  have hL := H.scales.1.le
  let IA (s : ℝ) := ∫ y in V, A (s,y)
  let IB (s : ℝ) := ∫ y in V, B₀ (s,y)
  have hIA : IntervalIntegrable IA volume 0 B.L := by
    apply Regional.intervalIntegrable_nested measurableSet_ball
    rwa [uIoc_of_le hL]
  have hIB : IntervalIntegrable IB volume 0 B.L := by
    apply Regional.intervalIntegrable_nested measurableSet_ball
    rwa [uIoc_of_le hL]
  have he' : (fun s ↦ ∫ y in V, horizontalDeriv (B.e₁ · t) (B.e₂ · t) J s y) =ᶠ[ae (volume.restrict (Ioc 0 B.L))]
      fun s ↦ IA s - IB s := by
    have h₁ : IntegrableOn A (Ioc 0 B.L ×ˢ V) := hI₁
    have h₂ : IntegrableOn B₀ (Ioc 0 B.L ×ˢ V) := hI₂
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at h₁ h₂
    filter_upwards [h₁.prod_right_ae,h₂.prod_right_ae] with s h₁s h₂s
    rw [← integral_sub h₁s h₂s]
    exact setIntegral_congr_fun measurableSet_ball fun y hy ↦
      (eq_sub_of_add_eq' (he s hy).symm)
  rw [intervalIntegral.integral_of_le hL,integral_congr_ae he',← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_sub hIA hIB] at hz
  exact sub_eq_zero.mp hz

end GPFilament.LiftStatic

end
