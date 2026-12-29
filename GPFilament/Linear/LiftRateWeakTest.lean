/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakFieldBound
import GPFilament.Linear.LiftStaticRegularize
import GPFilament.Linear.LiftStaticCartOperator
import GPFilament.Linear.RegionalLongitudinal

/-! # The tangent derivative of the test field in the weak axial pairing -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The extension of the quotient test field, used on the support of the longitudinal cutoff. -/
def weakQuotient (B : FilamentData) (t m : ℝ) (u : ℝ³ → ℂ) (p : Q) : ℂ :=
  u (B.point t p.1 p.2)*smoothReciprocal m (B.V (B.point t p.1 p.2) t)

theorem weakQuotient_smooth {w K B t} (H : IsStaticBackground w K B t) {m : ℝ} (hm : 0 < m)
    {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (weakQuotient B t m u) :=
  (hu.comp (Regional.point_smooth H)).mul ((smoothReciprocal_smooth hm).comp ((Regional.slice_smooth H).comp (Regional.point_smooth H)))

theorem weakQuotient_eq_nhds {w K B t} (H : IsStaticBackground w K B t) {m : ℝ} (hm : 0 < m)
    {u : ℝ³ → ℂ} {p : Q} (hV : m < ‖B.V (B.point t p.1 p.2) t‖) :
    weakQuotient B t m u =ᶠ[𝓝 p]
      (fun x ↦ u x / B.V x t) ∘ uncurry (B.point t) := by
  have h := ((Regional.slice_smooth H).comp (Regional.point_smooth H)).continuous.norm.continuousAt (x := p)
  filter_upwards [h.eventually (p := fun v ↦ m < v) (lt_mem_nhds hV)] with q hq
  unfold weakQuotient
  change m < ‖B.V (B.point t q.1 q.2) t‖ at hq
  rw [smoothReciprocal_eq hm hq.le]
  rfl

/-- The correction that writes the Cartesian tangent derivative using the quotient derivative. -/
def weakTangentCorrection (B : FilamentData) (t m : ℝ) (p : Q) : ℂ :=
  let V := (B.V · t) ∘ uncurry (B.point t)
  (B.cut ‖p.2‖ : ℂ)*along (tangentDirection B t) V p*smoothReciprocal m (V p)

set_option maxHeartbeats 650000 in
theorem weak_tangent_test_eq {w K B t} (H : IsStaticBackground w K B t) {m : ℝ} (hm : 0 < m)
    {p : Q} (_hp : ‖p.2‖ < Regional.radius B) (hV : B.cut ‖p.2‖ ≠ 0 → m < ‖B.V (B.point t p.1 p.2) t‖)
    {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) :
    let T := tangentDirection B t
    let U := u ∘ uncurry (B.point t)
    let V := (B.V · t) ∘ uncurry (B.point t)
    let b := B.cut ‖p.2‖
    along T U p = ((1-b:ℝ):ℂ)*along T U p+(b:ℂ)*V p*along T (weakQuotient B t m u) p+
      weakTangentCorrection B t m p*U p := by
  intro T U V b
  by_cases hb : B.cut ‖p.2‖ = 0
  · simp [b,weakTangentCorrection,hb]
  have hv := hV hb
  have he := weakQuotient_eq_nhds H hm (u := u) hv
  have hV' : ContDiff ℝ ∞ V := (Regional.slice_smooth H).comp (Regional.point_smooth H)
  have hQ : U =ᶠ[𝓝 p] fun q ↦ V q*weakQuotient B t m u q := by
    filter_upwards [he,hV'.continuous.norm.continuousAt.eventually (lt_mem_nhds hv)] with q hq hvq
    have hvq' : V q ≠ 0 := norm_pos_iff.mp (hm.trans hvq)
    rw [hq]
    change U q = V q*(U q/V q)
    field_simp [hvq']
  have hh : along T U p = V p*along T (weakQuotient B t m u) p+along T V p*weakQuotient B t m u p := by
    rw [along_congr_nhds hQ,along_mul (hV'.differentiable (by simp) p) ((weakQuotient_smooth H hm hu).differentiable (by simp) p)]
  have hq : weakQuotient B t m u p = U p*smoothReciprocal m (V p) := rfl
  unfold weakTangentCorrection
  change _ = _+_+(b:ℂ)*along T V p*smoothReciprocal m (V p)*U p
  rw [hq] at hh
  push_cast
  linear_combination (b:ℂ)*hh

/-- The quotient expression used after splitting the tangent derivative of the test field. -/
def weakLongDensity (B : FilamentData) (t m : ℝ) (u : ℝ³ → ℂ) (p : Q) : ℝ :=
  let T := tangentDirection B t
  let U := u ∘ uncurry (B.point t)
  let V := (B.V · t) ∘ uncurry (B.point t)
  let b := B.cut ‖p.2‖
  (1-b)*‖along T U p‖^2+b*‖V p*along T (weakQuotient B t m u) p‖^2

theorem weak_long_density_eq {w K B t} (H : IsStaticBackground w K B t) {m : ℝ} (hm : 0 < m)
    {p : Q} (hp : ‖p.2‖ < Regional.radius B)
    (hV : B.cut ‖p.2‖ ≠ 0 → m < ‖B.V (B.point t p.1 p.2) t‖)
    {u : ℝ³ → ℂ} (hu : ContDiff ℝ ∞ u) :
    Regional.longDensity B t u p = Regional.jac B t p*weakLongDensity B t m u p := by
  have hU := along_tangentDirection H hp.le (f := u) (hu.differentiable (by simp) _)
  unfold Regional.longDensity Regional.longGrad weakLongDensity
  dsimp only
  rw [hU]
  by_cases hb : B.cut ‖p.2‖ = 0
  · rw [hb]
    simp
  have hv := hV hb
  have he := weakQuotient_eq_nhds H hm (u := u) hv
  have hn := norm_pos_iff.mp (hm.trans hv)
  let x := B.point t p.1 p.2
  let R (x : ℝ³) := u x / B.V x t
  have hD : DifferentiableAt ℝ R x := by
    have hV := (Regional.slice_smooth H).differentiable (by simp) x
    have h := (((hasFDerivAt_inv hn).restrictScalars ℝ).comp x hV.hasFDerivAt).differentiableAt
    unfold R
    simp only [div_eq_mul_inv]
    exact (hu.differentiable (by simp) _).mul h
  have hR : quotient (B.V · t) u = fun q ↦ (-Complex.I)*R q := by
    funext q
    unfold quotient R
    rw [div_eq_mul_inv,mul_inv,Complex.inv_I,div_eq_mul_inv]
    ring
  have hnorm : ‖fderiv ℝ (quotient (B.V · t) u) x (B.tangent t p.1)‖ =
      ‖fderiv ℝ R x (B.tangent t p.1)‖ := by
    rw [hR]
    have h := congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (B.tangent t p.1))
      (hD.hasFDerivAt.const_mul (-Complex.I)).fderiv
    rw [h]
    simp
  have hT := along_tangentDirection H hp.le hD
  change _ = _*(_+(B.cut ‖p.2‖)*‖B.V (B.point t p.1 p.2) t*along (tangentDirection B t) (weakQuotient B t m u) p‖^2)
  rw [along_congr_nhds he,hT,norm_mul,mul_pow]
  change _*(_+_*(_*‖fderiv ℝ (quotient (B.V · t) u) x (B.tangent t p.1)‖^2)) = _
  rw [hnorm]

end GPFilament.LiftRate

end
