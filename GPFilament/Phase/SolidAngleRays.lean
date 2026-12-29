/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Expansion
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import GPFilament.Curve.FieldKernel

/-! # Rays and the local spherical one-form -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)

/-- `e` is a unit vector, and the ray from `x` in the direction `e` does not meet the curve `c`. -/
def IsFreeRay (c : ℝ → ℝ³) (x e : ℝ³) : Prop := ‖e‖ = 1 ∧ ∀ s, 0 < ‖x - c s‖ + ⟪x - c s, e⟫_ℝ

/-- The integral of the Biot–Savart field along the ray from infinity to `x` in the direction `e`, evaluated in closed form. -/
def rayPhase (L : ℝ) (c : ℝ → ℝ³) (e x : ℝ³) : ℝ :=
  -(1 / 2 : ℝ) * ∫ s in (0 : ℝ)..L, ⟪deriv c s ×ₑ (x - c s), e⟫_ℝ / (‖x - c s‖ * (‖x - c s‖ + ⟪x - c s, e⟫_ℝ))

open Classical in
/-- The unit phase `e^{iφ}` of a closed curve: `φ` is half the solid angle, and `φ → 0` at infinity. -/
def loopPhase (L : ℝ) (c : ℝ → ℝ³) (x : ℝ³) : ℂ :=
  if h : ∃ e, IsFreeRay c x e then Complex.exp (Complex.I * (rayPhase L c h.choose x : ℂ)) else 1

namespace SolidAngle

open GPFilament.Field

def rayDomain (e : ℝ³) : Set ℝ³ := {v | 0 < ‖v‖ + ⟪v,e⟫_ℝ}

theorem rayDomain_open (e : ℝ³) : IsOpen (rayDomain e) :=
  isOpen_lt continuous_const (continuous_norm.add (continuous_id.inner continuous_const))

theorem rayDomain_ne {e v : ℝ³} (h : v ∈ rayDomain e) : v ≠ 0 := by
  rintro rfl
  simp [rayDomain] at h

theorem rayDomain_iff {e v : ℝ³} (he : ‖e‖ = 1) :
    v ∈ rayDomain e ↔ v ≠ -(‖v‖ • e) := by
  have H := real_inner_le_norm (-v) e
  rw [inner_neg_left,norm_neg,he,mul_one] at H
  have hnorm : ‖v + ‖v‖ • e‖ ^ 2 = 2*‖v‖*(‖v‖+⟪v,e⟫_ℝ) := by
    rw [norm_add_sq_real,norm_smul,Real.norm_of_nonneg (norm_nonneg _),he,mul_one,real_inner_smul_right]
    ring
  change 0 < ‖v‖+⟪v,e⟫_ℝ ↔ _
  constructor
  · intro hp hv
    have hn : v ≠ 0 := rayDomain_ne hp
    have hh := eq_neg_iff_add_eq_zero.mp hv
    rw [hh,norm_zero,zero_pow (by decide)] at hnorm
    exact (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hn)) hp).ne' hnorm.symm
  · intro hv
    by_contra! h
    have hh : ‖v‖ + ⟪v,e⟫_ℝ = 0 := by linarith
    have hn : ‖v + ‖v‖ • e‖ = 0 := by rw [hh,mul_zero] at hnorm; exact eq_zero_of_pow_eq_zero hnorm
    exact hv (eq_neg_iff_add_eq_zero.mpr (norm_eq_zero.mp hn))

private def secant (c : ℝ → ℝ³) (x : ℝ³) (p : ℝ × ℝ) : ℝ³ := p.1 • (x-c p.2)

private theorem dense_nonsecants {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (x : ℝ³) :
    Dense (range (secant c x))ᶜ := by
  have hs : ContDiff ℝ ∞ (secant c x) :=
    contDiff_fst.smul (contDiff_const.sub (hc.comp contDiff_snd))
  apply (hs.differentiable (by simp)).dense_compl_range_of_finrank_lt_finrank
  rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace]
  decide

private theorem normalize_free {c : ℝ → ℝ³} {x y : ℝ³} (hx : ∀ s, x ≠ c s)
    (hy : y ∉ range (secant c x)) :
    IsFreeRay c x (‖y‖⁻¹ • y) := by
  have hy₀ : y ≠ 0 := fun h ↦ hy ⟨(0,0),by simp [secant,h]⟩
  have h : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
  refine ⟨h,fun s ↦ (rayDomain_iff h).mpr ?_⟩
  let v := x-c s
  intro hv
  have hv₀ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx s))
  have hy' : y = (-‖y‖ / ‖v‖) • v := by
    change v = -(‖v‖ • (‖y‖⁻¹ • y)) at hv
    conv_rhs => arg 2; rw [hv]
    rw [← neg_smul,smul_smul,smul_smul]
    have hscalar : -‖y‖ / ‖v‖ * -‖v‖ * ‖y‖⁻¹ = 1 := by
      field_simp [hv₀,norm_ne_zero_iff.mpr hy₀]
    rw [hscalar,one_smul]
  exact hy ⟨(-‖y‖/‖v‖,s),hy'.symm⟩

theorem exists_freeRay_in_cone {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) {x : ℝ³} (hx : ∀ s, x ≠ c s)
    {U : Set ℝ³} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, IsFreeRay c x (‖y‖⁻¹ • y) := by
  obtain ⟨y,hyU,hy⟩ := (dense_nonsecants hc x).inter_open_nonempty U hU hne
  exact ⟨y,hyU,normalize_free hx hy⟩

/-- The local spherical one-form pulled back by radial projection. -/
def omega (e v : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  (1 / (2 * ‖v‖ * (‖v‖+⟪v,e⟫_ℝ))) • innerSL ℝ (cross v e)

theorem omega_eval (e v τ : ℝ³) :
    omega e v τ = ⟪cross v e,τ⟫_ℝ / (2 * ‖v‖ * (‖v‖+⟪v,e⟫_ℝ)) := by
  simp [omega,div_eq_mul_inv,mul_comm]

theorem omega_smooth (e : ℝ³) : ContDiffOn ℝ ∞ (omega e) (rayDomain e) := by
  have hr : ContDiffOn ℝ ∞ (fun v : ℝ³ ↦ ‖v‖) (rayDomain e) :=
    fun v hv ↦ (contDiffAt_norm ℝ (rayDomain_ne hv)).contDiffWithinAt
  have hn : ∀ v ∈ rayDomain e, 2 * ‖v‖ * (‖v‖+⟪v,e⟫_ℝ) ≠ 0 :=
    fun v hv ↦ (mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (rayDomain_ne hv))) hv).ne'
  unfold omega
  apply (contDiffOn_const.div (((contDiffOn_const (c := (2:ℝ))).mul hr).mul
    (hr.add (contDiffOn_id.inner ℝ contDiffOn_const))) hn).smul
  exact ((innerSL ℝ).contDiff.comp ((cross.flip e).contDiff)).contDiffOn

theorem triple_cycle (u v w : ℝ³) :
    ⟪cross u v,w⟫_ℝ = ⟪cross v w,u⟫_ℝ := by
  simp [Field.cross_apply,PiLp.inner_apply,Fin.sum_univ_three,crossProduct]
  ring

theorem rayPhase_eq_omega (L : ℝ) (c : ℝ → ℝ³) (e x : ℝ³) :
    rayPhase L c e x = ∫ s in (0 : ℝ)..L, omega e (x-c s) (-deriv c s) := by
  unfold rayPhase
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  change -(1/2:ℝ) * (⟪cross (deriv c s) (x-c s),e⟫_ℝ / _) = omega e (x-c s) (-deriv c s)
  rw [omega_eval,inner_neg_right,triple_cycle (deriv c s) (x-c s) e]
  rw [show (2:ℝ) * ‖x-c s‖ * (‖x-c s‖+⟪x-c s,e⟫_ℝ) =
    2 * (‖x-c s‖ * (‖x-c s‖+⟪x-c s,e⟫_ℝ)) by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end SolidAngle

theorem exists_freeRay {L : ℝ} (_hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (_hp : Periodic c L) {x : ℝ³} (hx : ∀ s, x ≠ c s) :
    ∃ e, IsFreeRay c x e := by
  obtain ⟨y,_,hy⟩ := SolidAngle.exists_freeRay_in_cone hc hx (U := univ) isOpen_univ univ_nonempty
  exact ⟨_,hy⟩

end GPFilament

end
