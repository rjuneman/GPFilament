/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAngleRays

/-! # Cross-product identities and the differential of the spherical one-form -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.SolidAngle

open GPFilament.Field

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem cross_cross (u v w : ℝ³) :
    cross u (cross v w) = ⟪u,w⟫_ℝ • v - ⟪u,v⟫_ℝ • w := by
  ext i
  fin_cases i <;> simp [crossProduct,PiLp.inner_apply,Fin.sum_univ_three] <;> ring

theorem cross_inner_cross (p q w τ : ℝ³) :
    ⟪cross p q,cross w τ⟫_ℝ = ⟪p,w⟫_ℝ *⟪q,τ⟫_ℝ - ⟪p,τ⟫_ℝ *⟪q,w⟫_ℝ := by
  simp [crossProduct,PiLp.inner_apply,Fin.sum_univ_three]
  ring

theorem inner_cross_self_left (u v : ℝ³) : ⟪cross u v,u⟫_ℝ = 0 := by
  rw [← triple_cycle u u v,Field.cross_self,inner_zero_left]

theorem inner_cross_self_right (u v : ℝ³) : ⟪cross u v,v⟫_ℝ = 0 := by
  rw [triple_cycle,Field.cross_self,inner_zero_left]

def radial (v : ℝ³) : ℝ³ →L[ℝ] ℝ := ‖v‖⁻¹ • innerSL ℝ v

theorem radial_eval (v w : ℝ³) : radial v w = ⟪v,w⟫_ℝ / ‖v‖ := by
  simp [radial,div_eq_mul_inv,mul_comm]

theorem hasFDerivAt_radial {v : ℝ³} (hv : v ≠ 0) : HasFDerivAt norm (radial v) v := by
  have H := (hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  rw [Real.sqrt_sq (norm_nonneg v)] at H
  simp only [Real.sqrt_sq (norm_nonneg _)] at H
  apply H.congr_fderiv
  ext w
  simp [radial]
  field_simp [norm_ne_zero_iff.mpr hv]

/-- The derivative in the first variable of the one-form. -/
theorem omega_differential {e v : ℝ³} (hv : v ∈ rayDomain e) (w τ : ℝ³) :
    fderiv ℝ (omega e) v w τ =
      (⟪cross w e,τ⟫_ℝ * (‖v‖*(‖v‖+⟪v,e⟫_ℝ)) -
        ((2*‖v‖+⟪v,e⟫_ℝ)*(⟪v,w⟫_ℝ /‖v‖)+‖v‖*⟪e,w⟫_ℝ)*⟪cross v e,τ⟫_ℝ) /
          (2*(‖v‖*(‖v‖+⟪v,e⟫_ℝ))^2) := by
  have hr := hasFDerivAt_radial (rayDomain_ne hv)
  have he := (innerSL ℝ e).hasFDerivAt (x := v)
  have hD := ((hr.const_mul (2:ℝ)).mul (hr.add he))
  have hpos : 0 < 2*‖v‖*(‖v‖+⟪v,e⟫_ℝ) :=
    mul_pos (mul_pos (by norm_num) (norm_pos_iff.mpr (rayDomain_ne hv))) hv
  have hD' := hD.congr_of_eventuallyEq (Eventually.of_forall (fun z : ℝ³ ↦
    show 2*‖z‖*(‖z‖+⟪z,e⟫_ℝ) = _ by change _ = 2*‖z‖*(‖z‖+⟪e,z⟫_ℝ); rw [real_inner_comm z e]))
  have hN := ((innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ).comp (cross.flip e)).hasFDerivAt (x := v)
  have hi := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt v hD'
  have H := hi.smul hN
  have hfun : (((fun y : ℝ ↦ y⁻¹) ∘ (fun z : ℝ³ ↦ 2*‖z‖*(‖z‖+⟪z,e⟫_ℝ))) •
      ⇑((innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ).comp (cross.flip e))) = omega e := by
    funext z
    simp [omega,one_div,Function.comp_def]
  rw [hfun] at H
  rw [H.fderiv]
  simp [radial_eval, div_eq_mul_inv, real_inner_comm e v]
  have hr₀ := norm_ne_zero_iff.mpr (rayDomain_ne hv)
  change 0 < ‖v‖+⟪v,e⟫_ℝ at hv
  field_simp [hr₀,hv.ne']
  ring

theorem omega_exterior {e v : ℝ³} (he : ‖e‖ = 1) (hv : v ∈ rayDomain e) (w τ : ℝ³) :
    fderiv ℝ (omega e) v w τ - fderiv ℝ (omega e) v τ w =
      -⟪v,cross w τ⟫_ℝ / (2*‖v‖^3) := by
  let r := ‖v‖
  let a := ⟪v,e⟫_ℝ
  let d := r*(r+a)
  let p := ((2*r+a)/r) • v + r • e
  have hr : r ≠ 0 := norm_ne_zero_iff.mpr (rayDomain_ne hv)
  have hd : d ≠ 0 := mul_ne_zero hr (show 0 < r+a from hv).ne'
  have hpe : ⟪p,e⟫_ℝ = (r+a)^2/r := by
    dsimp only [p]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
    change (2*r+a)/r*a + r*1^2 = _
    field_simp [hr]
    ring
  have hpv : ⟪p,v⟫_ℝ = 2*d := by
    dsimp only [p,d]
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm v e]
    change (2*r+a)/r*r^2 + r*a = _
    field_simp [hr]
    ring
  have hP (w : ℝ³) : ((2*r+a)*(⟪v,w⟫_ℝ /r)+r*⟪e,w⟫_ℝ) = ⟪p,w⟫_ℝ := by
    simp only [p,inner_add_left,real_inner_smul_left]
    ring
  rw [omega_differential hv,omega_differential hv]
  change ((⟪cross w e,τ⟫_ℝ *d - ((2*r+a)*(⟪v,w⟫_ℝ /r)+r*⟪e,w⟫_ℝ)*⟪cross v e,τ⟫_ℝ)/(2*d^2) -
    (⟪cross τ e,w⟫_ℝ *d - ((2*r+a)*(⟪v,τ⟫_ℝ /r)+r*⟪e,τ⟫_ℝ)*⟪cross v e,w⟫_ℝ)/(2*d^2)) = -⟪v,cross w τ⟫_ℝ /(2*r^3)
  rw [hP w,hP τ]
  rw [← sub_div]
  have h₁ : ⟪cross w e,τ⟫_ℝ = -⟪e,cross w τ⟫_ℝ := by
    rw [← triple_cycle τ w e,Field.cross_flip τ w,inner_neg_left,real_inner_comm (cross w τ) e]
  have h₂ : ⟪cross τ e,w⟫_ℝ = ⟪e,cross w τ⟫_ℝ := by
    rw [← triple_cycle w τ e,real_inner_comm (cross w τ) e]
  rw [h₁,h₂,show
    -⟪e,cross w τ⟫_ℝ *d - ⟪p,w⟫_ℝ *⟪cross v e,τ⟫_ℝ -
      (⟪e,cross w τ⟫_ℝ *d-⟪p,τ⟫_ℝ *⟪cross v e,w⟫_ℝ) =
    -(2*d)*⟪e,cross w τ⟫_ℝ -
      (⟪p,w⟫_ℝ *⟪cross v e,τ⟫_ℝ -⟪p,τ⟫_ℝ *⟪cross v e,w⟫_ℝ) by ring,
    ← cross_inner_cross,cross_cross,inner_sub_left,real_inner_smul_left,real_inner_smul_left,hpv,hpe]
  dsimp only [d]
  have ha : r+a ≠ 0 := (show 0 < r+a from hv).ne'
  field_simp [hr,ha]
  ring

end GPFilament.SolidAngle

end
