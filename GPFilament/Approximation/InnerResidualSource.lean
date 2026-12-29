/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualDrift
public import GPFilament.Approximation.InnerResidualLeading
public import GPFilament.Inner.LeadingProfileTailFormula
public import GPFilament.Inner.LeadingProfileLinear

/-! # The exterior first source and its leading part -/

@[expose] public noncomputable section

open Set Filter Function
open scoped InnerProductSpace Topology Matrix

namespace GPFilament.InnerField

open LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ}

theorem leadingSource_outer_eq (hw : IsVortexProfile w) (R₁ : ℝ) (k b : ℝ²)
    {y : ℝ²} (hy : 2 < ‖y‖) :
    let d := -((Real.log ‖y‖ + coreConstant w R₁) • rotPlane k +
      (⟪rotPlane k,y⟫_ℝ / ‖y‖^2) • y)
    leadingSource w R₁ k b y =
      Complex.I * fderiv ℝ (vortex w) y d -
        (deriv w ‖y‖ * ⟪k,y⟫_ℝ / ‖y‖^2 : ℝ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) := by
  dsimp only
  have hc : corePhase w b =ᶠ[𝓝 y] fun _ ↦ 0 := by
    have H : IsOpen {z : ℝ² | 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [H.mem_nhds hy] with z hz
    unfold corePhase
    have h := cutoff_one (le_of_lt (show 2 < ‖z‖ from hz))
    simp [h]
  rw [source_split hw,linearizedOp_congr_near hc]
  have hZero : GLSolvability.linearizedOp w (fun _ ↦ 0) y = 0 := by
    simp [GLSolvability.linearizedOp]
  rw [hZero,zero_add]
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨r,θ,hr,rfl⟩ := EuclideanSpace.exists_polar_of_ne_zero hy₀
  let y := EuclideanSpace.polar r θ
  change 2 < ‖y‖ at hy
  have hn : ‖y‖ = r := EuclideanSpace.norm_polar_of_pos hr θ
  rw [hn] at hy
  have hY : y = r • er θ := by ext j; fin_cases j <;> rfl
  have hi (a : ℝ²) : ⟪a,y⟫_ℝ = r * angularMode a θ := by
    rw [hY,real_inner_smul_right,angularInner]
  have hRot : ⟪rotPlane y,rotPlane k⟫_ℝ = ⟪k,y⟫_ℝ := by
    simp [residual_inner_plane,rotPlane]
    ring
  have hOrt : ⟪rotPlane y,y⟫_ℝ = 0 := by rw [real_inner_comm,residual_inner_rot]
  let d := -((Real.log ‖y‖ + coreConstant w R₁) • rotPlane k +
      (⟪rotPlane k,y⟫_ℝ / ‖y‖^2) • y)
  have hd : ⟪y,d⟫_ℝ = -(Real.log r+coreConstant w R₁+1) * (r*angularMode (rotPlane k) θ) := by
    simp only [d,inner_neg_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]
    rw [show ⟪y,rotPlane k⟫_ℝ = r * angularMode (rotPlane k) θ from (real_inner_comm (rotPlane k) y).trans (hi _)]
    field_simp [hr.ne']
    ring_nf
    rw [hi]
  have hd' : ⟪rotPlane y,d⟫_ℝ = -(Real.log r+coreConstant w R₁) * (r*angularMode k θ) := by
    simp [d,inner_add_right,real_inner_smul_right,hRot,hOrt,hi,hn]
    ring
  change leadingSource w R₁ k 0 y = Complex.I * fderiv ℝ (vortex w) y d -
    (deriv w ‖y‖ * ⟪k,y⟫_ℝ / ‖y‖^2 : ℝ) * ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)
  rw [leading_source_polar hw R₁ k hy θ,residual_vortex_fderiv hw hy₀ d,
    residualAmplitude_fderiv hw hy₀ d, residual_vortex_value w hy₀,hd,hd',hi]
  unfold residualAmplitude residualUnit
  rw [hn]
  push_cast
  field_simp [show (w r : ℂ) ≠ 0 by exact_mod_cast (hw.pos hr).ne',
    show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne']
  dsimp only [y]
  have hI : Complex.I^3 = -Complex.I := by rw [pow_succ,Complex.I_sq,neg_one_mul]
  ring_nf
  rw [hI,Complex.I_sq]
  ring

theorem firstSource_split {L lam ε R₁ : ℝ} (hw : IsVortexProfile w) {c e₁ e₂ X : ℝ → ℝ³}
    (hL : 0 < L) (hε : 0 < ε) (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ)
    {y : ℝ²} (hy : 2 < ‖y‖) (b : ℝ²) :
    let k := normalCurvature lam c e₁ e₂ s
    let z := ε • y
    firstSource w L lam ε c e₁ e₂ X s y =
      leadingSource w R₁ k b y +
        Complex.I * fderiv ℝ (vortex w) y (curveDefect w L lam ε R₁ c e₁ e₂ X s) +
        Complex.I * fderiv ℝ (vortex w) y ((2:ℝ) • normalComponents e₁ e₂ s
          (loopBiotSavart L c (tubePoint c e₁ e₂ s z) - biotSavartMain L lam c e₁ e₂ s z)) := by
  dsimp only
  rw [firstSource,firstDrift_split (R₁ := R₁) (w := w) hL hε hf s (norm_pos_iff.mp (by linarith)),
    leadingSource_outer_eq hw R₁ _ b hy]
  simp only [map_add,map_sub,map_neg]
  ring

end GPFilament.InnerField
