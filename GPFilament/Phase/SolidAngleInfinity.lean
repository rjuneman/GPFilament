/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAngleGauge

/-! # The normalization at infinity -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Matrix Laplacian Topology Interval

namespace GPFilament

open GPFilament.Field

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace SolidAngle

/-- Beyond a ball containing the curve, the outward radial ray is free and
its solid angle decays quadratically. -/
theorem rayPhase_radial_bound {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³}
    (hc : ContDiff ℝ ∞ c) (hp : Periodic c L) :
    ∃ R > 0, ∃ C ≥ 0, ∀ x : ℝ³, R ≤ ‖x‖ →
      IsFreeRay c x (‖x‖⁻¹ • x) ∧ ‖rayPhase L c (‖x‖⁻¹ • x) x‖ ≤ C * (‖x‖⁻¹)^2 := by
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuous.continuousOn
    (s := Icc 0 L))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((smooth_deriv hc).continuous.continuousOn
    (s := Icc 0 L))
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨le_rfl,hL.le⟩)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,hL.le⟩)
  have hA' (s : ℝ) : ‖c s‖ ≤ A := by
    obtain ⟨s',hs',heq⟩ := hp.exists_mem_Ico₀ hL s
    rw [heq]
    exact hA _ (Ico_subset_Icc_self hs')
  let H := ‖cross‖ * B * A
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨2*A+1,by positivity,2*H*L,by positivity,fun x hx ↦ ?_⟩
  let r := ‖x‖
  let e := r⁻¹ • x
  have hr : 0 < r := by dsimp [r] at hx ⊢; linarith
  have he : ‖e‖ = 1 := by rw [show e = r⁻¹ • x from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    show ‖x‖ = r from rfl,inv_mul_cancel₀ hr.ne']
  have hxe : ⟪x,e⟫_ℝ = r := by
    rw [show e = r⁻¹ • x from rfl,real_inner_smul_right,real_inner_self_eq_norm_sq]
    change r⁻¹*r^2 = r
    field_simp
  have hproj (s : ℝ) : r/2 ≤ ⟪x-c s,e⟫_ℝ := by
    rw [inner_sub_left,hxe]
    have H := real_inner_le_norm (c s) e
    rw [he,mul_one] at H
    change 2*A+1 ≤ r at hx
    linarith [H.trans (hA' s)]
  have he' : IsFreeRay c x e := ⟨he,fun s ↦ by linarith [hproj s,norm_nonneg (x-c s)]⟩
  refine ⟨he',?_⟩
  have hnum (s : ℝ) (hs : s ∈ Icc 0 L) :
      ‖⟪cross (deriv c s) (x-c s),e⟫_ℝ‖ ≤ H := by
    have hz : ⟪cross (deriv c s) x,e⟫_ℝ = 0 := by
      change ⟪cross (deriv c s) x,r⁻¹ • x⟫_ℝ = _
      rw [real_inner_smul_right,inner_cross_self_right,mul_zero]
    rw [map_sub,inner_sub_left,hz,zero_sub,norm_neg]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [he,mul_one]
    exact (((cross (deriv c s)).le_opNorm (c s)).trans
      (mul_le_mul_of_nonneg_right (cross.le_opNorm _) (norm_nonneg _))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hB s hs) (norm_nonneg _)) (hA' s) (norm_nonneg _) (by positivity))
  have hden (s : ℝ) : r^2/4 ≤ ‖x-c s‖*(‖x-c s‖+⟪x-c s,e⟫_ℝ) := by
    have ht := real_inner_le_norm (x-c s) e
    rw [he,mul_one] at ht
    have hv := (hproj s).trans ht
    have hs : r/2 ≤ ‖x-c s‖+⟪x-c s,e⟫_ℝ := by linarith [hproj s,norm_nonneg (x-c s)]
    exact (by ring : r^2/4 = (r/2)*(r/2)).trans_le
      (mul_le_mul hv hs (by positivity) (norm_nonneg _))
  have hbound (s : ℝ) (hs : s ∈ uIcc 0 L) :
      ‖⟪cross (deriv c s) (x-c s),e⟫_ℝ / (‖x-c s‖*(‖x-c s‖+⟪x-c s,e⟫_ℝ))‖ ≤ 4*H / r^2 := by
    rw [uIcc_of_le hL.le] at hs
    have hd := (show 0 < r^2/4 by positivity).trans_le (hden s)
    rw [norm_div,Real.norm_of_nonneg hd.le]
    exact (div_le_div₀ hH (hnum s hs) (by positivity) (hden s)).trans_eq (by ring)
  have HI := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := L) (fun s hs ↦ hbound s (uIoc_subset_uIcc hs))
  rw [sub_zero,abs_of_pos hL] at HI
  change ‖-(1/2:ℝ) * (∫ s in (0:ℝ)..L, ⟪cross (deriv c s) (x-c s),e⟫_ℝ /
    (‖x-c s‖*(‖x-c s‖+⟪x-c s,e⟫_ℝ)))‖ ≤ _
  rw [norm_mul,show ‖-(1/2:ℝ)‖ = 1/2 by norm_num]
  exact (mul_le_mul_of_nonneg_left HI (by norm_num)).trans_eq (by dsimp only [r]; ring)

end SolidAngle

/-- The phase is one at infinity. -/
theorem loopPhase_tendsto {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hp : Periodic c L) :
    Tendsto (loopPhase L c) (Bornology.cobounded ℝ³) (𝓝 1) := by
  obtain ⟨R,_,C,_,hb⟩ := SolidAngle.rayPhase_radial_bound hL hc hp
  have hR := eventually_cobounded_le_norm (E := ℝ³) R
  let p (x : ℝ³) := rayPhase L c (‖x‖⁻¹ • x) x
  have hInv : Tendsto (fun x : ℝ³ ↦ ‖x‖⁻¹) (Bornology.cobounded ℝ³) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cobounded_atTop
  have hbound : Tendsto (fun x : ℝ³ ↦ C * (‖x‖⁻¹)^2) (Bornology.cobounded ℝ³) (𝓝 0) := by
    simpa using (hInv.pow 2).const_mul C
  have hp₀ : Tendsto p (Bornology.cobounded ℝ³) (𝓝 0) :=
    squeeze_zero_norm' (hR.mono (fun x hx ↦ (hb x hx).2)) hbound
  have H := Complex.continuous_exp.continuousAt.tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hp₀ |>.const_mul Complex.I)
  have H' : Tendsto (fun x ↦ Complex.exp (Complex.I * (p x : ℂ))) (Bornology.cobounded ℝ³) (𝓝 1) := by
    simpa [Function.comp_def] using H
  exact H'.congr' (hR.mono (fun x hx ↦ (loopPhase_eq hL hc hp (hb x hx).1).symm))

end GPFilament

end
