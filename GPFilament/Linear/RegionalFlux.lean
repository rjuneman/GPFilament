/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalTubePhase

/-! # The radial cutoff flux -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.Regional

open PhaseForm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def radialUnit (y : ℝ²) : ℝ² := ‖y‖⁻¹ • y

def radialDirection (B : FilamentData) (t s : ℝ) (y : ℝ²) : ℝ³ :=
  radialUnit y 0 • B.e₁ s t + radialUnit y 1 • B.e₂ s t

theorem radialUnit_norm {y : ℝ²} (hy : 0 < ‖y‖) : ‖radialUnit y‖ = 1 := by
  rw [radialUnit,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hy.le),inv_mul_cancel₀ hy.ne']

theorem radialUnit_inner {y : ℝ²} (hy : 0 < ‖y‖) : ⟪y,radialUnit y⟫_ℝ / ‖y‖ = 1 := by
  rw [radialUnit,real_inner_smul_right,real_inner_self_eq_norm_sq]
  field_simp [hy.ne']

theorem orthogonal_angular_radial (y : ℝ²) : ⟪!₂[-y 1,y 0],radialUnit y⟫_ℝ = 0 := by
  rw [radialUnit,real_inner_smul_right,innerPlane]
  change ‖y‖⁻¹ * (-y 1*y 0+y 0*y 1) = 0
  ring

theorem cutFlux_radial (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) (hy₀ : 0 < ‖y‖) :
    let x := B.point t s y
    let u := radialDirection B t s y
    let z := ψ B t h x
    cutFlux B t h x = deriv B.cut ‖y‖ * (modulusSlope (V B t) x u * ‖h x‖^2 +
      ‖V B t x‖^2 * (z.re*z.im) * phaseDrift B.c (V B t) (B.Y · t) x u) := by
  let x := B.point t s y
  let z := ψ B t h x
  let v := radialDirection B t s y
  let P := fderiv ℝ (aSpace B t) x
  let M := slopeCLM (V B t) x (V B t x)
  let D := driftCLM B.c (V B t) (B.Y · t) x
  let Q : ℝ³ →L[ℝ] ℝ := ‖h x‖^2 • M + (‖V B t x‖^2*(z.re*z.im)) • D
  have hQ (v : ℝ³) : Q v = modulusSlope (V B t) x v * ‖h x‖^2 +
      ‖V B t x‖^2*(z.re*z.im)*phaseDrift B.c (V B t) (B.Y · t) x v := by
    simp only [Q,M,D,add_apply,smul_apply,smul_eq_mul,slopeCLM_apply,driftCLM_apply,modulusSlope]
    ring
  obtain ⟨ht,h₁,h₂⟩ := cutSpace_directions H s hy hy₀
  change P (B.tangent t s) = 0 at ht
  change P (B.e₁ s t) = deriv B.cut ‖y‖ * (y 0 / ‖y‖) at h₁
  change P (B.e₂ s t) = deriv B.cut ‖y‖ * (y 1 / ‖y‖) at h₂
  have hsum : cutFlux B t h x = ∑ i, P (e i) * Q (e i) := by
    unfold cutFlux
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hQ]
    rfl
  change cutFlux B t h x = _
  rw [hsum,frame_pair H s P Q,ht,h₁,h₂,zero_mul,zero_add,← hQ]
  have hv : Q v = (y 0/‖y‖)*Q (B.e₁ s t)+(y 1/‖y‖)*Q (B.e₂ s t) := by
    unfold v radialDirection radialUnit
    rw [map_add,map_smul,map_smul]
    change (‖y‖⁻¹*y 0)*Q (B.e₁ s t)+(‖y‖⁻¹*y 1)*Q (B.e₂ s t) = _
    ring
  rw [hv]
  ring

theorem cutFlux_reference_error (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) (hr : B.r₁ ≤ ‖y‖) :
    let x := B.point t s y
    |cutFlux B t h x - deriv B.cut ‖y‖ * (logDeriv w ‖y‖ * ‖h x‖^2)| ≤
      |deriv B.cut ‖y‖| * (B.ε^(7/8:ℝ)+B.ε^(3/4:ℝ)) * ‖h x‖^2 := by
  let x := B.point t s y
  let z := ψ B t h x
  let ρ := ‖V B t x‖
  let v := radialDirection B t s y
  let r := ‖y‖
  let a := deriv B.cut ‖y‖
  have hr₀ := (scales H).2.2.1.trans_le hr
  have hSlope := H.slope s y (mem_ball_zero_iff.mpr hy) hr (radialUnit y)
  have hDrift := H.drift s y (mem_ball_zero_iff.mpr hy) hr (radialUnit y)
  rw [orthogonal_angular_radial,zero_div,mul_zero,sub_zero,radialUnit_norm hr₀,mul_one] at hDrift
  rw [radialUnit_inner hr₀,mul_one,radialUnit_norm hr₀,mul_one] at hSlope
  have hV : V B t x ≠ 0 := by
    have hb := (modulus_bounds H hw hε s hy hr).1
    rw [← norm_V_point H s hy] at hb
    exact norm_ne_zero_iff.mp ((half_pos (hw.pos hr₀)).trans_le hb).ne'
  have hNorm : ρ * ‖z‖ = ‖h x‖ := by
    change ρ * ‖h x / (Complex.I * V B t x)‖ = _
    rw [norm_div,norm_mul,Complex.norm_I,one_mul,mul_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hV)]
  have hb : ρ^2 * |z.re*z.im| ≤ ‖h x‖^2 := by
    rw [← hNorm,mul_pow,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
      (abs_nonneg _) (norm_nonneg _)) (sq_nonneg _) |>.trans_eq (by ring)
  change |cutFlux B t h x - a*(logDeriv w r * ‖h x‖^2)| ≤ _
  rw [cutFlux_radial H h s hy hr₀]
  change |a*(modulusSlope (V B t) x v*‖h x‖^2+ρ^2*(z.re*z.im)*phaseDrift B.c (V B t) (B.Y · t) x v)
    - a*(logDeriv w r*‖h x‖^2)| ≤ _
  rw [show a*(modulusSlope (V B t) x v*‖h x‖^2+ρ^2*(z.re*z.im)*phaseDrift B.c (V B t) (B.Y · t) x v)
    - a*(logDeriv w r*‖h x‖^2) = a*((modulusSlope (V B t) x v-logDeriv w r)*‖h x‖^2+
       ρ^2*(z.re*z.im)*phaseDrift B.c (V B t) (B.Y · t) x v) by ring,abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg a)).trans ?_
  simp only [abs_mul,abs_of_nonneg (sq_nonneg ‖h x‖),abs_of_nonneg (sq_nonneg ρ)]
  change |modulusSlope (V B t) x v - logDeriv w r| ≤ B.ε^(7/8:ℝ) at hSlope
  change |phaseDrift B.c (V B t) (B.Y · t) x v| ≤ B.ε^(3/4:ℝ) at hDrift
  have hd : ρ^2 * |z.re*z.im| * |phaseDrift B.c (V B t) (B.Y · t) x v| ≤
      ‖h x‖^2 * B.ε^(3/4:ℝ) := mul_le_mul hb hDrift (abs_nonneg _) (sq_nonneg ‖h x‖)
  have hs : |modulusSlope (V B t) x v - logDeriv w r| *‖h x‖^2 ≤
      B.ε^(7/8:ℝ)*‖h x‖^2 := mul_le_mul_of_nonneg_right hSlope (sq_nonneg ‖h x‖)
  rw [← mul_assoc (ρ^2)]
  rw [abs_mul,← mul_assoc (ρ^2)] at hd
  calc
    _ ≤ |a| * (B.ε^(7/8:ℝ)*‖h x‖^2+‖h x‖^2*B.ε^(3/4:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hs hd) (abs_nonneg a)
    _ = _ := by change _ = |a| * (B.ε^(7/8:ℝ)+B.ε^(3/4:ℝ))*‖h x‖^2; ring

end GPFilament.Regional

end
