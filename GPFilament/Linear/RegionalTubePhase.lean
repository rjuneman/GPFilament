/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalFormSplit
public import GPFilament.Linear.RegionalNormalPhase
public import GPFilament.Linear.RegionalTransition

/-! # Phase and amplitude in the normal and tangential directions -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.Regional

open Exterior Moving PhaseForm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def normalDirection (B : FilamentData) (t s : ℝ) (j : Fin 2) : ℝ³ :=
  if j = 0 then B.e₁ s t else B.e₂ s t

abbrev normalJet (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (s : ℝ) (y : ℝ²) : Fin 2 → ℂ :=
  fun j ↦ fderiv ℝ (ψ B t h) (B.point t s y) (normalDirection B t s j)

abbrev tubeDrift (B : FilamentData) (t : ℝ) (s : ℝ) (y : ℝ²) : Fin 2 → ℝ :=
  fun j ↦ phaseDrift B.c (V B t) (B.Y · t) (B.point t s y) (normalDirection B t s j)

theorem normal_direction_derivative (H : IsStaticBackground w K B t)
    {f : ℝ³ → ℂ} (s : ℝ) (y : ℝ²) (hf : DifferentiableAt ℝ f (B.point t s y)) (j : Fin 2) :
    fderiv ℝ (f ∘ B.point t s) y (EuclideanSpace.single j 1) =
      fderiv ℝ f (B.point t s y) (normalDirection B t s j) := by
  have hp := H.tube.framed.hasFDerivAt_tubePoint s y
  have hc : HasFDerivAt (B.point t s) _ y := hp.comp y (hasFDerivAt_prodMk_right s y)
  rw [fderiv_comp _ hf hc.differentiableAt,hc.fderiv]
  change fderiv ℝ f (B.point t s y) (tubeLinear _ _ _ (0,EuclideanSpace.single j 1)) = _
  fin_cases j <;> simp [tubeLinear_apply,EuclideanSpace.single,normalDirection]

theorem tubeDrift_error (H : IsStaticBackground w K B t) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) (hr : B.r₁ ≤ ‖y‖) (j : Fin 2) :
    |tubeDrift B t s y j-angularCoefficient y j| ≤ B.ε^(3/4:ℝ) := by
  have H := H.drift s y (mem_ball_zero_iff.mpr hy) hr (EuclideanSpace.single j 1)
  have he : ‖(EuclideanSpace.single j (1:ℝ) : ℝ²)‖ = 1 := by
    simpa only [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one j
  rw [he,mul_one] at H
  fin_cases j
  · change |tubeDrift B t s y 0-angularCoefficient y 0| ≤ _
    change |phaseDrift B.c (V B t) (B.Y · t) (B.point t s y) (B.e₁ s t) -
      (-(2*y 1/‖y‖^2))| ≤ _
    simpa [innerPlane,EuclideanSpace.single,sub_eq_add_neg,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H
  · change |tubeDrift B t s y 1-angularCoefficient y 1| ≤ _
    change |phaseDrift B.c (V B t) (B.Y · t) (B.point t s y) (B.e₂ s t) -
      (2*y 0/‖y‖^2)| ≤ _
    simpa [innerPlane,EuclideanSpace.single,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using H

theorem point_modulus_error (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) (hr : B.r₁ ≤ ‖y‖) :
    ‖V B t (B.point t s y)‖ ≤ 2 ∧
      |‖V B t (B.point t s y)‖^2 - (w ‖y‖)^2| ≤ 3*B.ε^(3/4:ℝ) := by
  let ρ := ‖V B t (B.point t s y)‖
  let v := w ‖y‖
  let δ := B.ε^(3/4:ℝ)
  have hv : 0 < v := hw.pos ((scales H).2.2.1.trans_le hr)
  have hv' : v ≤ 1 := (hw.lt_one ((scales H).2.2.1.trans_le hr)).le
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hx : |ρ/v-1| ≤ δ := by dsimp only [ρ,v,δ]; rw [norm_V_point H s hy]; exact H.modulus s y (mem_ball_zero_iff.mpr hy) hr
  have hrv : |ρ-v| ≤ δ*v := by
    rw [show ρ-v = (ρ/v-1)*v from by field_simp [hv.ne'],abs_mul,abs_of_pos hv]
    exact mul_le_mul_of_nonneg_right hx hv.le
  have hrv' := hrv.trans (mul_le_of_le_one_right hδ hv')
  have hρ' : ρ ≤ 3/2 := by linarith [(abs_le.mp hrv').2]
  refine ⟨by linarith,?_⟩
  change |ρ^2-v^2| ≤ 3*δ
  rw [show ρ^2-v^2 = (ρ-v)*(ρ+v) by ring,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) hv.le)]
  exact (mul_le_mul hrv' (by linarith : ρ+v ≤ 3) (by positivity) hδ).trans_eq (mul_comm _ _)

theorem phase_sub_long_eq (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) (s : ℝ) (y : ℝ²) :
    let x := B.point t s y
    let z := ψ B t h x
    let ρ := ‖V B t x‖
    let At := fderiv ℝ (ψ B t h) x (B.tangent t s)
    let Dt := phaseDrift B.c (V B t) (B.Y · t) x (B.tangent t s)
    phase B t h x - ρ^2 * ‖At‖^2 =
      normalPhase ρ (tubeDrift B t s y) (normalJet B t h s y) z -
        2*ρ^2*Dt*At.re*z.im - ρ^2*(B.sDefect t x*(z.re*z.im)) +
        ρ^2*(B.eDefect t x*‖z‖^2) := by
  let x := B.point t s y
  let F := fderiv ℝ (ψ B t h) x
  let D := driftCLM B.c (V B t) (B.Y · t) x
  have hn := frame_norm_sq H s F
  have hd := frame_pair H s D (Complex.reCLM.comp F)
  change (∑ i, D (e i) * (F (e i)).re) =
    D (B.tangent t s)*(F (B.tangent t s)).re +
      (D (B.e₁ s t)*(F (B.e₁ s t)).re+D (B.e₂ s t)*(F (B.e₂ s t)).re) at hd
  dsimp only [D] at hd
  simp only [driftCLM_apply] at hd
  dsimp only
  unfold phase phaseDensity normalPhase
  change ‖V B t x‖^2 * ((∑ i, ‖F (e i)‖^2) - 2* _ * _ + _ - _ + _) - _ = _
  rw [hn,hd]
  simp [tubeDrift,normalJet,normalDirection,F,x,V,FilamentData.sDefect,FilamentData.eDefect]; ring

theorem phase_long_error (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) (s : ℝ)
    {y : ℝ²} (hy : ‖y‖ < radius B) (hr : B.r₁ ≤ ‖y‖) :
    let x := B.point t s y
    let ρ := ‖V B t x‖
    let z := ψ B t h x
    let At := fderiv ℝ (ψ B t h) x (B.tangent t s)
    let Dt := phaseDrift B.c (V B t) (B.Y · t) x (B.tangent t s)
    |2*ρ^2*Dt*At.re*z.im| ≤ B.ε^(7/8:ℝ)*(ρ^2*‖At‖^2+ρ^2*z.im^2) := by
  dsimp only
  let x := B.point t s y
  let ρ := ‖V B t x‖
  let z := ψ B t h x
  let A := fderiv ℝ (ψ B t h) x (B.tangent t s)
  let D := phaseDrift B.c (V B t) (B.Y · t) x (B.tangent t s)
  change |2*ρ^2*D*A.re*z.im| ≤ _
  rw [show 2*ρ^2*D*A.re*z.im = ρ^2*D*(2*(A.re*z.im)) by ring,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg ρ),abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := mul_le_mul_of_nonneg_left (H.longDrift s y (mem_ball_zero_iff.mpr hy) hr) (sq_nonneg ρ)
  have hh : 0 ≤ B.ε^(7/8:ℝ) := Real.rpow_nonneg (scales H).2.1.le _
  exact (mul_le_mul he (abs_re_mul_im_le A z) (by positivity) (by positivity)).trans_eq (by ring)

end GPFilament.Regional

end
