/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormData
public import GPFilament.Phase.SolidAnglePhase
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.FarPhaseDirections

/-! # Phase observables of a loop carrier times an outer exponential -/

@[expose] public noncomputable section

open Set Filter Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.TerminalOuter

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

def exponent (a b : ℝ³ → ℝ → ℝ) (x : ℝ³) (t : ℝ) : ℂ :=
  Complex.I * (a x t : ℂ) - (b x t : ℂ)

theorem outer_norm {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hp : Periodic c L) {x : ℝ³} (hx : x ∉ range c) (a b : ℝ) :
    ‖loopPhase L c x * Complex.exp (Complex.I * (a : ℂ) - (b : ℂ))‖ = Real.exp (-b) := by
  rw [norm_mul,(SolidAngle.phase_curve_local hL hc hp).2 x hx |>.1,one_mul,Complex.norm_exp]
  simp [Complex.mul_re]

private theorem phase_inner (z : ℂ) (a b : ℝ) :
    ⟪Complex.I*z,z*(Complex.I*(a : ℂ)-(b : ℂ))⟫_ℝ = a*‖z‖^2 := by
  rw [Complex.inner,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

private theorem exp_hasFDeriv {f : ℝ³ → ℂ} {F : ℝ³ →L[ℝ] ℂ} {x : ℝ³}
    (hf : HasFDerivAt f F x) :
    HasFDerivAt (fun y ↦ Complex.exp (f y)) ((Complex.exp (f x)) • F) x := by
  have H := ((Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ).comp x hf
  have he : (Complex.exp (f x)) • F =
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (f x))).restrictScalars ℝ).comp F := by
    ext u
    change Complex.exp (f x) * F u = F u * Complex.exp (f x)
    exact mul_comm _ _
  rw [he]
  exact H

theorem phase_slope_at {L : ℝ} (hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hp : Periodic c L) {ε : ℝ} {a b : ℝ³ → ℝ} {V : ℝ³ → ℂ} {x : ℝ³}
    (hx : ε • x ∉ range c)
    (ha : DifferentiableAt ℝ a (ε • x)) (hb : DifferentiableAt ℝ b (ε • x))
    (hV : V =ᶠ[𝓝 x] fun y ↦ loopPhase L c (ε • y) *
      Complex.exp (Complex.I * (a (ε • y) : ℂ) - (b (ε • y) : ℂ))) (u : ℝ³) :
    phaseSlope V x u = ε*(⟪loopBiotSavart L c (ε • x),u⟫_ℝ + fderiv ℝ a (ε • x) u) := by
  let A : ℝ³ →L[ℝ] ℝ³ := ε • ContinuousLinearMap.id ℝ ℝ³
  let J : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let f (z : ℝ³) : ℂ := Complex.I * (a z : ℂ) - b z
  have hf : HasFDerivAt f (J.comp (fderiv ℝ a (ε • x)) -
      Complex.ofRealCLM.comp (fderiv ℝ b (ε • x))) (ε • x) :=
    (J.hasFDerivAt.comp _ ha.hasFDerivAt).sub (Complex.ofRealCLM.hasFDerivAt.comp _ hb.hasFDerivAt)
  have hh := SolidAngle.phase_curve_local hL hc hp
  have hLoop := ((hh.1.contDiffAt
    ((SolidAngle.exterior_open hL hc.continuous hp).mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x A.hasFDerivAt
  have hF := (hLoop.mul (exp_hasFDeriv (hf.comp x A.hasFDerivAt))).congr_of_eventuallyEq hV
  have hVx := hV.eq_of_nhds
  have hNz : V x ≠ 0 := by
    rw [hVx]
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    intro he
    have H := (hh.2 _ hx).1
    rw [he,norm_zero] at H
    norm_num at H
  have hd := congrArg (fun M : ℝ³ →L[ℝ] ℂ ↦ M u) hF.fderiv
  simp only [add_apply,smul_apply,comp_apply] at hd
  change fderiv ℝ V x u =
    loopPhase L c (ε • x) * (Complex.exp (f (ε • x)) *
        (Complex.I * (fderiv ℝ a (ε • x) (ε • u) : ℂ) - (fderiv ℝ b (ε • x) (ε • u) : ℂ))) +
      Complex.exp (f (ε • x)) * fderiv ℝ (loopPhase L c) (ε • x) (ε • u) at hd
  rw [(hh.2 _ hx).2,real_inner_smul_right,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hd
  have hd' : fderiv ℝ V x u = V x * (Complex.I *
      (ε*(⟪loopBiotSavart L c (ε • x),u⟫_ℝ + fderiv ℝ a (ε • x) u) : ℝ) -
        (ε*fderiv ℝ b (ε • x) u : ℝ)) := by
    rw [hd,hVx]
    push_cast
    change _ = loopPhase L c (ε • x) * Complex.exp (f (ε • x)) * _
    ring
  unfold phaseSlope
  rw [hd',phase_inner]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hNz))

theorem phase_rate_at {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {c : ℝ → ℝ → ℝ³}
    (hc : ContDiffOn ℝ ∞ (uncurry c) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (c · t) L) {a b : ℝ³ → ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (Slab T)) (hb : ContDiffOn ℝ ∞ (uncurry b) (Slab T))
    {V : ℝ → ℂ} {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (hx : ∀ s, x ≠ c s t)
    (hV : V =ᶠ[𝓝[Icc 0 T] t] fun τ ↦ loopPhase L (c · τ) x * Complex.exp (exponent a b x τ))
    (hVx : V t = loopPhase L (c · t) x * Complex.exp (exponent a b x t)) :
    ⟪Complex.I*V t,derivWithin V (Icc 0 T) t⟫_ℝ =
      (loopPhaseRate L (c · t) (fun s ↦ derivWithin (c s) (Icc 0 T) t) x +
        derivWithin (a x) (Icc 0 T) t)*‖V t‖^2 := by
  let D := Icc (0 : ℝ) T
  have hD := uniqueDiffOn_Icc hT t ht
  let P : ℝ →L[ℝ] ℝ³ × ℝ := inr ℝ ℝ³ ℝ
  have hP : HasFDerivWithinAt (fun τ : ℝ ↦ (x,τ)) P D t :=
    ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasFDerivWithinAt
  have hLoop₀ := (SolidAngle.phase_affine_deriv hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT)
    hc hp (p := fun τ ↦ (x,τ)) ⟨ht,hx⟩ hP (fun _ hz ↦ hz)).hasDerivWithinAt
  have hLoop := hLoop₀.differentiableWithinAt.hasDerivWithinAt
  have hLoop' := loopPhase_time hL hT hc hp ht hx
  rw [hLoop'] at hLoop
  let J : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have ha' := ((ModulationTime.time_slice ha x t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hb' := ((ModulationTime.time_slice hb x t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hf : HasDerivWithinAt (exponent a b x)
      (Complex.I * ((derivWithin (a x) D t : ℝ) : ℂ) - ((derivWithin (b x) D t : ℝ) : ℂ)) D t :=
    (J.hasFDerivAt.comp_hasDerivWithinAt t ha').sub (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hb')
  have he := ((Complex.hasDerivAt_exp (exponent a b x t)).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasDerivWithinAt t hf
  change HasDerivWithinAt (fun τ ↦ Complex.exp (exponent a b x τ))
    ((Complex.I * ((derivWithin (a x) D t : ℝ) : ℂ) - ((derivWithin (b x) D t : ℝ) : ℂ)) *
      Complex.exp (exponent a b x t)) D t at he
  have hd := (hLoop.mul he).congr_of_eventuallyEq hV hVx
  have hd' : derivWithin V D t = V t *
      (Complex.I * ((loopPhaseRate L (c · t) (fun s ↦ derivWithin (c s) D t) x +
        derivWithin (a x) D t : ℝ) : ℂ) - ((derivWithin (b x) D t : ℝ) : ℂ)) := by
    rw [hd.derivWithin hD,hVx]
    simp only [Complex.ofReal_add]
    dsimp only [D]
    ring
  rw [hd',phase_inner]

end GPFilament.TerminalOuter
