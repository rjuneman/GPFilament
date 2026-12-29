/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAngleAlgebra

/-! # The change of ray and its logarithmic derivative -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Matrix Topology Interval

namespace GPFilament.SolidAngle

open GPFilament.Field

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def transition (e f v : ℝ³) : ℂ :=
  ⟨‖v‖*(1+⟪e,f⟫_ℝ)+⟪v,e⟫_ℝ +⟪v,f⟫_ℝ,⟪v,cross e f⟫_ℝ⟩

def transitionRate (e f v w : ℝ³) : ℂ :=
  ⟨(⟪v,w⟫_ℝ /‖v‖)*(1+⟪e,f⟫_ℝ)+⟪w,e⟫_ℝ +⟪w,f⟫_ℝ,⟪w,cross e f⟫_ℝ⟩

private theorem gram_det (v e f : ℝ³) :
    ⟪v,cross e f⟫_ℝ ^2 =
      ‖v‖^2 * (‖e‖^2*‖f‖^2-⟪e,f⟫_ℝ ^2) -
      ‖e‖^2*⟪v,f⟫_ℝ ^2 - ‖f‖^2*⟪v,e⟫_ℝ ^2 + 2*⟪e,f⟫_ℝ *⟪v,e⟫_ℝ *⟪v,f⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,crossProduct,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  ring

theorem transition_normSq {e f v : ℝ³} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    Complex.normSq (transition e f v) =
      2 * (‖v‖+⟪v,e⟫_ℝ) * (‖v‖+⟪v,f⟫_ℝ) * (1+⟪e,f⟫_ℝ) := by
  simp only [Complex.normSq_apply,transition,← pow_two,gram_det,he,hf]
  ring

private theorem aux_v (v e f w : ℝ³) :
    ⟪v,f⟫_ℝ *⟪cross v e,w⟫_ℝ - ⟪v,e⟫_ℝ *⟪cross v f,w⟫_ℝ - ⟪v,cross e f⟫_ℝ *⟪v,w⟫_ℝ =
      -‖v‖^2*⟪w,cross e f⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,crossProduct,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  ring

private theorem aux_ef (v e f w : ℝ³) :
    (1+⟪e,f⟫_ℝ)*(⟪cross v e,w⟫_ℝ -⟪cross v f,w⟫_ℝ) +
    (⟪v,e⟫_ℝ +⟪v,f⟫_ℝ)*⟪w,cross e f⟫_ℝ -
    ⟪v,cross e f⟫_ℝ *(⟪w,e⟫_ℝ +⟪w,f⟫_ℝ) =
      (1-‖f‖^2)*⟪cross v e,w⟫_ℝ +(‖e‖^2-1)*⟪cross v f,w⟫_ℝ := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,crossProduct,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  ring

theorem transition_logDeriv {e f v : ℝ³} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hve : v ∈ rayDomain e) (hvf : v ∈ rayDomain f) (hef : 0 < 1+⟪e,f⟫_ℝ) (w : ℝ³) :
    omega e v w - omega f v w = -((transitionRate e f v w / transition e f v).im) := by
  have hr := norm_ne_zero_iff.mpr (rayDomain_ne hve)
  change 0 < ‖v‖+⟪v,e⟫_ℝ at hve
  change 0 < ‖v‖+⟪v,f⟫_ℝ at hvf
  have Ha := aux_v v e f w
  have Hb := aux_ef v e f w
  rw [he,hf] at Hb
  simp only [one_pow,sub_self,zero_mul,add_zero] at Hb
  rw [omega_eval,omega_eval,Complex.div_im,transition_normSq he hf]
  dsimp only [transition,transitionRate]
  field_simp [hr,hve.ne',hvf.ne',hef.ne']
  linear_combination (1+⟪e,f⟫_ℝ)*Ha + ‖v‖*Hb

theorem hasDerivAt_transition {v : ℝ → ℝ³} {w : ℝ³} {s : ℝ} (hv : HasDerivAt v w s)
    (h₀ : v s ≠ 0) (e f : ℝ³) :
    HasDerivAt (transition e f ∘ v) (transitionRate e f (v s) w) s := by
  have hr := (hasFDerivAt_radial h₀).comp_hasDerivAt s hv
  have he := (innerSL ℝ e).hasFDerivAt.comp_hasDerivAt s hv
  have hf := (innerSL ℝ f).hasFDerivAt.comp_hasDerivAt s hv
  have hx := (innerSL ℝ (cross e f)).hasFDerivAt.comp_hasDerivAt s hv
  have ha := ((hr.mul_const (1+⟪e,f⟫_ℝ)).add he).add hf
  have H := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s ha).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hx).const_mul Complex.I)
  convert H using 1
  · funext t
    apply Complex.ext
    · simp [transition,Function.comp_def,real_inner_comm (v t) e,real_inner_comm (v t) f]
    · simpa [transition,Function.comp_def] using (real_inner_comm (v t) (cross e f)).symm
  · apply Complex.ext
    · simp [transitionRate,radial_eval,real_inner_comm w e,real_inner_comm w f]
    · simpa [transitionRate,Function.comp_def] using (real_inner_comm w (cross e f)).symm

private theorem exp_integral_log_deriv {q : ℝ → ℂ} {L : ℝ} (hL : q L = q 0)
    (hd : ∀ s, HasDerivAt q (deriv q s) s) (hcont : Continuous (deriv q))
    (hne : ∀ s, q s ≠ 0) :
    Complex.exp (∫ s in (0:ℝ)..L, deriv q s / q s) = 1 := by
  let a := fun s ↦ deriv q s / q s
  let A := fun s ↦ ∫ u in (0:ℝ)..s, a u
  have ha : Continuous a := hcont.div (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt) hne
  have hA (s : ℝ) : HasDerivAt A (a s) s :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hz (s : ℝ) : HasDerivAt (fun s ↦ q s * Complex.exp (-(A s))) 0 s := by
    refine ((hd s).mul (hA s).neg.cexp).congr_deriv ?_
    dsimp only [a]
    field_simp [hne s]
    ring
  have h := is_const_of_deriv_eq_zero (fun s ↦ (hz s).differentiableAt) (fun s ↦ (hz s).deriv) L 0
  change q L * Complex.exp (-(A L)) = q 0 * Complex.exp (-(A 0)) at h
  have hA₀ : A 0 = 0 := intervalIntegral.integral_same
  rw [hL,hA₀,neg_zero,Complex.exp_zero,mul_one] at h
  have HH : Complex.exp (-(A L)) = 1 := mul_left_cancel₀ (hne 0) (h.trans (mul_one _).symm)
  rw [Complex.exp_neg,inv_eq_one] at HH
  exact HH

theorem phase_exp_eq_of_nonantipodal {L : ℝ} {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c)
    (hp : Periodic c L) {x e f : ℝ³} (he : IsFreeRay c x e) (hf : IsFreeRay c x f)
    (hef : 0 < 1+⟪e,f⟫_ℝ) :
    Complex.exp (Complex.I * (rayPhase L c e x : ℂ)) =
      Complex.exp (Complex.I * (rayPhase L c f x : ℂ)) := by
  let v (s : ℝ) := x-c s
  let q := transition e f ∘ v
  have hv (s : ℝ) : HasDerivAt v (-deriv c s) s :=
    (((hc.differentiable (by simp)) s).hasDerivAt.const_sub x)
  have hv₀ (s : ℝ) : v s ≠ 0 := rayDomain_ne (he.2 s)
  have hd (s : ℝ) : HasDerivAt q (transitionRate e f (v s) (-deriv c s)) s :=
    hasDerivAt_transition (hv s) (hv₀ s) e f
  have hde (s : ℝ) : deriv q s = transitionRate e f (v s) (-deriv c s) := (hd s).deriv
  have hdc : Continuous (deriv q) := by
    rw [show deriv q = fun s ↦ transitionRate e f (v s) (-deriv c s) from funext hde]
    have hvC : Continuous v := continuous_const.sub hc.continuous
    have hdC : Continuous (fun s : ℝ ↦ -deriv c s) := (smooth_deriv hc).continuous.neg
    have hr := ((continuous_inner (𝕜 := ℝ)).comp (hvC.prodMk hdC)).div hvC.norm (fun s ↦ norm_ne_zero_iff.mpr (hv₀ s))
    have heC := (continuous_inner (𝕜 := ℝ)).comp (hdC.prodMk (continuous_const (y := e)))
    have hfC := (continuous_inner (𝕜 := ℝ)).comp (hdC.prodMk (continuous_const (y := f)))
    have hxC := (continuous_inner (𝕜 := ℝ)).comp (hdC.prodMk (continuous_const (y := cross e f)))
    have H := Complex.continuous_ofReal.comp (((hr.mul_const (1+⟪e,f⟫_ℝ)).add heC).add hfC) |>.add
      ((continuous_const (y := Complex.I)).mul (Complex.continuous_ofReal.comp hxC))
    convert H using 1
    funext s
    apply Complex.ext <;> simp [transitionRate,Function.comp_def]
  have hq₀ (s : ℝ) : q s ≠ 0 := by
    intro hz
    have h := transition_normSq (v := v s) he.1 hf.1
    change transition e f (v s) = 0 at hz
    rw [hz,Complex.normSq_zero] at h
    exact (mul_pos (mul_pos (mul_pos (by norm_num) (he.2 s)) (hf.2 s)) hef).ne' h.symm
  have hqL : q L = q 0 := by simp [q,v,show c L = c 0 by simpa using hp 0]
  have hel := exp_integral_log_deriv hqL (fun s ↦ hde s ▸ hd s) hdc hq₀
  let z := ∫ s in (0:ℝ)..L, deriv q s / q s
  have hz : Complex.exp z = 1 := hel
  have hi (u : ℝ³) (h : ∀ s, v s ∈ rayDomain u) :
      IntervalIntegrable (fun s ↦ omega u (v s) (-deriv c s)) volume 0 L :=
    (((omega_smooth u).continuousOn.comp_continuous (continuous_const.sub hc.continuous) h).clm_apply
      (smooth_deriv hc).continuous.neg).intervalIntegrable _ _
  have he' : rayPhase L c e x - rayPhase L c f x = -z.im := by
    rw [rayPhase_eq_omega,rayPhase_eq_omega,← intervalIntegral.integral_sub (hi e he.2) (hi f hf.2)]
    have hc' : Continuous (fun s ↦ deriv q s / q s) :=
      hdc.div (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt) hq₀
    have hh := Complex.imCLM.intervalIntegral_comp_comm (hc'.intervalIntegrable (μ := volume) 0 L)
    change (∫ s in (0:ℝ)..L, (deriv q s / q s).im) = z.im at hh
    rw [← hh,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s _
    have H := transition_logDeriv he.1 hf.1 (he.2 s) (hf.2 s) hef (-deriv c s)
    simpa [q,hde,v] using H
  have hre : z.re = 0 := by
    have H := congrArg norm hz
    rwa [Complex.norm_exp,norm_one,Real.exp_eq_one_iff] at H
  have hrel : Complex.I * ((rayPhase L c e x - rayPhase L c f x : ℝ) : ℂ) = -z := by
    rw [he']
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hre]
  push_cast at hrel
  rw [mul_sub] at hrel
  have H : Complex.exp (Complex.I * (rayPhase L c e x : ℂ) - Complex.I * (rayPhase L c f x : ℂ)) = 1 := by
    rw [hrel,Complex.exp_neg,hz,inv_one]
  rw [Complex.exp_sub,div_eq_one_iff_eq (Complex.exp_ne_zero _)] at H
  exact H

private theorem third_ray {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) {x e f : ℝ³} (he : IsFreeRay c x e)
    (_hf : IsFreeRay c x f) :
    ∃ r, IsFreeRay c x r ∧ 0 < 1+⟪e,r⟫_ℝ ∧ 0 < 1+⟪f,r⟫_ℝ := by
  let U := rayDomain e ∩ rayDomain f
  let A := (innerSL ℝ e).prod (innerSL ℝ f)
  have hdim : Module.finrank ℝ ℝ³ > Module.finrank ℝ (ℝ × ℝ) := by
    rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace]
    decide
  obtain ⟨y,hy,hy₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := A.toLinearMap) hdim)
  have hAe : ⟪y,e⟫_ℝ = 0 := by
    have H := congrArg Prod.fst (LinearMap.mem_ker.mp hy)
    simpa [A,real_inner_comm e] using H
  have hAf : ⟪y,f⟫_ℝ = 0 := by
    have H := congrArg Prod.snd (LinearMap.mem_ker.mp hy)
    simpa [A,real_inner_comm f] using H
  have hU : U.Nonempty := ⟨y,by simp [U,rayDomain,hAe,hAf,norm_pos_iff.mpr hy₀]⟩
  have hx (s : ℝ) : x ≠ c s := sub_ne_zero.mp (rayDomain_ne (he.2 s))
  obtain ⟨w,hw,hr⟩ := exists_freeRay_in_cone hc hx ((rayDomain_open e).inter (rayDomain_open f)) hU
  have hw₀ : 0 < ‖w‖ := norm_pos_iff.mpr (rayDomain_ne hw.1)
  have H (u : ℝ³) (hu : w ∈ rayDomain u) : 0 < 1+⟪u,‖w‖⁻¹ • w⟫_ℝ := by
    rw [real_inner_smul_right,real_inner_comm w u,← inv_mul_cancel₀ hw₀.ne',← mul_add]
    exact mul_pos (inv_pos.mpr hw₀) hu
  exact ⟨_,hr,H e hw.1,H f hw.2⟩

end GPFilament.SolidAngle

namespace GPFilament

open SolidAngle

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The phase does not depend on the ray. -/
theorem loopPhase_eq {L : ℝ} (_hL : 0 < L) {c : ℝ → ℝ³} (hc : ContDiff ℝ ∞ c) (hp : Periodic c L)
    {x e : ℝ³} (he : IsFreeRay c x e) :
    loopPhase L c x = Complex.exp (Complex.I * (rayPhase L c e x : ℂ)) := by
  classical
  have h : ∃ f, IsFreeRay c x f := ⟨e,he⟩
  rw [loopPhase,dite_eq_left h]
  obtain ⟨r,hr,h₁,h₂⟩ := third_ray hc h.choose_spec he
  exact (phase_exp_eq_of_nonantipodal hc hp h.choose_spec hr h₁).trans
    (phase_exp_eq_of_nonantipodal hc hp he hr h₂).symm

end GPFilament

end
