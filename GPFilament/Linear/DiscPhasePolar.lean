/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseBase

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.DiscPhase

open EuclideanSpace DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def pullback (z : ℝ² → ℂ) (rt : ℝ × ℝ) : ℂ := z (polar rt.1 rt.2)

theorem radial_pullback {z : ℝ² → ℂ} {r t : ℝ}
    (hz : DifferentiableAt ℝ z (polar r t)) :
    HasDerivAt (fun s ↦ pullback z (s,t))
      (fderiv ℝ z (polar r t) !₂[Real.cos t, Real.sin t]) r :=
  hasDerivAt_comp_polar_radial hz

theorem angular_pullback {z : ℝ² → ℂ} {r t : ℝ}
    (hz : DifferentiableAt ℝ z (polar r t)) :
    HasDerivAt (fun s ↦ pullback z (r,s))
      (fderiv ℝ z (polar r t) !₂[-r*Real.sin t, r*Real.cos t]) t := by
  have H := hasDerivAt_comp_polar_angular hz
  simpa only [neg_mul,pullback] using H

theorem kinetic_pullback {z : ℝ² → ℂ} {r t : ℝ} (hr : 0 < r)
    (hz : DifferentiableAt ℝ z (polar r t)) :
    planarGradSq z (polar r t) =
      ‖deriv (fun s ↦ pullback z (s,t)) r‖^2 + ‖deriv (fun s ↦ pullback z (r,s)) t‖^2 / r^2 := by
  let Dz := fderiv ℝ z (polar r t)
  let x := Dz (single 0 1)
  let y := Dz (single 1 1)
  let c := Real.cos t
  let s := Real.sin t
  have hR := radial_pullback hz
  have hT := angular_pullback hz
  have hrV : (!₂[Real.cos t,Real.sin t] : ℝ²) = c • single 0 1 + s • single 1 1 := by
    ext j
    fin_cases j <;> simp [c,s]
  have htV : (!₂[-r * Real.sin t,r * Real.cos t] : ℝ²) = r • ((-s) • single 0 1 + c • single 1 1) := by
    ext j
    fin_cases j <;> simp [c,s]
  rw [hR.deriv,hT.deriv,hrV,htV,planarGradSq,Fin.sum_univ_two]
  simp only [map_add,map_smul,norm_smul,Real.norm_of_nonneg hr.le,mul_pow,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]
  change ‖x‖ ^ 2 + ‖y‖ ^ 2 = ‖c • x + s • y‖ ^ 2 + ‖(-s) • x + c • y‖ ^ 2
  simp only [norm_square,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have ht : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  linear_combination -(x.re ^ 2 + x.im ^ 2 + y.re ^ 2 + y.im ^ 2) * ht

theorem phaseDensity_polar {w : ℝ → ℝ} {ψ : ℝ² → ℂ} {r t : ℝ} (hr : 0 < r)
    (hψ : DifferentiableAt ℝ ψ (polar r t)) :
    planarPhaseDensity w ψ (polar r t) =
      w r^2 * (‖deriv (fun s ↦ pullback ψ (s,t)) r‖^2 +
        ‖deriv (fun s ↦ pullback ψ (r,s)) t‖^2/r^2 -
        4 * ((deriv (fun s ↦ pullback ψ (r,s)) t).re/r^2) * (pullback ψ (r,t)).im +
        2*w r^2*(pullback ψ (r,t)).im^2) := by
  rw [planarPhaseDensity,norm_polar_of_pos hr,kinetic_pullback hr hψ,(angular_pullback hψ).deriv]
  simp only [pullback, polar, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_mul]

theorem phaseDensity_flux {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    r * planarFormDensity w z (polar r t) =
      r * planarPhaseDensity w (planarQuotient w z) (polar r t) +
      deriv (fun s ↦ s * logDeriv w s * ‖z (polar s t)‖^2) r +
      (2/r) * deriv (fun s ↦ (slice z (r,s)).re * (slice z (r,s)).im) t := by
  let u := slice z
  let ψ := planarQuotient w z
  have hu : ContDiff ℝ 1 u := slice_smooth hz
  have hd := hu.differentiable (by simp) (r,t)
  have hy : polar r t ≠ 0 := norm_ne_zero_iff.mp ((norm_polar_of_pos hr t).trans_ne hr.ne')
  have hψ := quotient_smoothAt hw hy hz.contDiffAt
  have hEq : (fun s ↦ pullback ψ (s,t)) =ᶠ[𝓝 r] fun s ↦ u (s,t) / (w s : ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using quotient_slice hw z hs t
  have hEq' : (fun s ↦ pullback ψ (r,s)) = fun s ↦ u (r,s) / (w r : ℂ) :=
    funext (quotient_slice hw z hr)
  have hR : deriv (fun s ↦ pullback ψ (s,t)) r =
      (radial u r t * (w r : ℂ) - u (r,t) * ((deriv w r : ℝ) : ℂ)) / (w r : ℂ)^2 := by
    rw [hEq.deriv_eq]
    exact ((radial_hasDerivAt hd).div ((hw.toGL.hasDerivAt hr).ofReal_comp) (by exact_mod_cast (hw.pos hr).ne')).deriv
  have hT : deriv (fun s ↦ pullback ψ (r,s)) t = polarPartial 1 u (r,t) / (w r : ℂ) := by
    rw [hEq']
    exact ((angular_hasDerivAt hd).div_const _).deriv
  have hV : pullback ψ (r,t) = u (r,t) / (w r : ℂ) := quotient_slice hw z hr t
  have hA : deriv (fun s ↦ (u (r,s)).re * (u (r,s)).im) t =
      (polarPartial 1 u (r,t)).re * (u (r,t)).im + (u (r,t)).re * (polarPartial 1 u (r,t)).im := by
    exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (angular_hasDerivAt hd)).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (angular_hasDerivAt hd)))).deriv
  have hnormD : HasDerivAt (fun s ↦ ‖z (polar s t)‖^2)
      (2*(u (r,t)).re*(radial u r t).re + 2*(u (r,t)).im*(radial u r t).im) r := by
    simp_rw [← norm_slice z, norm_square]
    have h := radial_hasDerivAt hd
    convert ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h).pow 2).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h).pow 2) using 1
    all_goals first | rfl | (norm_num [Function.comp_apply])
  have hL := ((hw.toGL.contDiffOn_logDeriv.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
  have hdF : deriv (fun s ↦ s * logDeriv w s * ‖z (polar s t)‖^2) r = _ :=
    (((hasDerivAt_id' r).fun_mul hL).fun_mul hnormD).deriv
  rw [(densities_polar hr (hz.differentiable (by simp) _)).1, phaseDensity_polar hr (hψ.differentiableAt (by simp)),
    hdF, hA,hR,hT,hV,hw.toGL.deriv_logDeriv_eq hr]
  rw [← Complex.ofReal_pow]
  simp only [polarForm,kinetic,angular,← norm_slice z r t,norm_square,Complex.div_re,Complex.div_im,
    Complex.normSq_ofReal,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,mul_zero,sub_zero,zero_add,Complex.I_re,Complex.I_im,one_mul]
  dsimp only [u]
  field_simp [hr.ne',(hw.pos hr).ne']
  ring

end GPFilament.DiscPhase
