/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseIdentity
public import GPFilament.Linear.DiscPhaseShell

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.DiscPhase

open EuclideanSpace DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem profile_form_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, (∀ r > 0, |1-w r^2| ≤ B/(1+r^2)) ∧ ∀ r ≥ 1, |logDeriv w r| ≤ B/r^3 := by
  obtain ⟨A,hA⟩ := hw.exists_iteratedDeriv_one_sub_bound 0
  obtain ⟨D,_,hD⟩ := hw.toGL.exists_logDeriv_bounds
  let B := max (max 2 (4*max 0 A)) (max 0 D)
  refine ⟨B,by dsimp [B]; positivity,?_,?_⟩
  · intro r hr
    have H₀ : 0 ≤ 1 - w r^2 := by nlinarith [hw.lt_one hr,hw.pos hr]
    rw [abs_of_nonneg H₀]
    by_cases h : r ≤ 1
    · apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ 1*(1+r^2) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ ≤ 2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr h)]
        _ ≤ _ := (le_max_left ..).trans (le_max_left ..)
    · have h₁ : 1 ≤ r := le_of_lt (lt_of_not_ge h)
      have H := hA r h₁
      simp only [iteratedDeriv_zero,Nat.zero_add,abs_of_nonneg (sub_nonneg.mpr (hw.lt_one hr).le)] at H
      apply (le_div_iff₀ (by positivity)).mpr
      have hh : (1-w r)*r^2 ≤ A := (le_div_iff₀ (by positivity)).mp H
      calc
        _ = (1-w r)*(1+w r)*(1+r^2) := by ring
        _ ≤ (1-w r)*2*(2*r^2) := by gcongr <;> nlinarith [hw.lt_one hr, hw.pos hr]
        _ ≤ 4*max 0 A := by nlinarith [le_max_right 0 A]
        _ ≤ _ := (le_max_right ..).trans (le_max_left ..)
  · intro r hr
    unfold B
    rw [logDeriv_apply]
    exact ((hD r hr).1).trans (div_le_div_of_nonneg_right
      ((le_max_right 0 D).trans (le_max_right ..)) (by positivity))

theorem form_removeMean_at {w : ℝ → ℝ} {u : ℝ × ℝ → ℂ} (hu : ContDiff ℝ 1 u)
    (r : ℝ) (hp : Periodic (fun t ↦ u (r,t)) (2*π)) :
    r * DiscCoercivity.average (polarForm w u r) - r * DiscCoercivity.average (polarForm w (removeMean u) r) =
      modeForm w u 0 r - modeForm w (removeMean u) 0 r := by
  -- The only coefficient affected by removal of the mean is the zero mode.
  have hv := removeMean_smooth hu
  have hp' : Periodic (fun t ↦ removeMean u (r,t)) (2*π) := fun t ↦ by
    simp only [removeMean,hp t]
  have H := (hasSum_form (w := w) hu r hp).sub (hasSum_form (w := w) hv r hp')
  have he (n : ℤ) (hn : n ≠ 0) : radialCoeff (removeMean u) n = radialCoeff u n :=
    funext fun s ↦ by simp [coeff_removeMean u hu.continuous,hn]
  apply H.unique
  refine (hasSum_ite_eq (0:ℤ) (modeForm w u 0 r - modeForm w (removeMean u) 0 r)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · simp only [hn,ite_false,modeForm,modeKinetic,modeMass,modeAmplitude,he n hn,he (-n) (neg_ne_zero.mpr hn),sub_self]

theorem mass_removeMean_at {u : ℝ × ℝ → ℂ} (hu : Continuous u) (r : ℝ) :
    DiscCoercivity.average (fun t ↦ ‖u (r,t)‖^2) - DiscCoercivity.average (fun t ↦ ‖removeMean u (r,t)‖^2) =
      modeMass u 0 r - modeMass (removeMean u) 0 r := by
  have Hv : Continuous (removeMean u) := by
    unfold removeMean
    -- The circle mean depends continuously on the radial variable.
    have H : Continuous (fun r ↦ radialCoeff u 0 r) := by
      simp only [radialCoeff,coeff_zero,DiscCoercivity.average]
      have H : Continuous (Function.uncurry (fun r t ↦ u (r,t))) := hu
      exact continuous_const.smul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' H _ _)
    exact hu.sub (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (H.comp continuous_fst)))
  have H := (hasSum_mass hu r).sub (hasSum_mass Hv r)
  apply H.unique
  refine (hasSum_ite_eq (0:ℤ) (modeMass u 0 r - modeMass (removeMean u) 0 r)).congr_fun ?_
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · simp [hn,modeMass,coeff_removeMean u hu]

theorem mean_disc_remove {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 < R) :
    (2*π)⁻¹ * discForm w R z =
      (∫ r in (0:ℝ)..R, phaseMeanDensity w z r) +
      (∫ r in (0:ℝ)..R, r * DiscCoercivity.average (polarForm w (removeMean (slice z)) r)) -
      R * logDeriv w R * DiscCoercivity.average (fun t ↦ ‖removeMean (slice z) (R,t)‖^2) := by
  let u := slice z
  let v := removeMean u
  have hu := slice_smooth hz
  have hP := (series_form hw hz hR.le).1 0
  obtain ⟨hPh,hAm,hMean⟩ := mean_disc_identity hw hz hR hP
  let m := meanPhase u
  have hm := meanPhase_smooth hu
  have hrem : meanPhase v = (fun _ ↦ 0) ∧ meanAmplitude v = meanAmplitude u := mean_remove hu.continuous
  let B (r : ℝ) := blockDensity w 0 m (fun _ ↦ 0) r
  have hBD (r : ℝ) : modeForm w u 0 r - modeForm w v 0 r = B r := by
    unfold B modeForm
    rw [mean_kinetic hu,mean_kinetic (removeMean_smooth hu),mean_mass,mean_mass,mean_amplitude,mean_amplitude,
      hrem.1,hrem.2,deriv_const]
    simp only [blockDensity,m,zero_pow (by decide : 2 ≠ 0),Nat.cast_zero,zero_add,
      one_mul,add_zero,deriv_const]
    dsimp only [u]
    ring
  obtain ⟨b,_,hb,_,hB'⟩ := QuadraticGround.exists_extensions hw
  let J (r : ℝ) := (1+r*logDeriv b r)*(m r)^2
  have hJ (r : ℝ) (hr : 0 ≤ r) : ContDiffAt ℝ 1 J r := by
    have hc := (hB' r hr).1
    have hbd : ContDiffAt ℝ 1 (deriv b) r := hc.derivWithin (by simp)
    exact (contDiffAt_const.add (contDiffAt_id.mul (hbd.div (hc.of_le (by simp)) (hB' r hr).2.2.1.ne'))).mul
      (hm.contDiffAt.pow 2)
  have hJd : ContinuousOn (deriv J) (Icc 0 R) := fun r hr ↦
    ((hJ r hr.1).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hJI := hJd.intervalIntegrable_of_Icc (μ := volume) hR.le
  have hFlux (r : ℝ) (hr : 0 < r) : PlanarCoercivity.flux w m (fun _ ↦ 0) r = J r := by
    have hbe : w =ᶠ[𝓝 r] fun t ↦ t*b t := by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      rw [hb ht,QuadraticGround.radial,mul_comm t,div_mul_cancel₀ _ ht.ne']
    have hbd : deriv (fun t ↦ t*b t) r = _ :=
      ((hasDerivAt_id' r).fun_mul ((hB' r hr.le).1.differentiableAt (by simp)).hasDerivAt).deriv
    unfold PlanarCoercivity.flux J PlanarCoercivity.mass
    rw [logDeriv_apply,logDeriv_apply,hbe.deriv_eq,hbd,hbe.eq_of_nhds]
    field_simp [hr.ne',(hB' r hr.le).2.2.1.ne']
    ring
  have hP' (r : ℝ) (hr : 0 < r) : B r = phaseMeanDensity w z r + deriv J r := by
    have he : PlanarCoercivity.flux w m (fun _ ↦ 0) =ᶠ[𝓝 r] J := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using hFlux s hs
    unfold B
    rw [PlanarCoercivity.phase_identity hw 0 hm contDiff_const hr,he.deriv_eq]
    unfold PlanarCoercivity.phase phaseMeanDensity
    rw [shift_mean_eq hw hz hr]
    simp
  have hJ₀ : J 0 = 0 := by simp [J,m,u,(mean_origin z).1]
  have hFTC : ∫ r in (0:ℝ)..R, deriv J r = J R := by
    rw [intervalIntegral.integral_deriv_eq_sub _ hJI,hJ₀,sub_zero]
    rw [uIcc_of_le hR.le]
    exact fun r hr ↦ (hJ r hr.1).differentiableAt (by simp)
  have hJR : J R = R*logDeriv w R*(modeMass u 0 R-modeMass v 0 R) := by
    rw [← hFlux R hR,PlanarCoercivity.flux,PlanarCoercivity.mass,mean_mass,mean_mass,hrem.1,hrem.2]
    simp [m]
  have hBI : IntervalIntegrable B volume 0 R :=
    (hPh.add hJI).congr (fun r hr ↦ by
      rw [uIoc_of_le hR.le] at hr
      exact (hP' r hr.1).symm)
  have hBint : (∫ r in (0:ℝ)..R, B r) = (∫ r in (0:ℝ)..R, phaseMeanDensity w z r) + J R := by
    rw [← hFTC,← intervalIntegral.integral_add hPh hJI]
    exact intervalIntegral.integral_congr_Ioo_of_le hR.le fun r hr ↦ hP' r hr.1
  have Hform : (2*π)⁻¹ * (∫ y in ball (0:ℝ²) R, planarFormDensity w z y) =
      ∫ r in (0:ℝ)..R, r*DiscCoercivity.average (polarForm w u r) := by
    rw [integral_ball_average hR.le (continuous_integrable_ball (densities_continuous hw hz).1 R),
      ← mul_assoc,inv_mul_cancel₀ period_pos.ne',one_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro r hr
    have H : (∫ t in -π..π, planarFormDensity w z (polar r t)) =
        ∫ t in -π..π, polarForm w u r t :=
      intervalIntegral.integral_congr fun t _ ↦ (densities_polar hr.1 (hz.differentiable (by simp) _)).1
    simp only [DiscCoercivity.average,H]
  have Hb : (2*π)⁻¹ * (∫ t in (0:ℝ)..2*π, ‖z (polar R t)‖^2) =
      DiscCoercivity.average (fun t ↦ ‖u (R,t)‖^2) := by
    have hp : Periodic (fun t ↦ ‖u (R,t)‖^2) (2*π) := fun t ↦ congrArg (fun x : ℂ ↦ ‖x‖^2) (slice_periodic z R t)
    have H := hp.intervalIntegral_add_eq (-π) 0
    rw [show -π+2*π = π by ring,zero_add] at H
    simp only [DiscCoercivity.average,smul_eq_mul,norm_slice,u] at H ⊢
    rw [H]
  have hForm (r : ℝ) : r * DiscCoercivity.average (polarForm w u r) =
      r * DiscCoercivity.average (polarForm w v r) + B r := by
    linarith [form_removeMean_at hu r (slice_periodic z r) (w := w),hBD r]
  have hMass := mass_removeMean_at hu.continuous R
  have hI0 := (original_integrable hw hz hR.le).1
  have hI : IntervalIntegrable (fun r ↦ r * DiscCoercivity.average (polarForm w v r)) volume 0 R :=
    (hI0.sub hBI).congr (fun r _ ↦ by linarith [hForm r])
  have hEq : (∫ r in (0:ℝ)..R, r*DiscCoercivity.average (polarForm w u r)) =
      (∫ r in (0:ℝ)..R, r*DiscCoercivity.average (polarForm w v r)) + ∫ r in (0:ℝ)..R, B r := by
    rw [← intervalIntegral.integral_add hI hBI]
    exact intervalIntegral.integral_congr fun r _ ↦ hForm r
  rw [discForm,mul_sub,Hform, hEq]
  rw [show (2*π)⁻¹ * (logDeriv w R * (R * ∫ t in (0:ℝ)..2*π, ‖z (polar R t)‖^2)) =
    R * logDeriv w R * ((2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, ‖z (polar R t)‖^2) by ring,Hb]
  rw [hBint,hJR]
  linear_combination - R * logDeriv w R * hMass

set_option maxHeartbeats 1300000 in
theorem removed_trace {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 1 ≤ R) :
    (∫ t in (0:ℝ)..2*π, ‖removeMean (slice z) (R,t)‖^2) ≤
      12*R^2 * ∫ y in ball (0:ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y := by
  let v := removeMean (slice z)
  have hv := removeMean_smooth (slice_smooth hz)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let F (rt : ℝ × ℝ) := ‖v rt‖^2
  let M (r : ℝ) := ∫ t in (0:ℝ)..2*π, F (r,t)
  have hF : ContDiff ℝ 1 F := hv.norm_sq ℝ
  have hMd (r : ℝ) : HasDerivAt M (∫ t in (0:ℝ)..2*π,
      2*((v (r,t)).re*(radial v r t).re + (v (r,t)).im*(radial v r t).im)) r := by
    refine (circle_deriv hF r).congr_deriv ?_
    apply intervalIntegral.integral_congr
    intro t _
    change deriv (fun s ↦ F (s,t)) r = _
    have H := radial_hasDerivAt (hv.differentiable (by simp) (r,t))
    rw [show (fun s ↦ F (s,t)) = fun s ↦ (v (s,t)).re^2+(v (s,t)).im^2 from
      funext fun s ↦ norm_square _]
    have K := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt r H).pow 2).fun_add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt r H).pow 2)
    convert K.deriv using 1
    all_goals first | rfl | (norm_num [Function.comp_apply]; ring)
  let L (r : ℝ) := (2*r/R-1)*M r
  let I (r : ℝ) := r * ∫ t in (0:ℝ)..2*π, polarEnergy w v r t
  have hLd (r : ℝ) : HasDerivAt L ((2/R)*M r + (2*r/R-1)*(∫ t in (0:ℝ)..2*π,
      2*((v (r,t)).re*(radial v r t).re + (v (r,t)).im*(radial v r t).im))) r := by
    have H := (((hasDerivAt_id' r).const_mul 2).div_const R).sub_const 1
    convert H.fun_mul (hMd r) using 1
    ring
  have hIc : ContinuousOn I (Icc (R/2) R) := by
    -- Replace the radius by its positive lower bound outside the integration interval.
    let c (r : ℝ) := max (R/2) r
    have hcc : Continuous c := continuous_const.max continuous_id
    have hc (r : ℝ) : 0 < c r := (show 0 < R/2 by positivity).trans_le (le_max_left ..)
    have hU : MapsTo (fun p : ℝ × ℝ ↦ (c p.1,p.2)) univ polarDomain := fun p _ ↦ hc p.1
    have hc0 : Continuous (fun p : ℝ × ℝ ↦ polarEnergy w v (c p.1) p.2) :=
      continuousOn_univ.mp ((polar_energy_continuous hw hv).comp
        ((hcc.comp continuous_fst).prodMk continuous_snd).continuousOn hU)
    have H := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun r t ↦ polarEnergy w v (c r) t) hc0 0 (2*π)
    refine (continuous_id.mul H).continuousOn.congr ?_
    intro r hr
    simp [I,c,max_eq_right hr.1]
  have hder (r : ℝ) (hr : r ∈ Ioo (R/2) R) : deriv L r ≤ 12*R^2*I r := by
    have hr₀ : 0 < r := (show 0 < R/2 by positivity).trans hr.1
    have hla : 0 ≤ 2*r/R-1 ∧ 2*r/R-1 ≤ 1 := by
      constructor
      · exact sub_nonneg.mpr ((le_div_iff₀ hR₀).mpr (by linarith [hr.1]))
      · have : 2*r/R ≤ 2 := (div_le_iff₀ hR₀).mpr (by linarith [hr.2])
        linarith
    have hp (t : ℝ) : 2/R * ‖v (r,t)‖^2 + (2*r/R-1) *
        (2*((v (r,t)).re*(radial v r t).re + (v (r,t)).im*(radial v r t).im)) ≤
        (12*R^2)*r*polarEnergy w v r t := by
      let x := ‖v (r,t)‖^2
      let y := ‖radial v r t‖^2
      have hx : 0 ≤ x := sq_nonneg _
      have hy : 0 ≤ y := sq_nonneg _
      have H : 2*((v (r,t)).re*(radial v r t).re + (v (r,t)).im*(radial v r t).im) ≤ x+y := by
        dsimp [x,y]
        rw [norm_square,norm_square]
        nlinarith [sq_nonneg ((v (r,t)).re-(radial v r t).re),sq_nonneg ((v (r,t)).im-(radial v r t).im)]
      have hp₁ : (2*r/R-1)*(2*((v (r,t)).re*(radial v r t).re + (v (r,t)).im*(radial v r t).im)) ≤ x+y :=
        (mul_le_mul_of_nonneg_left H hla.1).trans (mul_le_of_le_one_left (add_nonneg hx hy) hla.2)
      have hr₁ : 1/2 ≤ r := by linarith [hr.1]
      have hRr : 1+r^2 ≤ 2*R^2 := by nlinarith [pow_le_pow_left₀ hr₀.le hr.2.le 2]
      have hfac : 3 ≤ (12*R^2)*r/(1+r^2) := by
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hr₁)]
      have hRx : (2/R)*x + x ≤ 3*x := by
        have h : 2/R ≤ 2 := (div_le_iff₀ hR₀).mpr (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right h hx]
      have hFy : y ≤ (12*R^2)*r*y := by
        apply le_mul_of_one_le_left hy
        nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hr₁),sq_nonneg (R-1)]
      have hE : y + x/(1+r^2) ≤ polarEnergy w v r t := by
        unfold polarEnergy kinetic x y
        nlinarith [div_nonneg (sq_nonneg ‖angular v r t‖) (sq_nonneg r),
          mul_nonneg (sq_nonneg (w r)) (sq_nonneg (v (r,t)).im)]
      calc
        _ ≤ 3*x+y := by linarith
        _ ≤ ((12*R^2)*r/(1+r^2))*x + (12*R^2)*r*y :=
          add_le_add (mul_le_mul_of_nonneg_right hfac hx) hFy
        _ = (12*R^2)*r*(y+x/(1+r^2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
    have hC : Continuous (fun t ↦ polarEnergy w v r t) :=
      continuousOn_univ.mp ((polar_energy_continuous hw hv).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ _ ↦ hr₀))
    have hV : Continuous (fun t ↦ v (r,t)) := hv.continuous.comp (continuous_const.prodMk continuous_id)
    have hD : Continuous (fun t ↦ radial v r t) :=
      (partial_continuous hv 0).comp (continuous_const.prodMk continuous_id)
    have hS : Continuous (fun t ↦ 2*((v (r,t)).re*(radial v r t).re +
        (v (r,t)).im*(radial v r t).im)) := by fun_prop
    have hFc : Continuous (fun t ↦ F (r,t)) := hV.norm.pow 2
    rw [(hLd r).deriv, ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hFc.const_mul _).intervalIntegrable _ _)
        ((hS.const_mul _).intervalIntegrable _ _)]
    change _ ≤ (12*R^2)*(r*∫ t in (0:ℝ)..2*π, polarEnergy w v r t)
    rw [← mul_assoc,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((((hV.norm.pow 2).const_mul _).add (hS.const_mul _)).intervalIntegrable _ _)
      ((hC.const_mul _).intervalIntegrable _ _) (fun t _ ↦ hp t)
  have hLcont : Continuous L := by
    have hMc := continuous_iff_continuousAt.mpr fun r ↦ (hMd r).continuousAt
    exact (((continuous_id.const_mul 2).div_const R).sub continuous_const).mul hMc
  have hlc : Continuous (deriv L) := by
    have H₁ : Continuous M := continuous_iff_continuousAt.mpr fun r ↦ (hMd r).continuousAt
    have H₂ : Continuous (fun rt : ℝ × ℝ ↦ 2*((v rt).re*(polarPartial 0 v rt).re +
        (v rt).im*(polarPartial 0 v rt).im)) := by
      have hh := partial_continuous hv 0
      have hv' := hv.continuous
      fun_prop
    have H₃ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun r t ↦ 2*((v (r,t)).re*(radial v r t).re + (v (r,t)).im*(radial v r t).im)) H₂ 0 (2*π)
    have H₄ : deriv L = fun r ↦ (2/R)*M r + (2*r/R-1)*(∫ t in (0:ℝ)..2*π,
        2*((v (r,t)).re*(radial v r t).re + (v (r,t)).im*(radial v r t).im)) := funext (fun r ↦ (hLd r).deriv)
    rw [H₄]
    exact (H₁.const_mul _).add ((((continuous_id.const_mul 2).div_const R).sub continuous_const).mul H₃)
  have htrace : M R ≤ (12*R^2)*∫ r in R/2..R, I r := by
    have he : L R = M R := by dsimp [L]; field_simp; ring
    have he' : L (R/2) = 0 := by dsimp [L]; field_simp; ring
    have HF := intervalIntegral.integral_deriv_eq_sub
      (fun r _ ↦ (hLd r).differentiableAt) (hlc.intervalIntegrable (μ := volume) (R/2) R)
    rw [he,he',sub_zero] at HF
    rw [← HF,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on_of_le_Ioo (by linarith)
      (hlc.intervalIntegrable _ _) ((hIc.const_mul _).intervalIntegrable_of_Icc (by linarith)) hder
  have hI : (∫ r in R/2..R, I r) ≤ ∫ y in ball (0:ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y := by
    let E := planarEnergyDensity w (withoutZeroPhase w z)
    have hE := removed_energy_integrable hw hz hR₀.le
    have hsub : shell (R/2) R ⊆ ball (0:ℝ²) R := sdiff_subset
    have hEq : (∫ r in R/2..R, I r) = ∫ y in shell (R/2) R, E y := by
      rw [integral_shell (by positivity) (by linarith) (hE.mono_set hsub)]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le (by linarith : R/2 ≤ R)] at hr
      have H : (∫ t in (0:ℝ)..2*π, polarEnergy w v r t) = ∫ t in (0:ℝ)..2*π, E (polar r t) :=
        intervalIntegral.integral_congr fun t _ ↦ (energy_without (t := t) hw hz
          ((show 0 < R/2 by positivity).trans_le hr.1)).symm
      simp only [I,H,E]
    rw [hEq]
    exact setIntegral_mono_set hE (.of_forall fun y ↦ by unfold E planarEnergyDensity planarGradSq; positivity)
      hsub.eventuallySubset
  exact htrace.trans (mul_le_mul_of_nonneg_left hI (by positivity))

private theorem polarForm_abs_bound {w : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hWB : ∀ r > 0, |1-w r^2| ≤ B/(1+r^2)) (v : ℝ × ℝ → ℂ)
    {r : ℝ} (hr : 0 < r) (t : ℝ) :
    |polarForm w v r t| ≤ (B+2)*polarEnergy w v r t := by
  have H := hWB r hr
  have hV : 0 ≤ kinetic v r t := by unfold kinetic; positivity
  have hQ : 0 ≤ ‖v (r,t)‖^2/(1+r^2) := by positivity
  have hI : 0 ≤ w r^2*(v (r,t)).im^2 := by positivity
  have hP' : |(1-w r^2)*‖v (r,t)‖^2| ≤ B*(‖v (r,t)‖^2/(1+r^2)) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖v (r,t)‖)]
    exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans_eq (by ring)
  unfold polarForm polarEnergy
  exact ((abs_add_le ..).trans (add_le_add (abs_sub ..) le_rfl)).trans (by
    rw [abs_of_nonneg hV, abs_of_nonneg (by positivity : 0 ≤ 2*w r^2*(v (r,t)).im^2)]
    nlinarith only [hP',mul_nonneg hB hV,mul_nonneg hB hI,mul_nonneg hB hQ,hV,hQ,hI])

private theorem polarForm_continuous {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ 1 v) :
    ContinuousOn (fun p : ℝ × ℝ ↦ polarForm w v p.1 p.2) polarDomain := by
  have hcK : ContinuousOn (fun p : ℝ × ℝ ↦ kinetic v p.1 p.2) polarDomain := by
    have H : Continuous (fun p : ℝ × ℝ ↦ ‖angular v p.1 p.2‖^2) := by
      exact ((partial_continuous hv 1).add ((show Continuous (fun _ : ℝ × ℝ ↦ Complex.I) from continuous_const).mul hv.continuous)).norm.pow 2
    exact (partial_continuous hv 0).norm.pow 2 |>.continuousOn.add
      (H.continuousOn.div (continuousOn_fst.pow 2) (fun p hp ↦ pow_ne_zero _
        (ne_of_gt (show 0 < p.1 from hp))))
  have hw' : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) polarDomain :=
    hw.continuousOn.comp continuousOn_fst (fun p hp ↦ show p.1 ∈ Ici (0:ℝ) from (show 0 < p.1 from hp).le)
  exact (hcK.sub ((continuousOn_const.sub (hw'.pow 2)).mul (hv.continuous.norm.pow 2).continuousOn)).add
    ((continuousOn_const.mul (hw'.pow 2)).mul ((Complex.continuous_im.comp hv.continuous).pow 2).continuousOn)

set_option maxHeartbeats 450000 in
private theorem polarForm_average_bound {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {v : ℝ × ℝ → ℂ} (hv : ContDiff ℝ 1 v) {B r : ℝ} (hr : 0 < r)
    (hAb : ∀ t, |polarForm w v r t| ≤ (B+2)*polarEnergy w v r t) :
    |r * DiscCoercivity.average (polarForm w v r)| ≤
      (B+2) * (r * DiscCoercivity.average (polarEnergy w v r)) := by
  have hcW := polarForm_continuous hw hv
  have hc : ContinuousOn (fun t : ℝ ↦ (r,t)) univ :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hm : MapsTo (fun t : ℝ ↦ (r,t)) univ polarDomain := fun _ _ ↦ hr
  have hC₀ : Continuous (polarForm w v r) := by
    refine continuousOn_univ.mp ?_
    exact ContinuousOn.comp' (f := fun t : ℝ ↦ (r,t))
      (g := fun p : ℝ × ℝ ↦ polarForm w v p.1 p.2) hcW hc hm
  have hC₁ : Continuous (polarEnergy w v r) := by
    refine continuousOn_univ.mp ?_
    exact ContinuousOn.comp' (f := fun t : ℝ ↦ (r,t))
      (g := fun p : ℝ × ℝ ↦ polarEnergy w v p.1 p.2) (polar_energy_continuous hw hv) hc hm
  have H := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := polarForm w v r) (neg_le_self Real.pi_pos.le)
  have H' := intervalIntegral.integral_mono_on (neg_le_self Real.pi_pos.le)
    (hC₀.norm.intervalIntegrable (μ := volume) _ _) ((hC₁.const_mul (B+2)).intervalIntegrable _ _)
    (fun t _ ↦ hAb t)
  rw [intervalIntegral.integral_const_mul] at H'
  simp only [DiscCoercivity.average,smul_eq_mul,abs_mul,abs_of_nonneg hr.le,
    abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  calc
    _ = (r*(2*π)⁻¹)*‖∫ t in -π..π, polarForm w v r t‖ := by rw [Real.norm_eq_abs,mul_assoc]
    _ ≤ (r*(2*π)⁻¹)*((B+2)*∫ t in -π..π, polarEnergy w v r t) :=
      mul_le_mul_of_nonneg_left (H.trans H') (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem continuity_global {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ R ≥ 1, ∀ {z : ℝ² → ℂ}, ContDiff ℝ 1 z → |discForm w R z| ≤ C * splitEnergy w R z := by
  obtain ⟨B,hB,hWB,hLB⟩ := profile_form_bounds hw
  let C := (2*π)+(B+2)+12*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,fun R hR z hz ↦ ?_⟩
  have hR₀ := zero_lt_one.trans_le hR
  let v := removeMean (slice z)
  let V := withoutZeroPhase w z
  let E := ∫ y in ball (0:ℝ²) R, planarEnergyDensity w V y
  let P := ∫ r in (0:ℝ)..R, phaseMeanDensity w z r
  let A := ∫ r in (0:ℝ)..R, r*DiscCoercivity.average (polarForm w v r)
  let M := ∫ t in (0:ℝ)..2*π, ‖v (R,t)‖^2
  have hE : 0 ≤ E := integral_nonneg (fun _ ↦ by unfold planarEnergyDensity planarGradSq; positivity)
  have hP : 0 ≤ P := intervalIntegral.integral_nonneg hR₀.le fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1
  have hM : 0 ≤ M := intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun _ _ ↦ sq_nonneg _)
  have hv := removeMean_smooth (slice_smooth hz)
  have hcW := polarForm_continuous hw hv
  let AW (r : ℝ) := r * DiscCoercivity.average (polarForm w v r)
  let EW (r : ℝ) := r * DiscCoercivity.average (polarEnergy w v r)
  have hBound (r : ℝ) (hr : 0 < r) : |AW r| ≤ (B+2)*EW r :=
    polarForm_average_bound hw hv hr (polarForm_abs_bound hB hWB v hr)
  have hEW : IntervalIntegrable EW volume 0 R := removed_average_integrable hw hz hR₀.le
  have hAW : IntervalIntegrable AW volume 0 R := by
    let W (p : ℝ × ℝ) := p.1 * polarForm w v p.1 p.2
    let μ := volume.restrict (Ioc (0:ℝ) R)
    let ν := volume.restrict (Ioc (-π) π)
    have hC₀ : ContinuousOn W polarDomain := continuousOn_fst.mul hcW
    have hm : AEStronglyMeasurable W (μ.prod ν) := by
      unfold μ ν
      rw [Measure.prod_restrict,← Measure.volume_eq_prod]
      exact (hC₀.mono (show Ioc (0:ℝ) R ×ˢ Ioc (-π) π ⊆ polarDomain from fun p hp ↦ hp.1.1)).aestronglyMeasurable
        (measurableSet_Ioc.prod measurableSet_Ioc)
    have he : AW = fun r ↦ (2*π)⁻¹ * ∫ t, W (r,t) ∂ν := by
      funext r
      simp only [AW,W,ν,← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le),DiscCoercivity.average,smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    have hm' : AEStronglyMeasurable AW μ := by
      rw [he]
      exact hm.integral_prod_right'.const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀.le] at hEW ⊢
    refine (hEW.const_mul (B+2)).mono' hm' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with r hr
    exact hBound r hr.1
  have hEeq : E = (2*π)*(∫ r in (0:ℝ)..R, EW r) := by
    dsimp [E]
    rw [integral_ball_average hR₀.le (removed_energy_integrable hw hz hR₀.le)]
    congr 1
    apply intervalIntegral.integral_congr_Ioo_of_le hR₀.le
    intro r hr
    have H : (∫ t in -π..π, planarEnergyDensity w V (polar r t)) =
        ∫ t in -π..π, polarEnergy w v r t :=
      intervalIntegral.integral_congr fun t _ ↦ energy_without (t := t) hw hz hr.1
    simp only [EW,DiscCoercivity.average,V] at H ⊢
    rw [H]
  have hAB : |A| ≤ (2*π)⁻¹*((B+2)*E) := by
    have H := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := AW) hR₀.le
    have H' := intervalIntegral.integral_mono_on_of_le_Ioo hR₀.le hAW.norm (hEW.const_mul (B+2))
      (fun r hr ↦ hBound r hr.1)
    rw [intervalIntegral.integral_const_mul] at H'
    change |∫ r in (0:ℝ)..R, AW r| ≤ _
    rw [hEeq]
    exact (H.trans H').trans_eq (by field_simp [Real.pi_pos.ne'])
  have htrace : M ≤ 12*R^2*E := removed_trace hw hz hR
  have hBd : |R*logDeriv w R*M| ≤ 12*B*E := by
    rw [abs_mul,abs_mul,abs_of_pos hR₀,abs_of_nonneg hM]
    calc
      _ ≤ R*(B/R^3)*(12*R^2*E) := mul_le_mul
        (mul_le_mul_of_nonneg_left (hLB R hR) hR₀.le) htrace hM (by positivity)
      _ = _ := by field_simp [hR₀.ne']
  have hEq : discForm w R z = (2*π)*P+(2*π)*A-R*logDeriv w R*M := by
    have hp : Periodic (fun t ↦ ‖v (R,t)‖^2) (2*π) := (removeMean_periodic z R).comp (fun x : ℂ ↦ ‖x‖^2)
    have H := hp.intervalIntegral_add_eq (-π) 0
    rw [show -π+2*π = π by ring,zero_add] at H
    have h := mean_disc_remove hw hz hR₀
    change (2*π)⁻¹*discForm w R z = P+A-R*logDeriv w R*DiscCoercivity.average (fun t ↦ ‖v (R,t)‖^2) at h
    rw [DiscCoercivity.average,smul_eq_mul,H] at h
    apply (mul_left_cancel₀ (inv_ne_zero Real.two_pi_pos.ne'))
    rw [h]
    dsimp [M]
    field_simp [Real.pi_pos.ne']
  rw [hEq]
  have HH : |(2*π)*P+(2*π)*A-R*logDeriv w R*M| ≤ (2*π)*P+(2*π)*|A|+12*B*E := by
    calc
      _ ≤ |(2*π)*P+(2*π)*A|+|R*logDeriv w R*M| := abs_sub _ _
      _ ≤ |(2*π)*P|+|(2*π)*A|+12*B*E := add_le_add (abs_add_le _ _) hBd
      _ = _ := by rw [abs_of_nonneg (mul_nonneg Real.two_pi_pos.le hP),abs_mul,abs_of_pos Real.two_pi_pos]
  refine HH.trans ?_
  have h' := mul_le_mul_of_nonneg_left hAB Real.two_pi_pos.le
  rw [← mul_assoc,mul_inv_cancel₀ Real.two_pi_pos.ne',one_mul] at h'
  change _ ≤ C*(P+E)
  dsimp [C]
  nlinarith only [h',hP,hE,mul_nonneg hB hP,mul_nonneg Real.two_pi_pos.le hE]

end GPFilament.DiscPhase
