/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseShell
public import GPFilament.Linear.DiscPhasePolar

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.DiscPhase

open EuclideanSpace DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem profile_lower {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ c > 0, (∀ r ≥ 1, c ≤ w r) ∧ (∀ r, 0 < r → r ≤ 1 → c*r ≤ w r) := by
  obtain ⟨c,_,hc,h⟩ := hw.toGL.exists_bound_min
  refine ⟨c,hc, ?_,?_⟩
  · intro r hr
    simpa [min_eq_right hr] using (h r (zero_lt_one.trans_le hr)).1
  · intro r hr hr'
    simpa [min_eq_left hr'] using (h r hr).1

theorem E_polar {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    planarEnergyDensity w (withoutZeroPhase w z) (polar r t) =
       ‖radial (removeMean (slice z)) r t‖^2 +
         ‖angular (removeMean (slice z)) r t‖^2/r^2 +
         ‖removeMean (slice z) (r,t)‖^2/(1+r^2) +
         ⟪vortex w (polar r t), withoutZeroPhase w z (polar r t)⟫_ℝ^2 := by
  rw [energy_without hw hz hr,inner_vortex_slice hr,slice_without_eq hw hz.continuous (show (r,t) ∈ polarDomain from hr)]
  unfold polarEnergy kinetic
  ring

theorem phase_jet_pointwise {w : ℝ → ℝ} (hw : IsVortexProfile w) {c : ℝ}
    (hc : 0 < c) (hlim : ∀ r ≥ 1, c ≤ w r) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    planarGradSq (planarQuotient w z) (polar r t) + (planarQuotient w z (polar r t)).im^2 ≤
      (10/c^2+1/c^4) * planarEnergyDensity w (withoutZeroPhase w z) (polar r t) +
      (3/c^2) * (w r * deriv (zeroPhase w z) r)^2 := by
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hw' := hw.pos hr'
  have hy : polar r t ≠ 0 := norm_ne_zero_iff.mp ((norm_polar_of_pos hr' t).trans_ne hr'.ne')
  let u := slice z
  let v := removeMean u
  let f := zeroPhase w z
  let ψ := planarQuotient w z
  have hv : DifferentiableAt ℝ v (r,t) := (removeMean_smooth (slice_smooth hz)).differentiable (by simp) (r,t)
  have he {s : ℝ} (hs : 0 < s) (t' : ℝ) :
      pullback ψ (s,t') = (f s : ℂ) + v (s,t') / (w s : ℂ) := by
    rw [show pullback ψ (s,t') = planarQuotient w z (polar s t') from rfl,quotient_slice hw z hs t']
    have hm := zeroPhase_eq hw hz.continuous hs
    simp only [f,hm,v,removeMean,u,Complex.ofReal_div,sub_div]
    ring
  have hR : deriv (fun s ↦ pullback ψ (s,t)) r =
      (deriv f r : ℝ) + (radial v r t - ((logDeriv w r : ℝ) : ℂ)*v (r,t))/(w r : ℂ) := by
    have H : (fun s ↦ pullback ψ (s,t)) =ᶠ[𝓝 r] fun s ↦ (f s : ℂ) + v (s,t)/(w s : ℂ) := by
      filter_upwards [Ioi_mem_nhds hr'] with s hs using he hs t
    rw [H.deriv_eq]
    have hF : HasDerivAt (fun s ↦ (f s : ℂ)) ((deriv f r : ℝ) : ℂ) r :=
      ((zeroPhase_smoothAt hw hz hr').differentiableAt (by simp)).hasDerivAt.ofReal_comp
    have hW := (hw.toGL.hasDerivAt hr').ofReal_comp
    have H' := hF.fun_add ((radial_hasDerivAt hv).div hW (by exact_mod_cast hw'.ne'))
    have hD : deriv (fun s ↦ (f s : ℂ) + v (s,t)/(w s : ℂ)) r = _ := H'.deriv
    rw [hD,logDeriv_apply]
    push_cast
    field_simp [show (w r : ℂ) ≠ 0 by exact_mod_cast hw'.ne']
  have hT : deriv (fun s ↦ pullback ψ (r,s)) t =
      (angular v r t - Complex.I*v (r,t))/(w r : ℂ) := by
    rw [funext (he hr')]
    have H := (hasDerivAt_const t (f r : ℂ)).fun_add ((angular_hasDerivAt hv).div_const (w r : ℂ))
    rw [H.deriv,angular]
    ring
  have hφ := (quotient_smoothAt hw hy hz.contDiffAt).differentiableAt (by simp)
  have he' : (planarQuotient w z (polar r t)).im^2 ≤ c⁻¹^4 *
      ⟪vortex w (polar r t), withoutZeroPhase w z (polar r t)⟫_ℝ^2 := by
    rw [amplitude_quotient hw z hy,norm_polar_of_pos hr']
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ c) (hlim r hr) 4
    have H : 1 ≤ c⁻¹^4 * w r^4 := by
      rw [inv_pow, ← div_eq_inv_mul]
      exact (le_div_iff₀ (by positivity)).mpr (by simpa using h)
    calc
      _ ≤ (c⁻¹^4*w r^4)*(planarQuotient w z (polar r t)).im^2 :=
        le_mul_of_one_le_left (sq_nonneg _) H
      _ = _ := by ring
  have hL : |logDeriv w r| ≤ 1/r := by
    rw [logDeriv_apply,abs_of_pos (hw.toGL.logDeriv_pos hr')]
    simpa [one_div] using (hw.toGL.logDeriv_lt_inv hr').le
  have hG₁ : ‖deriv (fun s ↦ pullback ψ (s,t)) r‖^2 ≤
      (3/c^2)*((w r * deriv f r)^2 + ‖radial v r t‖^2 + ‖v (r,t)‖^2/r^2) := by
    rw [hR]
    have hEq : ((deriv f r : ℝ) : ℂ) + (radial v r t - ((logDeriv w r : ℝ) : ℂ)*v (r,t))/(w r : ℂ) =
        (((w r * deriv f r : ℝ) : ℂ) + radial v r t - ((logDeriv w r : ℝ) : ℂ)*v (r,t))/(w r : ℂ) := by
      push_cast
      field_simp [show (w r : ℂ) ≠ 0 by exact_mod_cast hw'.ne']
      ring
    rw [hEq,norm_div,Complex.norm_real,Real.norm_of_nonneg hw'.le,div_pow]
    have H := (norm_sub_le (((w r * deriv f r : ℝ) : ℂ) + radial v r t) (((logDeriv w r : ℝ) : ℂ)*v (r,t))).trans
      (add_le_add (norm_add_le ..) le_rfl)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, Complex.norm_real,Real.norm_eq_abs] at H
    have HH := H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) HH 2
    have hsum : (|w r*deriv f r| + ‖radial v r t‖ + 1/r*‖v (r,t)‖)^2 ≤
        3*((w r*deriv f r)^2 + ‖radial v r t‖^2 + ‖v (r,t)‖^2/r^2) := by
      have H' : (1/r*‖v (r,t)‖)^2 = ‖v (r,t)‖^2/r^2 := by ring
      rw [← H',← sq_abs (w r*deriv f r)]
      nlinarith [sq_nonneg (|w r*deriv f r|-‖radial v r t‖),
        sq_nonneg (|w r*deriv f r|-1/r*‖v (r,t)‖),sq_nonneg (‖radial v r t‖-1/r*‖v (r,t)‖)]
    calc
      _ ≤ (3*((w r*deriv f r)^2 + ‖radial v r t‖^2 + ‖v (r,t)‖^2/r^2))/(w r)^2 :=
        div_le_div_of_nonneg_right (hsq.trans hsum) (by positivity)
      _ ≤ (3*((w r*deriv f r)^2 + ‖radial v r t‖^2 + ‖v (r,t)‖^2/r^2))/c^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hc.le (hlim r hr) 2)
      _ = _ := by ring
  have hG₂ : ‖deriv (fun s ↦ pullback ψ (r,s)) t‖^2/r^2 ≤
      (2/c^2)*(‖angular v r t‖^2/r^2 + ‖v (r,t)‖^2/r^2) := by
    rw [hT,norm_div,Complex.norm_real,Real.norm_of_nonneg hw'.le,div_pow]
    have H := norm_sub_le (angular v r t) (Complex.I*v (r,t))
    rw [norm_mul,Complex.norm_I,one_mul] at H
    have hh := pow_le_pow_left₀ (norm_nonneg _) H 2
    have hsum : (‖angular v r t‖+‖v (r,t)‖)^2 ≤ 2*(‖angular v r t‖^2+‖v (r,t)‖^2) := by
      nlinarith [sq_nonneg (‖angular v r t‖-‖v (r,t)‖)]
    calc
      _ ≤ (2*(‖angular v r t‖^2+‖v (r,t)‖^2))/(w r)^2/r^2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hh.trans hsum) (by positivity)) (by positivity)
      _ ≤ (2*(‖angular v r t‖^2+‖v (r,t)‖^2))/c^2/r^2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hc.le (hlim r hr) 2)) (by positivity)
      _ = _ := by ring
  have hmass : ‖v (r,t)‖^2/r^2 ≤ 2*(‖v (r,t)‖^2/(1+r^2)) := by
    calc
      _ ≤ ‖v (r,t)‖^2/((1+r^2)/2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
      _ = _ := by field_simp
  have hC : 0 ≤ 1/c^2 := by positivity
  have hC' : 0 ≤ 1/c^4 := by positivity

  have hP : c⁻¹^4 = 1/c^4 := by rw [inv_pow,one_div]
  rw [hP] at he'
  rw [kinetic_pullback hr' hφ,E_polar hw hz hr']
  change ‖deriv (fun s ↦ pullback ψ (s,t)) r‖^2 +
      ‖deriv (fun s ↦ pullback ψ (r,s)) t‖^2 / r^2 + (planarQuotient w z (polar r t)).im^2 ≤
    (10/c^2+1/c^4) * (‖radial v r t‖^2 + ‖angular v r t‖^2/r^2 +
    ‖v (r,t)‖^2/(1+r^2) + _) + (3/c^2)*(w r*deriv f r)^2
  have h₁ := mul_nonneg hC (sq_nonneg ‖radial v r t‖)
  have h₂ := mul_nonneg hC (div_nonneg (sq_nonneg ‖angular v r t‖) (sq_nonneg r))
  have h₃ := mul_nonneg hC (sq_nonneg ⟪vortex w (polar r t), withoutZeroPhase w z (polar r t)⟫_ℝ)
  have h₄ := mul_nonneg hC' (show 0 ≤ ‖radial v r t‖^2 + ‖angular v r t‖^2/r^2 +
      ‖v (r,t)‖^2/(1+r^2) by positivity)
  have hm := mul_le_mul_of_nonneg_left hmass hC
  have H := add_le_add (add_le_add hG₁ hG₂) he'
  refine H.trans ?_
  simp only [div_eq_mul_inv] at hm h₁ h₂ h₃ h₄ ⊢
  nlinarith only [hm,h₁,h₂,h₃,h₄]

theorem phaseEnergy_global {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ R ≥ 1, ∀ {z : ℝ² → ℂ}, ContDiff ℝ 1 z →
      ∫ y in shell 1 R, (planarGradSq (planarQuotient w z) y + (planarQuotient w z y).im^2) ≤
        C * splitEnergy w R z := by
  obtain ⟨c,hc,hwc,_⟩ := profile_lower hw
  let A := 10/c^2+1/c^4
  let B := (3/c^2)*(2*π)
  let C := A+B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C,add_nonneg hA hB,fun R hR z hz ↦ ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  let G (y : ℝ²) := planarGradSq (planarQuotient w z) y + (planarQuotient w z y).im^2
  let E := planarEnergyDensity w (withoutZeroPhase w z)
  let P (y : ℝ²) := (w ‖y‖*deriv (zeroPhase w z) ‖y‖)^2
  let S := shell 1 R
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hSU : closedBall (0:ℝ²) R \ ball 0 1 ⊆ U := by
    intro y hy
    exact mem_compl_singleton_iff.mpr (fun h ↦ hy.2 (by simp [h]))
  have hPg : ContinuousOn P U := by
    intro y hy
    have hn := mem_compl_singleton_iff.mp hy
    have hr := norm_pos_iff.mpr hn
    have hD := ((zeroPhase_smoothAt hw hz hr).derivWithin (m := 0) (by simp)).continuousAt
    have hW := hw.continuousOn.continuousAt (Ici_mem_nhds hr)
    exact (((hW.mul hD).pow 2).comp continuous_norm.continuousAt).continuousWithinAt
  have hGc : ContinuousOn G U := by
    have hQ : ContDiffOn ℝ 1 (planarQuotient w z) U := fun _ hy ↦
      (quotient_smoothAt hw (mem_compl_singleton_iff.mp hy) hz.contDiffAt).contDiffWithinAt
    have hD : ContinuousOn (fderiv ℝ (planarQuotient w z)) U :=
      (hQ.continuousOn_fderivWithin hU.uniqueDiffOn (by norm_num)).congr
        (fun _ hx ↦ (fderivWithin_of_isOpen hU hx).symm)
    have hG : ContinuousOn (planarGradSq (planarQuotient w z)) U := by
      unfold planarGradSq
      simp only [Fin.sum_univ_two]
      exact ((hD.clm_apply continuousOn_const).norm.pow 2).add ((hD.clm_apply continuousOn_const).norm.pow 2)
    exact hG.add ((Complex.continuous_im.comp_continuousOn hQ.continuousOn).pow 2)
  have hPi := integrable_shell (hPg.mono hSU)
  have hGi := integrable_shell (hGc.mono hSU)
  have hEi := removed_energy_integrable hw hz hR₀.le
  have hE (y : ℝ²) : 0 ≤ E y := by unfold E planarEnergyDensity planarGradSq; positivity
  have hPE : (∫ y in S, P y) ≤ (2*π)*(∫ r in (0:ℝ)..R, phaseMeanDensity w z r) := by
    rw [integral_shell zero_le_one hR hPi, ← intervalIntegral.integral_const_mul]
    have H (r : ℝ) (hr : r ∈ Icc 1 R) :
        r * (∫ t in (0:ℝ)..2*π, P (polar r t)) = (2*π) * phaseMeanDensity w z r := by
      simp only [P,norm_polar_of_pos (zero_lt_one.trans_le hr.1),intervalIntegral.integral_const,
        sub_zero,smul_eq_mul,phaseMeanDensity]
      ring
    rw [show (∫ r in (1:ℝ)..R, r * ∫ t in (0:ℝ)..2*π, P (polar r t)) =
      ∫ r in (1:ℝ)..R, (2*π) * phaseMeanDensity w z r from
      intervalIntegral.integral_congr (fun r hr ↦ H r (uIcc_of_le hR ▸ hr)),intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ Real.two_pi_pos.le
    rw [intervalIntegral.integral_of_le hR,intervalIntegral.integral_of_le hR₀.le]
    exact setIntegral_mono_set (phaseMean_integrable hw hz hR₀).1
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun _ hr ↦ mul_nonneg (sq_nonneg _) hr.1.le))
      (show Ioc (1:ℝ) R ⊆ Ioc (0:ℝ) R from fun _ hr ↦ ⟨zero_lt_one.trans hr.1,hr.2⟩).eventuallySubset
  have hEE : (∫ y in S,E y) ≤ ∫ y in ball 0 R,E y :=
    setIntegral_mono_set hEi (.of_forall hE) (sdiff_subset.eventuallySubset)
  have hpoint (y : ℝ²) (hy : y ∈ S) : G y ≤ A*E y + (3/c^2)*P y := by
    have hr := (mem_shell.mp hy).1
    obtain ⟨r,t,hr₀,rfl⟩ := exists_polar_of_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le hr))
    rw [norm_polar_of_pos hr₀] at hr
    simpa only [G,E,P,A,norm_polar_of_pos hr₀] using phase_jet_pointwise hw hc hwc hz hr t
  change (∫ y in S, G y) ≤ _
  refine (setIntegral_mono_on hGi (((hEi.mono_set sdiff_subset).const_mul A).add (hPi.const_mul _))
    (measurable_shell 1 R) hpoint).trans ?_
  change (∫ y in S,A*E y + (3/c^2)*P y) ≤ _
  rw [integral_add ((hEi.mono_set (show S ⊆ ball 0 R from sdiff_subset)).const_mul _) (hPi.const_mul _),
    integral_const_mul,integral_const_mul]
  have H := add_le_add (mul_le_mul_of_nonneg_left hEE hA)
    (mul_le_mul_of_nonneg_left hPE (show 0 ≤ 3/c^2 by positivity))
  have hEN : 0 ≤ ∫ y in ball 0 R, E y := integral_nonneg hE
  have hPN : 0 ≤ ∫ r in (0:ℝ)..R, phaseMeanDensity w z r :=
    intervalIntegral.integral_nonneg hR₀.le fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1
  refine H.trans ?_
  change _ ≤ (A+B)*((∫ r in (0:ℝ)..R, phaseMeanDensity w z r)+∫ y in ball 0 R,E y)
  dsimp only [B]
  nlinarith only [mul_nonneg hA hPN,mul_nonneg hB hEN]

end GPFilament.DiscPhase
