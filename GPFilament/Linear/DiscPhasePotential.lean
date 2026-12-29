/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseAnchor

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.DiscPhase

open EuclideanSpace DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem weighted_mean_mass {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) :
    (2*π)*(∫ r in a..R, w r^2*(zeroPhase w z r)^2*r) ≤ ∫ y in shell a R, ‖z y‖^2 := by
  let f := zeroPhase w z
  have hwc := hw.continuousOn.mono (show Icc a R ⊆ Ici 0 from fun _ hr ↦ ha.le.trans hr.1)
  have hc : ContinuousOn f (Icc a R) := fun r hr ↦
    (zeroPhase_smoothAt hw hz (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  have hI : ContinuousOn (fun r ↦ w r^2*(f r)^2*r) (Icc a R) :=
    ((hwc.pow 2).mul (hc.pow 2)).mul continuousOn_id
  have hZ : Continuous (fun rt : ℝ × ℝ ↦ ‖z (polar rt.1 rt.2)‖^2) := (hz.continuous.comp continuous_polar).norm.pow 2
  have hIc : Continuous (fun r ↦ r * ∫ t in (0:ℝ)..2*π, ‖z (polar r t)‖^2) :=
    continuous_id.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r t ↦ ‖z (polar r t)‖^2) hZ _ _)
  have hzc : Continuous (fun y ↦ ‖z y‖^2) := hz.continuous.norm.pow 2
  rw [integral_shell ha.le hR (integrable_shell hzc.continuousOn),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (μ := volume) hR ((hI.const_mul _).intervalIntegrable_of_Icc hR)
    (hIc.intervalIntegrable _ _) fun r hr ↦ ?_
  have hJ := zeroPhase_jensen hw hz (ha.trans_le hr.1)
  have hN (t : ℝ) : w r^2*(planarQuotient w z (polar r t)).re^2 ≤ ‖z (polar r t)‖^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (planarQuotient w z (polar r t))) 2
    rw [sq_abs] at H
    refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq ?_
    rw [planarQuotient,norm_div,norm_mul,Complex.norm_I,one_mul,← vortex_eq,hw.norm_vortex,norm_polar_of_pos (ha.trans_le hr.1),div_pow]
    field_simp [(hw.pos (ha.trans_le hr.1)).ne']
  have hψ (t : ℝ) : polar r t ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_polar_of_pos (ha.trans_le hr.1) t).trans_ne (ha.trans_le hr.1).ne')
  have hψc : Continuous (fun t ↦ (planarQuotient w z (polar r t)).re^2) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact (Complex.continuous_re.continuousAt.comp (((quotient_smoothAt hw (hψ t) hz.contDiffAt).continuousAt).comp
      (continuous_polar_angle r).continuousAt)).pow 2
  have H := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    ((hψc.const_mul (w r^2)).intervalIntegrable (μ := volume) _ _)
    (((hz.continuous.comp (continuous_polar_angle r)).norm.pow 2).intervalIntegrable _ _) (fun t _ ↦ hN t)
  rw [intervalIntegral.integral_const_mul] at H
  have H' := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hJ (sq_nonneg (w r))).trans H)
    (ha.le.trans hr.1)
  exact (by
    calc
      _ = r*(w r^2*(2*π*(f r)^2)) := by ring
      _ ≤ _ := H')

theorem phase_trace_from_one {f : ℝ → ℝ} {s d δ : ℝ} (hs : 1 ≤ s) (hd : 0 ≤ d) (hδ : 0 < δ)
    (hf : ∀ r ∈ Icc 1 s, ContDiffAt ℝ 1 f r) :
    d * (∫ r in (1:ℝ)..s, f r^2) ≤
      δ*(∫ r in (1:ℝ)..s, (deriv f r)^2*r) + d^2/δ*(∫ r in (1:ℝ)..s, f r^2*r) +
        d*(s*f s^2) := by
  let F (r : ℝ) := r*(f r)^2
  have hc : ContinuousOn f (Icc 1 s) := fun r hr ↦ (hf r hr).continuousAt.continuousWithinAt
  have hdc : ContinuousOn (deriv f) (Icc 1 s) := fun r hr ↦
    ((hf r hr).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hF (r : ℝ) (hr : r ∈ Icc 1 s) :
      HasDerivAt F (f r^2+2*r*f r*deriv f r) r := by
    convert (hasDerivAt_id' r).fun_mul (((hf r hr).differentiableAt (by simp)).hasDerivAt.pow 2) using 1
    norm_num
    ring
  have hFc : ContinuousOn (fun r ↦ f r^2+2*r*f r*deriv f r) (Icc 1 s) :=
    (hc.pow 2).add (((continuousOn_const.mul continuousOn_id).mul hc).mul hdc)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr ↦ hF r (uIcc_of_le hs ▸ hr)) (hFc.intervalIntegrable_of_Icc hs)
  have hI : ContinuousOn (fun r ↦ δ*((deriv f r)^2*r) + d^2/δ*(f r^2*r) +
      d*(f r^2+2*r*f r*deriv f r)) (Icc 1 s) :=
    (((hdc.pow 2).mul continuousOn_id).const_mul _).add (((hc.pow 2).mul continuousOn_id).const_mul _) |>.add
      (hFc.const_mul _)
  rw [← intervalIntegral.integral_const_mul]
  have hcc : ContinuousOn (fun r ↦ d*f r^2) (Icc 1 s) := (hc.pow 2).const_mul d
  refine (intervalIntegral.integral_mono_on (μ := volume) hs (hcc.intervalIntegrable_of_Icc hs)
    (hI.intervalIntegrable_of_Icc hs) (fun r hr ↦ ?_)).trans ?_
  · have H : 0 ≤ r*(δ*deriv f r+d*f r)^2/δ := by have := hr.1; positivity
    have He : r*(δ*deriv f r+d*f r)^2/δ =
        δ*((deriv f r)^2*r)+d^2/δ*(f r^2*r)+d*(2*r*f r*deriv f r) := by
      field_simp
      ring
    change d*f r^2 ≤ _
    linarith
  · have hA : ContinuousOn (fun r ↦ δ*((deriv f r)^2*r)) (Icc 1 s) := ((hdc.pow 2).mul continuousOn_id).const_mul _
    have hB : ContinuousOn (fun r ↦ d^2/δ*(f r^2*r)) (Icc 1 s) := ((hc.pow 2).mul continuousOn_id).const_mul _
    have hAB : ContinuousOn (fun r ↦ δ*((deriv f r)^2*r)+d^2/δ*(f r^2*r)) (Icc 1 s) := hA.add hB
    rw [intervalIntegral.integral_add (hAB.intervalIntegrable_of_Icc hs)
      ((hFc.const_mul _).intervalIntegrable_of_Icc hs),
      intervalIntegral.integral_add (hA.intervalIntegrable_of_Icc hs) (hB.intervalIntegrable_of_Icc hs)]
    simp only [intervalIntegral.integral_const_mul,H,F,one_mul]
    nlinarith [mul_nonneg hd (sq_nonneg (f 1))]

theorem potential_global {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ, ∀ R ≥ 2, ∀ c ≥ 0, ∀ η > 0, ∀ {z : ℝ² → ℂ}, ContDiff ℝ 1 z →
      c * ∫ y in shell 1 R, ‖planarQuotient w z y‖^2/‖y‖ ≤
        (η + C*c*R)*splitEnergy w R z + C*c^2/η*(∫ y in ball (0:ℝ²) R, ‖z y‖^2) +
          C*c/R * ∫ y in shell (R/2) R, (planarQuotient w z y).re^2 := by
  obtain ⟨b,hb,hbw,_⟩ := profile_lower hw
  let K := 4/b^2
  let L := 8*b⁻¹^2
  let D : ℝ := 16/3 + 4
  let J := 8*π/b^4
  let C := K+L+D+J
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := by dsimp [D]; norm_num
  refine ⟨C,fun R hR c hc η hη z hz ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  let f := zeroPhase w z
  let v := withoutZeroPhase w z
  let ψ := planarQuotient w z
  let ψ' := planarQuotient w v
  let S := shell 1 R
  let K₀ := closedBall (0:ℝ²) R \ ball 0 1
  let E := splitEnergy w R z
  let P := ∫ y in ball (0:ℝ²) R, ‖z y‖^2
  let Q := ∫ y in shell (R/2) R, (ψ y).re^2
  have hE : 0 ≤ E := splitEnergy_nonneg w z hR₀.le
  have hP : 0 ≤ P := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hQ : 0 ≤ Q := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hn (y : ℝ²) (hy : y ∈ K₀) : 1 ≤ ‖y‖ := le_of_not_gt (fun h ↦ hy.2 (by simpa [mem_ball,dist_zero_right] using h))
  have hsK : S ⊆ K₀ := sdiff_subset_sdiff_left ball_subset_closedBall
  have hψc : ContinuousOn ψ K₀ := fun y hy ↦ (quotient_smoothAt hw (norm_pos_iff.mp
    (zero_lt_one.trans_le (hn y hy))) hz.contDiffAt).continuousAt.continuousWithinAt
  have hfc : ContinuousOn (fun y : ℝ² ↦ f ‖y‖) K₀ := fun y hy ↦
    ((zeroPhase_smoothAt hw hz (zero_lt_one.trans_le (hn y hy))).continuousAt.comp
      continuous_norm.continuousAt).continuousWithinAt
  have hi : ContinuousOn (fun y : ℝ² ↦ ‖y‖⁻¹) K₀ := fun y hy ↦ continuous_norm.continuousWithinAt.inv₀
    (zero_lt_one.trans_le (hn y hy)).ne'
  let W := planarEnergyDensity w v
  have hWi := removed_energy_integrable hw hz hR₀.le
  have hWN : ∀ y, 0 ≤ W y := by intro y; unfold W planarEnergyDensity planarGradSq; positivity
  have hEW : (∫ y in S,W y) ≤ E :=
    (setIntegral_mono_set hWi (.of_forall hWN) (show S ⊆ ball 0 R from sdiff_subset).eventuallySubset).trans
      (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hR₀.le (fun _ hr ↦ mul_nonneg (sq_nonneg _) hr.1)))
  have hsplit : c*(∫ y in S, ‖ψ y‖^2/‖y‖) ≤
      2*c*(2*π)*(∫ r in (1:ℝ)..R, (f r)^2) + L*c*R*E := by
    have Hpoint (y : ℝ²) (hy : y ∈ S) :
        ‖ψ y‖^2/‖y‖ ≤ 2*((f ‖y‖)^2/‖y‖) + (L*R)*W y := by
      have hr := hn y (hsK hy)
      have hr₀ := zero_lt_one.trans_le hr
      have hRy := (mem_shell.mp hy).2.le
      have hW : b ≤ w ‖y‖ := hbw ‖y‖ hr
      have hψ := quotient_without hw z (norm_pos_iff.mp hr₀)
      have H := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((f ‖y‖ : ℝ) : ℂ) (ψ' y)) 2
      have hC : ‖ψ' y‖ ≤ b⁻¹*‖v y‖ := by
        change ‖planarQuotient w v y‖ ≤ _
        rw [planarQuotient,norm_div,norm_mul,Complex.norm_I,one_mul,← vortex_eq,hw.norm_vortex]
        exact (div_le_div_of_nonneg_left (norm_nonneg _) hb hW).trans_eq (by ring)
      have hp : ‖ψ y‖^2 ≤ 2*(f ‖y‖)^2 + 2*(b⁻¹)^2*‖v y‖^2 := by
        rw [← hψ,Complex.norm_real,Real.norm_eq_abs] at H
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hC 2
        rw [mul_pow] at hsq
        nlinarith [sq_nonneg (|f ‖y‖|-‖ψ' y‖),sq_abs (f ‖y‖)]
      have hratio : (1+‖y‖^2)/‖y‖ ≤ 2*R := (div_le_iff₀ hr₀).mpr (by
        nlinarith [mul_nonneg (norm_nonneg y) (sub_nonneg.mpr hRy),sq_nonneg (‖y‖-1)])
      have hWN : 0 ≤ W y := by dsimp [W,planarEnergyDensity,planarGradSq]; positivity
      have hmass : ‖v y‖^2/‖y‖ ≤ (2*R)*W y := by
        have hWV : ‖v y‖^2/(1+‖y‖^2) ≤ W y := by
          unfold W planarEnergyDensity planarGradSq
          exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
        calc
          _ = ((1+‖y‖^2)/‖y‖)*(‖v y‖^2/(1+‖y‖^2)) := by field_simp
          _ ≤ _ := mul_le_mul hratio hWV (by positivity) (by positivity)
      calc
        _ ≤ (2*(f ‖y‖)^2 + 2*b⁻¹^2*‖v y‖^2)/‖y‖ := div_le_div_of_nonneg_right hp hr₀.le
        _ = 2*((f ‖y‖)^2/‖y‖)+2*b⁻¹^2*(‖v y‖^2/‖y‖) := by ring
        _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2*b⁻¹^2 by positivity)).trans
          (show 2*b⁻¹^2*(2*R*W y) ≤ L*R*W y by
            dsimp [L]
            nlinarith [mul_nonneg (sq_nonneg b⁻¹) (mul_nonneg hR₀.le hWN)]))
    have hfR : ContinuousOn (fun r ↦ (f r)^2/r) (Icc 1 R) := fun r hr ↦
      ((zeroPhase_smoothAt hw hz (zero_lt_one.trans_le hr.1)).continuousAt.pow 2).continuousWithinAt.div
        continuousWithinAt_id (zero_lt_one.trans_le hr.1).ne'
    have Hfi : ContinuousOn (fun y ↦ 2*((f ‖y‖)^2/‖y‖)) K₀ := by
      simp only [div_eq_mul_inv]
      exact ((hfc.pow 2).mul hi).const_mul _
    have hfi := integrable_shell Hfi
    have hW' := (hWi.mono_set (show S ⊆ ball 0 R from sdiff_subset)).const_mul (L*R)
    have H := setIntegral_mono_on (integrable_shell ((hψc.norm.pow 2).div continuous_norm.continuousOn
      (fun y hy ↦ (zero_lt_one.trans_le (hn y hy)).ne'))) (hfi.add hW') (measurable_shell _ _) Hpoint
    change (∫ y in S, ‖ψ y‖^2/‖y‖) ≤ ∫ y in S, 2*((f ‖y‖)^2/‖y‖)+(L*R)*W y at H
    rw [integral_add hfi hW'] at H
    have Hf : (∫ y in S, 2*((f ‖y‖)^2/‖y‖)) = 2*(2*π)*∫ r in (1:ℝ)..R, (f r)^2 := by
      rw [integral_const_mul,radial_shell_integral zero_le_one hR₁ hfR]
      have h : (∫ r in (1:ℝ)..R, (f r)^2/r*r) = ∫ r in (1:ℝ)..R, (f r)^2 := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [uIcc_of_le hR₁] at hr
        exact div_mul_cancel₀ _ (zero_lt_one.trans_le hr.1).ne'
      rw [h]
      ring
    rw [Hf,integral_const_mul] at H
    exact (mul_le_mul_of_nonneg_left (H.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hEW (by positivity)))) hc).trans_eq (by ring)
  obtain ⟨s,hs,hS⟩ := choose_anchor hw hz hR
  have hs₁ : 1 ≤ s := by linarith [hs.1]
  let d := 2*c*(2*π)
  let δ := η*b^2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hfc' (r : ℝ) (hr : r ∈ Icc 1 R) : ContDiffAt ℝ 1 f r :=
    zeroPhase_smoothAt hw hz (zero_lt_one.trans_le hr.1)
  have hI : ContinuousOn (fun r ↦ (f r)^2) (Icc 1 R) :=
    fun r hr ↦ ((hfc' r hr).continuousAt.pow 2).continuousWithinAt
  have hsplitR : (∫ r in (1:ℝ)..R, (f r)^2) = (∫ r in (1:ℝ)..s, (f r)^2)+(∫ r in s..R, (f r)^2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hI.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs₁)
      ((hI.mono (Icc_subset_Icc_left hs₁)).intervalIntegrable_of_Icc hs.2)).symm
  have hgrad : δ*(∫ r in (1:ℝ)..s, (deriv f r)^2*r) ≤ η*E := by
    have hi : ContinuousOn (fun r ↦ (deriv f r)^2*r) (Icc 1 s) := fun r hr ↦
      (((hfc' r ⟨hr.1,hr.2.trans hs.2⟩).derivWithin (m := 0) (by simp)).continuousAt.pow 2
        |>.mul continuousAt_id).continuousWithinAt
    rw [← intervalIntegral.integral_const_mul]
    have hP := phaseMean_integrable hw hz hR₀
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀.le] at hP
    have hSS : Ioc (1:ℝ) s ⊆ Ioc (0:ℝ) R := fun r hr ↦ ⟨zero_lt_one.trans hr.1,hr.2.trans hs.2⟩
    rw [intervalIntegral.integral_of_le hs₁]
    have H := setIntegral_mono_on ((hi.const_mul δ).integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
      ((hP.mono_set hSS).const_mul η) measurableSet_Ioc fun r hr ↦ by
        unfold δ phaseMeanDensity
        have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hbw r hr.1.le) 2)
          (mul_nonneg (sq_nonneg (deriv f r)) (zero_lt_one.trans hr.1).le)
        have HH := mul_le_mul_of_nonneg_left H hη.le
        nlinarith
    refine H.trans ?_
    rw [integral_const_mul]
    have H' := setIntegral_mono_set hP ((ae_restrict_iff' measurableSet_Ioc).mpr
      (.of_forall fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1.le)) hSS.eventuallySubset
    rw [← intervalIntegral.integral_of_le hR₀.le] at H'
    exact mul_le_mul_of_nonneg_left (H'.trans (le_add_of_nonneg_right
      (integral_nonneg fun _ ↦ by unfold planarEnergyDensity planarGradSq; positivity))) hη.le
  have hmass : (2*π)*b^2*(∫ r in (1:ℝ)..s, (f r)^2*r) ≤ P := by
    have hwc := hw.continuousOn.mono (show Icc (1:ℝ) s ⊆ Ici 0 from fun _ hr ↦ zero_le_one.trans hr.1)
    have hcf := hI.mono (Icc_subset_Icc_right hs.2)
    have Hc : ContinuousOn (fun r ↦ b^2*((f r)^2*r)) (Icc 1 s) := (hcf.mul continuousOn_id).const_mul _
    have H := intervalIntegral.integral_mono_on (μ := volume) hs₁ (Hc.intervalIntegrable_of_Icc hs₁)
      ((((hwc.pow 2).mul hcf).mul continuousOn_id).intervalIntegrable_of_Icc hs₁) fun r hr ↦ by
      change b^2*(f r^2*r) ≤ w r^2*f r^2*r
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hbw r hr.1) 2)
        (mul_nonneg (sq_nonneg _) (zero_le_one.trans hr.1))).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at H
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left H Real.two_pi_pos.le).trans ((weighted_mean_mass hw hz one_pos hs₁).trans
      (setIntegral_mono_set (continuous_integrable_ball (hz.continuous.norm.pow 2) R)
        (.of_forall fun _ ↦ sq_nonneg _) (show shell 1 s ⊆ ball (0:ℝ²) R from fun _ hy ↦ ball_subset_ball hs.2 hy.1).eventuallySubset))
  have hdM : d^2/δ*(∫ r in (1:ℝ)..s, (f r)^2*r) ≤ (8*π/b^4)*c^2/η*P := by
    have HH := mul_le_mul_of_nonneg_left hmass (show 0 ≤ (8*π/b^4)*c^2/η by positivity)
    dsimp [d,δ]
    convert HH using 1
    field_simp
    ring
  have hsM : d*(s*(f s)^2) ≤ (16/3)*c/R*Q := by
    have H := mul_le_mul hs.2 hS (sq_nonneg _) hR₀.le
    have H' := mul_le_mul_of_nonneg_left H hd
    refine H'.trans_eq ?_
    dsimp [shellMass,d,Q]
    field_simp [Real.pi_pos.ne',hR₀.ne']
    ring
  have htM : d*(∫ r in s..R, (f r)^2) ≤ 4*c/R*Q := by
    have Hc : ContinuousOn (fun r ↦ (2/R)*((f r)^2*r)) (Icc s R) :=
      (((hI.mul continuousOn_id).const_mul (2/R)).mono (Icc_subset_Icc_left hs₁))
    have H := intervalIntegral.integral_mono_on (μ := volume) hs.2 ((hI.mono (Icc_subset_Icc_left hs₁)).intervalIntegrable_of_Icc hs.2)
      (Hc.intervalIntegrable_of_Icc hs.2)
      fun r hr ↦ by
        have h : 1 ≤ 2/R*r := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ hR₀).mpr (by linarith [hr.1,hs.1])
        exact (le_mul_of_one_le_left (sq_nonneg (f r)) h).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul] at H
    have H' : (∫ r in s..R, (f r)^2*r) ≤ ∫ r in R/2..R, (f r)^2*r := by
      rw [intervalIntegral.integral_of_le hs.2,intervalIntegral.integral_of_le (by linarith : R/2 ≤ R)]
      have Hi := ((hI.mul continuousOn_id).mono (Icc_subset_Icc_left (by linarith : 1 ≤ R/2))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith : R/2 ≤ R)
      exact setIntegral_mono_set Hi.1 ((ae_restrict_iff' measurableSet_Ioc).mpr
        (.of_forall fun r hr ↦ mul_nonneg (sq_nonneg _) (by linarith [hr.1])))
        (show Ioc s R ⊆ Ioc (R/2) R from fun r hr ↦ ⟨hs.1.trans_lt hr.1,hr.2⟩).eventuallySubset
    have H₂ := weighted_mean_le hw hz (show 0 < R/2 by positivity) (show R/2 ≤ R by linarith)
    refine (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left H' (by positivity))) hd).trans ?_
    dsimp [d,Q]
    have HH := mul_le_mul_of_nonneg_left H₂ (show 0 ≤ 4*c/R by positivity)
    convert HH using 1
    ring
  have HH := phase_trace_from_one hs₁ hd hδ (fun r hr ↦ hfc' r ⟨hr.1,hr.2.trans hs.2⟩)
  have Hsum : d*(∫ r in (1:ℝ)..R, (f r)^2) ≤ η*E + J*c^2/η*P + D*c/R*Q := by
    rw [hsplitR,mul_add]
    refine (add_le_add (HH.trans (add_le_add (add_le_add hgrad hdM) hsM)) htM).trans_eq ?_
    dsimp [D,J]
    ring
  refine hsplit.trans ?_
  change d*(∫ r in (1:ℝ)..R, (f r)^2) + L*c*R*E ≤ _
  refine (add_le_add Hsum le_rfl).trans ?_
  change _ ≤ (η+C*c*R)*E+C*c^2/η*P+C*c/R*Q
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hL' : L ≤ C := by dsimp [C]; linarith
  have hJ' : J ≤ C := by dsimp [C]; linarith
  have hD' : D ≤ C := by dsimp [C]; linarith
  calc
    _ = η*E+L*(c*R*E)+J*(c^2/η*P)+D*(c/R*Q) := by ring
    _ ≤ η*E+C*(c*R*E)+C*(c^2/η*P)+C*(c/R*Q) :=
      add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hL' (by positivity)))
        (mul_le_mul_of_nonneg_right hJ' (by positivity))) (mul_le_mul_of_nonneg_right hD' (by positivity))
    _ = _ := by ring

end GPFilament.DiscPhase
