/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseRadial
public import GPFilament.Linear.DiscPhaseEnergy

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.DiscPhase

open EuclideanSpace DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def shellMass (w : ℝ → ℝ) (R : ℝ) (z : ℝ² → ℂ) : ℝ :=
  R⁻¹^2 * ∫ y in shell (R/2) R, (planarQuotient w z y).re^2

theorem shellMass_nonneg (w : ℝ → ℝ) (R : ℝ) (z : ℝ² → ℂ) : 0 ≤ shellMass w R z :=
  mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ ↦ sq_nonneg _))

theorem zeroPhase_mean {w : ℝ → ℝ} (hw : IsVortexProfile w) (z : ℝ² → ℂ) {r : ℝ} (hr : 0 < r) :
    (2*π) * zeroPhase w z r = ∫ t in (0:ℝ)..2*π, (planarQuotient w z (polar r t)).re := by
  unfold zeroPhase
  simp_rw [inner_phase_slice hr,intervalIntegral.integral_const_mul,quotient_slice hw z hr]
  have H (t : ℝ) : (slice z (r,t) / (w r : ℂ)).re = (w r)⁻¹ * (slice z (r,t)).re := by
    simp only [Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_ofReal,mul_zero]
    field_simp [(hw.pos hr).ne']
    ring
  simp_rw [H,intervalIntegral.integral_const_mul]
  field_simp [(hw.pos hr).ne',Real.pi_pos.ne']

theorem zeroPhase_jensen {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {r : ℝ} (hr : 0 < r) :
    (2*π)*(zeroPhase w z r)^2 ≤ ∫ t in (0:ℝ)..2*π, (planarQuotient w z (polar r t)).re^2 := by
  let F (t : ℝ) := (planarQuotient w z (polar r t)).re
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro t
    have hn : polar r t ≠ 0 := norm_ne_zero_iff.mp ((norm_polar_of_pos hr t).trans_ne hr.ne')
    exact Complex.continuous_re.continuousAt.comp (((quotient_smoothAt hw hn hz.contDiffAt).continuousAt).comp
      (continuous_polar_angle r).continuousAt)
  let m := zeroPhase w z r
  have h₀ : 0 ≤ ∫ t in (0:ℝ)..2*π, (F t-m)^2 :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun _ _ ↦ sq_nonneg _)
  have he (t : ℝ) : (F t-m)^2 = F t^2 - 2*m*F t + m^2 := by ring
  simp_rw [he] at h₀
  have hc : Continuous (fun t ↦ F t^2-2*m*F t) := (hF.pow 2).sub (hF.const_mul _)
  have hc' : Continuous (fun t ↦ 2*m*F t) := hF.const_mul _
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
      intervalIntegrable_const] at h₀
  have hFs : Continuous (fun t ↦ F t^2) := hF.pow 2
  rw [intervalIntegral.integral_sub (hFs.intervalIntegrable _ _)
      (hc'.intervalIntegrable _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
      sub_zero,smul_eq_mul] at h₀
  have hM : (2*π)*m = ∫ t in (0:ℝ)..2*π, F t := zeroPhase_mean hw z hr
  rw [← hM] at h₀
  exact (show (2*π)*m^2 ≤ ∫ t in (0:ℝ)..2*π, F t^2 by linarith)

theorem weighted_mean_le {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {a R : ℝ} (ha : 0 < a) (hR : a ≤ R) :
    (2*π)*(∫ r in a..R, (zeroPhase w z r)^2 * r) ≤ ∫ y in shell a R, (planarQuotient w z y).re^2 := by
  let F (y : ℝ²) := (planarQuotient w z y).re^2
  have hf : ContinuousOn F (closedBall 0 R \ ball 0 a) := by
    intro y hy
    have h : a ≤ ‖y‖ := le_of_not_gt (fun h ↦ hy.2 (by simpa [mem_ball,dist_zero_right] using h))
    exact ((Complex.continuous_re.continuousAt.comp ((quotient_smoothAt hw
      (norm_pos_iff.mp (ha.trans_le h)) hz.contDiffAt).continuousAt)).pow 2).continuousWithinAt
  have hR': 0 < R := ha.trans_le hR
  change _ ≤ ∫ y in shell a R, F y
  rw [integral_shell ha.le hR (integrable_shell hf),← intervalIntegral.integral_const_mul]
  have hC : ContinuousOn (fun r ↦ r * ∫ t in (0:ℝ)..2*π, F (polar r t)) (Icc a R) := by
    have Hg : Continuous (fun p : ℝ × ℝ ↦ F (polar (max a p.1) p.2)) := by
      rw [continuous_iff_continuousAt]
      intro p
      have hn : polar (max a p.1) p.2 ≠ 0 :=
        norm_ne_zero_iff.mp ((norm_polar_of_pos (ha.trans_le (le_max_left ..)) _).trans_ne
          (ha.trans_le (le_max_left ..)).ne')
      have H : ContinuousAt F (polar (max a p.1) p.2) :=
        (Complex.continuous_re.continuousAt.comp (quotient_smoothAt hw hn hz.contDiffAt).continuousAt).pow 2
      have hh : Continuous (fun rt : ℝ × ℝ ↦ polar (max a rt.1) rt.2) :=
        continuous_polar.comp ((continuous_const.max continuous_fst).prodMk continuous_snd)
      exact H.comp (f := fun rt : ℝ × ℝ ↦ polar (max a rt.1) rt.2) (x := p) hh.continuousAt
    have H := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) (f := fun r t ↦ F (polar (max a r) t)) Hg 0 (2*π)
    refine (continuous_id.mul H).continuousOn.congr ?_
    intro r hr
    simp [max_eq_right hr.1]
  have hm : ContinuousOn (zeroPhase w z) (Icc a R) := fun r hr ↦
    (zeroPhase_smoothAt hw hz (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_mono_on hR (((hm.pow 2).mul continuousOn_id).const_mul _ |>.intervalIntegrable_of_Icc hR)
    (hC.intervalIntegrable_of_Icc hR) fun r hr ↦ by
      have H := mul_le_mul_of_nonneg_left (zeroPhase_jensen hw hz (ha.trans_le hr.1)) (ha.le.trans hr.1)
      linarith

theorem choose_anchor {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 2 ≤ R) :
    ∃ r ∈ Icc (R/2) R, (zeroPhase w z r)^2 ≤ (8/(3*(2*π))) * shellMass w R z := by
  have hR₀ : 0 < R := by linarith
  let f := zeroPhase w z
  have hP : (0:ℝ) < R/2 := by positivity
  have hle : R/2 ≤ R := by linarith
  have hC : ContinuousOn (fun r ↦ (f r)^2) (Icc (R/2) R) :=
    fun r hr ↦ ((zeroPhase_smoothAt hw hz (hP.trans_le hr.1)).continuousAt.pow 2).continuousWithinAt
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hle) hC
  refine ⟨s,hs,?_⟩
  have hBase : (∫ r in R/2..R, (f s)^2*r) = (f s)^2*(3*R^2/8) := by
    rw [intervalIntegral.integral_const_mul,integral_id]
    ring
  have H := intervalIntegral.integral_mono_on hle ((continuous_const.mul continuous_id).intervalIntegrable _ _)
    ((hC.mul continuousOn_id).intervalIntegrable_of_Icc (μ := volume) hle)
    (fun r hr ↦ mul_le_mul_of_nonneg_right (hm hr) (hP.le.trans hr.1))
  change (∫ r in R/2..R, (f s)^2*r) ≤ ∫ r in R/2..R, (f r)^2*r at H
  rw [hBase] at H
  have hh := (mul_le_mul_of_nonneg_left H Real.two_pi_pos.le).trans (weighted_mean_le hw hz hP hle)
  have hf : (f s)^2 ≤ (∫ y in shell (R/2) R, (planarQuotient w z y).re^2)/(2*π*(3*R^2/8)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hh]
  refine hf.trans_eq ?_
  unfold shellMass
  field_simp [Real.pi_pos.ne',hR₀.ne']

theorem zeroPhase_outer_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∀ R ≥ 2, ∀ {z : ℝ² → ℂ}, ContDiff ℝ 1 z → ∀ r ∈ Icc 1 R,
      |zeroPhase w z r| ≤ B * √(1+Real.log (R/r)) * √(splitEnergy w R z + shellMass w R z) := by
  obtain ⟨c,hc,hwc,_⟩ := profile_lower hw
  let A := 8/(3*(2*π))
  let D := 2*A+2*c⁻¹^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨√D,Real.sqrt_nonneg _,fun R hR z hz r hr ↦ ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr.1
  have hR₀ : 0 < R := by linarith
  obtain ⟨s,hs,hS⟩ := choose_anchor hw hz hR
  let f := zeroPhase w z
  let E := ∫ t in (0:ℝ)..R, phaseMeanDensity w z t
  let M := shellMass w R z
  let l := 1+Real.log (R/r)
  have hl : 1 ≤ l := by
    exact le_add_of_nonneg_right (Real.log_nonneg ((one_le_div hr₀).mpr hr.2))
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hR₀.le fun t ht ↦
    mul_nonneg (sq_nonneg _) ht.1
  have hM : 0 ≤ M := shellMass_nonneg w R z
  have hEd : E ≤ splitEnergy w R z := by
    unfold E splitEnergy phaseMeanDensity
    apply le_add_of_nonneg_right
    apply integral_nonneg
    intro x
    unfold planarEnergyDensity planarGradSq
    positivity
  have hd : |f r-f s|^2 ≤ E*(c⁻¹^2*l) := by
    rcases le_total r s with h|h
    · have H := radial_diff_outer hw hz hc hwc hr.1 h hs.2
      rw [abs_sub_comm] at H
      refine H.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hE)
      have := Real.log_le_log (div_pos (by linarith [hs.1]) hr₀) (div_le_div_of_nonneg_right hs.2 hr₀.le)
      dsimp [l]
      linarith
    · have hs₀ : 0 < s := by linarith [hs.1]
      have H := radial_diff_outer hw hz hc hwc (by linarith [hs.1]) h hr.2
      refine H.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hE)
      have hh : r / s ≤ 2 := (div_le_iff₀ hs₀).mpr (by linarith [hr.2,hs.1])
      exact (Real.log_le_log (div_pos hr₀ hs₀) hh).trans (Real.log_two_lt_d9.le.trans (by linarith))
  have hZ : (f r)^2 ≤ D*l*(splitEnergy w R z+M) := by
    have H₀ : (f r)^2 ≤ 2*(f s)^2 + 2*|f r-f s|^2 := by rw [sq_abs]; nlinarith [sq_nonneg (f r-2*f s)]
    refine H₀.trans ?_
    have hS' : (f s)^2 ≤ A*M := hS
    have hX : 0 ≤ splitEnergy w R z + M := add_nonneg (splitEnergy_nonneg w z hR₀.le) hM
    calc
      _ ≤ 2*(A*M)+2*(E*(c⁻¹^2*l)) := by gcongr
      _ ≤ 2*(A*(l*(splitEnergy w R z+M))) + 2*((splitEnergy w R z+M)*(c⁻¹^2*l)) := by
        gcongr
        · exact (le_add_of_nonneg_left (splitEnergy_nonneg w z hR₀.le)).trans
            (le_mul_of_one_le_left hX hl)
        · exact hEd.trans (le_add_of_nonneg_right hM)
      _ = _ := by dsimp [D]; ring
  change |f r| ≤ √D*√l*√(splitEnergy w R z+M)
  rw [← Real.sqrt_mul hD, ← Real.sqrt_mul (mul_nonneg hD (zero_le_one.trans hl))]
  apply Real.le_sqrt_of_sq_le
  rwa [sq_abs]

end GPFilament.DiscPhase
