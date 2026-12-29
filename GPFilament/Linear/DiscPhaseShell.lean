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

def shell (a R : ℝ) : Set ℝ² := ball 0 R \ ball 0 a

theorem measurable_shell (a R : ℝ) : MeasurableSet (shell a R) :=
  isOpen_ball.measurableSet.diff isOpen_ball.measurableSet

theorem mem_shell {a R : ℝ} {y : ℝ²} : y ∈ shell a R ↔ a ≤ ‖y‖ ∧ ‖y‖ < R := by
  simp [shell,mem_ball,dist_zero_right,and_comm]

theorem integrable_shell {a R : ℝ} {f : ℝ² → ℝ}
    (hf : ContinuousOn f (closedBall 0 R \ ball 0 a)) : IntegrableOn f (shell a R) := by
  have H : IsCompact (closedBall (0:ℝ²) R \ ball 0 a) := (isCompact_closedBall _ _).diff isOpen_ball
  exact (hf.integrableOn_compact H).mono_set (sdiff_subset_sdiff_left ball_subset_closedBall)

theorem integral_shell {a R : ℝ} (ha : 0 ≤ a) (hR : a ≤ R)
    {f : ℝ² → ℝ} (hf : IntegrableOn f (shell a R)) :
    (∫ y in shell a R, f y) = ∫ r in a..R, r * ∫ t in (0:ℝ)..2*π, f (polar r t) := by
  let g := (ball (0:ℝ²) a)ᶜ.indicator f
  have hE : (ball (0:ℝ²) R).indicator g = (shell a R).indicator f := by
    funext y
    by_cases h : y ∈ ball (0:ℝ²) R <;> by_cases h' : y ∈ ball (0:ℝ²) a <;>
      simp [g,shell,h,h']
  have hig : IntegrableOn g (ball 0 R) :=
    (integrable_indicator_iff isOpen_ball.measurableSet).1
      (hE ▸ hf.integrable_indicator (measurable_shell a R))
  have hg : (∫ y in shell a R, f y) = ∫ y in ball 0 R, g y := by
    rw [← integral_indicator (measurable_shell a R),← hE,integral_indicator isOpen_ball.measurableSet]
  rw [hg,integral_ball (ha.trans hR) hig]
  rw [intervalIntegral.integral_of_le (ha.trans hR),intervalIntegral.integral_of_le hR]
  have H (r : ℝ) (hr : r ∈ Ioc (0:ℝ) R) :
      r * (∫ t in (0:ℝ)..2*π, g (polar r t)) =
        (Ici a).indicator (fun r ↦ r * (∫ t in (0:ℝ)..2*π, f (polar r t))) r := by
    have Hm (t : ℝ) : polar r t ∈ ball (0:ℝ²) a ↔ r < a := by
      rw [mem_ball,dist_zero_right,norm_polar_of_pos hr.1]
    by_cases h : a ≤ r
    · rw [indicator_of_mem h]
      congr 1
      apply intervalIntegral.integral_congr
      intro t _
      exact indicator_of_mem (show polar r t ∈ (ball (0:ℝ²) a)ᶜ from fun h' ↦ (not_lt_of_ge h) ((Hm t).mp h')) _
    · rw [indicator_of_notMem h]
      have h' : ∀ t, g (polar r t) = 0 := fun t ↦ indicator_of_notMem
        (show polar r t ∉ (ball (0:ℝ²) a)ᶜ from fun hh ↦ hh ((Hm t).mpr (lt_of_not_ge h))) _
      simp [h']
  rw [setIntegral_congr_fun measurableSet_Ioc H,integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici]
  by_cases ha' : a = 0
  · subst a
    rw [show Ici (0:ℝ) ∩ Ioc 0 R = Ioc 0 R from inter_eq_right.mpr (fun _ hx ↦ hx.1.le)]
  · have Hs : Ici a ∩ Ioc (0:ℝ) R = Icc a R := by
      ext x
      constructor
      · exact fun h ↦ ⟨h.1,h.2.2⟩
      · exact fun h ↦ ⟨h.1, (lt_of_le_of_ne ha (Ne.symm ha')).trans_le h.1,h.2⟩
    rw [Hs,integral_Icc_eq_integral_Ioc]

theorem radial_shell_integral {a R : ℝ} (ha : 0 ≤ a) (hR : a ≤ R)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a R)) :
    (∫ y in shell a R, f ‖y‖) = (2*π)*∫ r in a..R, f r*r := by
  have HC : ContinuousOn (fun y : ℝ² ↦ f ‖y‖) (closedBall 0 R \ ball 0 a) :=
    hf.comp continuous_norm.continuousOn (fun y hy ↦
      ⟨le_of_not_gt (fun h ↦ hy.2 (by simpa [mem_ball,dist_zero_right] using h)),
        by simpa [mem_closedBall,dist_zero_right] using hy.1⟩)
  rw [integral_shell ha hR (integrable_shell HC),← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hR] at hr
  simp only [norm_polar,abs_of_nonneg (ha.trans hr.1),intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem phaseMean_integrable {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {R : ℝ} (hR : 0 < R) : IntervalIntegrable (phaseMeanDensity w z) volume 0 R :=
  (mean_disc_identity hw hz hR ((series_form hw hz hR.le).1 0)).1

theorem amplitude_quotient {w : ℝ → ℝ} (hw : IsVortexProfile w) (z : ℝ² → ℂ) {y : ℝ²} (hy : y ≠ 0) :
    ⟪vortex w y, withoutZeroPhase w z y⟫_ℝ = -w ‖y‖^2 * (planarQuotient w z y).im := by
  obtain ⟨r,t,hr,rfl⟩ := exists_polar_of_ne_zero hy
  rw [norm_polar_of_pos hr,quotient_slice hw z hr]
  have h : ⟪vortex w (polar r t),withoutZeroPhase w z (polar r t)⟫_ℝ =
      ⟪vortex w (polar r t),z (polar r t)⟫_ℝ := by
    simp only [withoutZeroPhase,inner_sub_right,real_inner_smul_right,
      phaseField,vortex_eq,Complex.inner]
    have H : ((Complex.I * GLSolvability.vortex w (polar r t)) *
        starRingEnd ℂ (GLSolvability.vortex w (polar r t))).re = 0 := by
      rw [mul_assoc,Complex.mul_conj]
      simp [Complex.mul_re]
    rw [H,mul_zero,sub_zero]
  change ⟪vortex w (polar r t), withoutZeroPhase w z (polar r t)⟫_ℝ = _
  rw [h,inner_vortex_slice hr z t]
  simp only [Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_ofReal]
  field_simp [(hw.pos hr).ne']
  ring

end GPFilament.DiscPhase
