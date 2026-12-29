/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalShell
import GPFilament.Linear.RegionalDiscCutoff

/-! # The potential bound on the normal discs, integrated along the curve -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff

namespace GPFilament.Regional

open DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem integrated_disc_potential {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {K : ℝ} {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      let z := B.reduced t w h
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (z s)) volume 0 B.L →
      IntervalIntegrable (fun s ↦ shellMass w B.R (z s)) volume 0 B.L →
      ∀ {c τ : ℝ}, 0 ≤ c → 0 < τ →
      c * (∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) B.R \ ball 0 1, ‖planarQuotient w (z s) y‖^2 / ‖y‖) ≤
        (τ + C*c*B.R) * (∫ s in (0:ℝ)..B.L, splitEnergy w B.R (z s)) +
          (C*c^2/τ) * (∫ s in (0:ℝ)..B.L, ∫ y in ball (0:ℝ²) B.R, ‖z s y‖^2) +
          C*c*B.R*(∫ s in (0:ℝ)..B.L, shellMass w B.R (z s)) := by
  obtain ⟨C,hC⟩ := disc_potential hw
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro K B t H he h hh z hEi hSi c τ hc hτ
  have hR := (scales H).2.2.2.1
  have hR₂ : 2 ≤ B.R := by linarith [(scales H).2.2.2.2.2,H.scales.2.2.2.2.2.1]
  have hL := H.scales.1.le
  let D := ball (0:ℝ²) B.R
  let A := D \ ball 0 1
  let P (s : ℝ) (y : ℝ²) := ‖planarQuotient w (z s) y‖^2/‖y‖
  let M (s : ℝ) := ∫ y in D, ‖z s y‖^2
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw he hh.1
  have hMZ (s : ℝ) : M s = ∫ y in D, ‖Z (s,y)‖^2 := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    exact congrArg (fun u : ℂ ↦ ‖u‖^2) (hZZ s (ball_subset_closedBall hy)).symm
  have hMi : IntervalIntegrable M volume 0 B.L := by
    rw [funext hMZ]
    exact (continuous_ballIntegral (hZ.continuous.norm.pow 2) _).intervalIntegrable _ _
  have hPi : IntervalIntegrable (fun s ↦ ∫ y in A, P s y) volume 0 B.L := by
    let W := Icc 0 B.L ×ˢ (closedBall (0:ℝ²) B.R \ ball 0 1)
    let G (p : ℝ × ℝ²) := ‖Z p/(Complex.I*GLSolvability.vortex w p.2)‖^2/‖p.2‖
    have hX (p : ℝ × ℝ²) (hp : p ∈ W) : p.2 ≠ 0 := fun h ↦ hp.2.2 (by simp [h])
    have hQ : ContinuousOn (fun p ↦ Z p/(Complex.I*GLSolvability.vortex w p.2)) W :=
      hZ.continuous.continuousOn.div
        ((continuous_const.mul (hw.toGL.contDiff_vortex.continuous.comp continuous_snd)).continuousOn)
          (fun p hp ↦ mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (hX p hp)))
    have hG : ContinuousOn G W := (hQ.norm.pow 2).div continuous_snd.norm.continuousOn
      (fun p hp ↦ norm_ne_zero_iff.mpr (hX p hp))
    have hU : uIoc 0 B.L ×ˢ A ⊆ W := by
      rw [uIoc_of_le hL]
      intro p hp
      exact ⟨Ioc_subset_Icc_self hp.1,ball_subset_closedBall hp.2.1,hp.2.2⟩
    have hi := (hG.integrableOn_compact (μ := volume) (isCompact_Icc.prod
      ((isCompact_closedBall _ _).diff isOpen_ball))).mono_set hU
    have hI := intervalIntegrable_nested (measurableSet_ball.diff measurableSet_ball) hi
    have hEq (s : ℝ) : (∫ y in A, G (s,y)) = ∫ y in A, P s y := by
      refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
      unfold G P planarQuotient
      have hh : Z (s,y) = z s y := hZZ s (ball_subset_closedBall hy.1)
      simp only [hh]
    change IntervalIntegrable (fun s ↦ ∫ y in A, G (s,y)) volume 0 B.L at hI
    simpa only [hEq] using hI
  have hV (s : ℝ) : c*(∫ y in A, P s y) ≤ (τ + max C 0*c*B.R)*splitEnergy w B.R (z s) +
      (max C 0*c^2/τ)*M s + (max C 0*c*B.R)*shellMass w B.R (z s) := by
    have hR' : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
    have hD : closedBall (0:ℝ²) B.R ⊆ ball 0 (radius B) :=
      fun y hy ↦ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hR')
    have hdiff := (contDiff_slice_reduced H hw he hh.1 s).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
    have h := hC B.R hR₂ c hc τ hτ isOpen_ball hD hdiff
    have hN := splitEnergy_nonneg w (z s) hR.le
    have hM := show 0 ≤ M s from integral_nonneg (fun _ ↦ sq_nonneg _)
    have hS := shellMass_nonneg w B.R (z s)
    have hC₀ := le_max_left C 0
    have hS' : C*c/B.R*(∫ y in D \ ball 0 (B.R/2), (planarQuotient w (z s) y).re^2) =
      C*c*B.R*shellMass w B.R (z s) := by
      unfold shellMass DiscPhase.shell
      field_simp [hR.ne']
      rfl
    rw [hS'] at h
    refine h.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀ hc) hR.le)) hN
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀ (sq_nonneg _)) hτ.le) hM
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₀ hc) hR.le) hS
  have h₁ := hEi.const_mul (τ + max C 0*c*B.R)
  have h₂ := hMi.const_mul (max C 0*c^2/τ)
  have h₃ := hSi.const_mul (max C 0*c*B.R)
  have hun := intervalIntegral.integral_mono_on hL (hPi.const_mul c) ((h₁.add h₂).add h₃) (fun s _ ↦ hV s)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (h₁.add h₂) h₃,
    intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hun
  exact hun

end GPFilament.Regional

end
