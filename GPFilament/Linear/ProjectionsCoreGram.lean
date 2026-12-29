/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ProjectionsColumns
import GPFilament.Linear.ProjectionsSmooth
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalDisc
import GPFilament.Linear.LiftEnergyVortex
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Uniform invertibility and the derivative of the core matrix -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Function Matrix
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem weightedDisc_uniform_bound {χ : ℝ → ℝ} (hc : Continuous χ) {ρ M : ℝ}
    (hχ : ∀ r, ρ ≤ r → χ r = 0) (hρ : ρ ≤ M) :
    ∃ C ≥ 0, ∀ {R A : ℝ}, M ≤ R → ∀ {f : ℝ² → ℝ},
      (∀ y ∈ ball (0 : ℝ²) M, |f y| ≤ A) → |∫ y in ball 0 R, χ ‖y‖ * f y| ≤ C * A := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℝ²) M).exists_bound_of_continuousOn
    (hc.comp continuous_norm).continuousOn
  refine ⟨max C 0 * volume.real (ball (0 : ℝ²) M),mul_nonneg (le_max_right _ _) measureReal_nonneg,?_⟩
  intro R A hMR f h
  have he (r : ℝ) (hr : M ≤ r) :
      (∫ y in ball (0 : ℝ²) r, χ ‖y‖ * f y) = ∫ y, χ ‖y‖ * f y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [hχ ‖y‖ (hρ.trans (hr.trans (le_of_not_gt (fun h ↦ hy (mem_ball_zero_iff.mpr h))))),zero_mul]
  rw [he R hMR,← he M le_rfl]
  exact (norm_setIntegral_le_of_norm_le_const (f := fun y : ℝ² ↦ χ ‖y‖ * f y)
    (C := max C 0 * A) (show volume (ball (0 : ℝ²) M) < ⊤ from measure_ball_lt_top) fun y hy ↦ by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul ((hC y (ball_subset_closedBall hy)).trans (le_max_left _ _)) (h y hy)
      (abs_nonneg _) (le_max_right _ _)).trans_eq (by ring)

theorem coreGram_error_and_deriv {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hc : Continuous χ)
    {ρ : ℝ} (hχ : ∀ r, ρ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → K * B.ε * |Real.log B.ε| ≤ 1 →
      max 1 ρ ≤ 7 / 32 * B.R →
      coreColumnError B.ε * (max K 0 * (1 + Real.log (max 1 ρ)) ^ P + 1) ≤ 1 →
      ∀ i j s,
        |B.coreGram t w χ s i j - planarGram w χ i j| ≤ C * coreColumnError B.ε ∧
        |deriv (fun u ↦ B.coreGram t w χ u i j) s| ≤ C := by
  let M := max 1 ρ
  obtain ⟨C,hC,hI⟩ := weightedDisc_uniform_bound hc hχ (show ρ ≤ M from le_max_right _ _)
  obtain ⟨A,hA,hAw⟩ := coreColumn_error hw K P M (le_max_left _ _)
  obtain ⟨D,hD,hDw⟩ := coreColumn_deriv_bound hw K P
  obtain ⟨G,hG,hGw⟩ := LiftSize.lift_vortex_fderiv_le hw
  refine ⟨C * G * (A + D),by positivity,?_⟩
  intro B μ t H hd he he' hs hR hsmall i j s
  have hR₀ := LiftGeometry.radius_pos H.toIsMovingTube
  have hMR : M ≤ B.R := by linarith
  have hZ (y : ℝ²) : ‖planarTranslation w i y‖ ≤ G := by
    let e := EuclideanSpace.single i (1 : ℝ)
    have hh := (fderiv ℝ (GLSolvability.vortex w) y).le_opNorm e
    rw [show ‖e‖ = 1 by simp [e], mul_one] at hh
    exact hh.trans ((hGw y).trans (mul_le_of_le_one_right hG
      ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖))).2 (le_max_left _ _))))
  let k := B.lift t fun _ ↦ EuclideanSpace.single j 1
  have hk := LiftSize.lift_contDiff_slice H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2
    (contDiff_const (c := EuclideanSpace.single j (1 : ℝ))) (fun _ ↦ rfl)
  let F (z : ℝ²) := χ ‖z‖ * ⟪planarTranslation w i z,coreColumn B t w j s z⟫_ℝ
  let G₀ (z : ℝ²) := χ ‖z‖ * ⟪planarTranslation w i z,planarTranslation w j z⟫_ℝ
  have hi {u : ℝ² → ℝ} (hu : ContinuousOn u (closedBall 0 B.R)) :
      IntegrableOn u (ball (0 : ℝ²) B.R) :=
    (hu.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  obtain ⟨Z,hZc,hZe⟩ := Regional.extend_reduced H.toIsRateBackground.toIsStaticBackground hw he' hk
  have hF : IntegrableOn F (ball (0 : ℝ²) B.R) := by
    apply hi
    have hZs : Continuous (fun z : ℝ² ↦ Z (s,z)) := hZc.continuous.comp (continuous_const.prodMk continuous_id)
    refine ((hc.comp continuous_norm).mul ((planarTranslation_continuous hw i).inner
      hZs)).continuousOn.congr ?_
    intro z hz
    unfold F coreColumn
    change _ = χ ‖z‖ * ⟪planarTranslation w i z,Z (s,z)⟫_ℝ
    exact congrArg (fun v : ℂ ↦ χ ‖z‖ * ⟪planarTranslation w i z,v⟫_ℝ) (hZe s hz).symm
  have hG₀ : IntegrableOn G₀ (ball (0 : ℝ²) B.R) := hi
    ((hc.comp continuous_norm).mul ((planarTranslation_continuous hw i).inner
      (planarTranslation_continuous hw j))).continuousOn
  have heq : B.coreGram t w χ s i j - planarGram w χ i j =
      ∫ y in ball 0 B.R, χ ‖y‖ *
        ⟪planarTranslation w i y,coreColumn B t w j s y - planarTranslation w j y⟫_ℝ := by
    change (∫ y in ball 0 B.R, F y) - (∫ y, G₀ y) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : ℝ²) B.R)
      (f := G₀) (fun y hy ↦ by
        have h := le_of_not_gt (fun h ↦ hy (mem_ball_zero_iff.mpr h))
        simp [G₀,hχ ‖y‖ ((le_max_right 1 ρ).trans (hMR.trans h))]),
      ← integral_sub hF hG₀]
    apply setIntegral_congr_fun measurableSet_ball
    intro y _
    simp only [F,G₀,inner_sub_right,mul_sub]
  have hδ : 0 ≤ coreColumnError B.ε := by
    unfold coreColumnError
    positivity [H.scales.2.2.2.1]
  constructor
  · rw [heq]
    refine (hI hMR (A := G * (A * coreColumnError B.ε)) (fun y hy ↦ ?_)).trans ?_
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hZ y)
        (hAw H he hR hsmall j s y (mem_ball_zero_iff.mp hy).le) (norm_nonneg _) hG)
    · rw [show C * (G * (A * coreColumnError B.ε)) = C * G * A * coreColumnError B.ε by ring]
      gcongr
      exact le_add_of_nonneg_right hD
  · change |deriv (fun u ↦ B.coreMoment t w χ k i u) s| ≤ _
    rw [coreMoment_deriv H.toIsRateBackground.toIsStaticBackground hw he' hc hk]
    refine (hI hMR (A := G * D) (fun y hy ↦ ?_)).trans ?_
    · have hyy : y ∈ ball (0 : ℝ²) B.R := ball_subset_ball hMR hy
      rw [vortex_eq]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hZ y)
        (hDw H hd he hs j s y hyy) (norm_nonneg _) hG)
    · exact (le_of_eq (by ring : C * (G * D) = C * G * D)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (mul_nonneg hC hG))

theorem coreColumnError_tendsto : Tendsto coreColumnError (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp (p : ℝ) (h : 0 < p) : Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) :=
      hid.rpow_const (.inr h.le)
    rwa [Real.zero_rpow h.ne'] at hh
  have hl := (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).abs
  have hl' : Tendsto (fun ε : ℝ ↦ ε * |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
    simp only [Real.rpow_one,abs_zero] at hl
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [abs_mul,abs_of_pos (show 0 < ε from hε),mul_comm]
  unfold coreColumnError
  simpa only [mul_add,mul_one,add_zero] using
    (((hp (7 / 8) (by norm_num)).add (hid.add hl')).add (hp (15 / 8) (by norm_num)))

end GPFilament.Projections

end
