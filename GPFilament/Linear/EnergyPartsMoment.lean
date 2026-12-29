/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.EnergyPartsNorm
import GPFilament.Linear.RegionalMass
import GPFilament.Analysis.SobolevEmbedding

/-! # The fixed-core measurements are bounded by the mass -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament.EnergyParts

open Regional DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def momentCut (r : ℝ) : ℝ := max 0 (1-r)

theorem momentCut_continuous : Continuous momentCut :=
  continuous_const.max (continuous_const.sub continuous_id)

theorem momentCut_nonneg (r : ℝ) : 0 ≤ momentCut r := le_max_left _ _

theorem momentCut_zero {r : ℝ} (hr : 1 ≤ r) : momentCut r = 0 := max_eq_left (sub_nonpos.mpr hr)

private theorem cutoff_moment_sq {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ D : Fin 2 → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ {R : ℝ} {z : ℝ² → ℂ}, Continuous z → ∀ j,
      cutoffMoment w momentCut R z j ^ 2 ≤ D j * (∫ y in ball 0 R, ‖z y‖^2) := by
  let A (j : Fin 2) (y : ℝ²) := momentCut ‖y‖ * ‖fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1)‖
  let D (j : Fin 2) := ∫ y, A j y ^ 2
  have hc (j : Fin 2) : Continuous (A j) := (momentCut_continuous.comp continuous_norm).mul
    (((hw.toGL.contDiff_vortex.continuous_fderiv (by simp : (∞:ℕ∞ω) ≠ 0)).clm_apply continuous_const).norm)
  have hi (j : Fin 2) : Integrable (fun y ↦ A j y^2) := by
    apply ((hc j).pow 2).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ²) 1)
    intro y hy
    by_contra hn
    have H : 1 ≤ ‖y‖ := le_of_lt (by simpa only [mem_closedBall_zero_iff,not_le] using hn)
    exact hy (by simp [A,momentCut_zero H])
  refine ⟨D,fun j ↦ integral_nonneg (fun _ ↦ sq_nonneg _),?_⟩
  intro R z hz j
  let U := ball (0:ℝ²) R
  let p (y : ℝ²) := momentCut ‖y‖ * ⟪fderiv ℝ (GLSolvability.vortex w) y (EuclideanSpace.single j 1),z y⟫_ℝ
  have hp (y : ℝ²) : ‖p y‖ ≤ |A j y * ‖z y‖| := by
    rw [show ‖p y‖ = momentCut ‖y‖ * |⟪fderiv ℝ (GLSolvability.vortex w) y
        (EuclideanSpace.single j 1),z y⟫_ℝ| by simp [p,Real.norm_of_nonneg (momentCut_nonneg _)]]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (momentCut_nonneg _) (norm_nonneg _)) (norm_nonneg _))]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (momentCut_nonneg _)
  have hz₂ : IntegrableOn (fun y ↦ ‖z y‖^2) U :=
    ((hz.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hAi : IntegrableOn (fun y ↦ A j y^2) U := (hi j).integrableOn
  have hprod := SobolevEmbedding.integrable_mul_of_sq (μ := volume.restrict U)
    (hc j).aestronglyMeasurable hz.norm.aestronglyMeasurable hAi hz₂
  have hpc : Continuous p := (momentCut_continuous.comp continuous_norm).mul
    (((hw.toGL.contDiff_vortex.continuous_fderiv (by simp : (∞:ℕ∞ω) ≠ 0)).clm_apply continuous_const).inner hz)
  have hpi : IntegrableOn p U := hprod.norm.mono' hpc.aestronglyMeasurable (.of_forall fun y ↦ by
    simpa only [Real.norm_eq_abs] using hp y)
  have hcs := SobolevEmbedding.integral_mul_le_sqrt (μ := volume.restrict U)
    (hc j).aestronglyMeasurable hz.norm.aestronglyMeasurable hAi hz₂
  have hsmall : (∫ y in U, A j y^2) ≤ D j :=
    setIntegral_le_integral (hi j) (.of_forall fun _ ↦ sq_nonneg _)
  have he : |cutoffMoment w momentCut R z j| ≤ √(D j)*√(∫ y in U, ‖z y‖^2) := by
    change ‖∫ y in U, p y‖ ≤ _
    exact (norm_integral_le_integral_norm _).trans ((integral_mono hpi.norm
      (by simpa only [Real.norm_eq_abs] using hprod.norm) hp).trans
      (hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsmall) (Real.sqrt_nonneg _))))
  have H := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at H
  exact H

theorem core_moments_le_mass {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ P ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      B.ε⁻¹ * (∑ j, ∫ s in (0:ℝ)..B.L, B.coreMoment t w momentCut h j s ^ 2) ≤ P * mass h := by
  obtain ⟨D,hD,hbound⟩ := cutoff_moment_sq hw
  let Dsum := ∑ j, D j
  have hDsum : 0 ≤ Dsum := Finset.sum_nonneg fun j _ ↦ hD j
  refine ⟨8 * |K| * Dsum,by positivity,?_⟩
  intro B t H hε h hh
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw hε hh.1
  obtain ⟨hi,hM,_⟩ := disc_mass_bound H hw hε hh
  let M (s : ℝ) := ∫ y in ball (0:ℝ²) B.R, ‖B.reduced t w h s y‖^2
  have hme (j : Fin 2) (s : ℝ) :
      B.coreMoment t w momentCut h j s = cutoffMoment w momentCut B.R (fun y ↦ Z (s,y)) j := by
    unfold FilamentData.coreMoment cutoffMoment
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    have H := hZZ s (ball_subset_closedBall hy)
    change Z (s,y) = _ at H
    simp only [H]
  have hj (j : Fin 2) (s : ℝ) : B.coreMoment t w momentCut h j s ^ 2 ≤ D j * M s := by
    rw [hme]
    have hn := hbound (R := B.R) (z := fun y ↦ Z (s,y))
      (hZ.continuous.comp (continuous_const.prodMk continuous_id)) j
    have he : (∫ y in ball (0:ℝ²) B.R, ‖Z (s,y)‖^2) = M s := by
      exact setIntegral_congr_fun measurableSet_ball fun y hy ↦ by
        have hzy := hZZ s (ball_subset_closedBall hy)
        change Z (s,y) = _ at hzy
        change ‖Z (s,y)‖^2 = ‖B.reduced t w h s y‖^2
        rw [hzy]
    simpa only [he] using hn
  have hjI (j : Fin 2) : (∫ s in (0:ℝ)..B.L, B.coreMoment t w momentCut h j s^2) ≤ D j*(∫ s in (0:ℝ)..B.L, M s) := by
    have hcont : Continuous fun s ↦ B.coreMoment t w momentCut h j s := by
      simp_rw [hme]
      exact continuous_coreMoment hw momentCut_continuous hZ.continuous B.R j
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on H.scales.1.le ((hcont.pow 2).intervalIntegrable _ _)
      (hi.const_mul _) (fun s _ ↦ hj j s)
  have hK := (scales H).1
  have he := (scales H).2.1
  have hMn : 0 ≤ ∫ s in (0:ℝ)..B.L, M s :=
    intervalIntegral.integral_nonneg H.scales.1.le (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hscale : B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, M s) ≤ 8 * |K| * mass h := by
    have hspeed : 1 ≤ K*speed B.γ t := by
      simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hK).1 H.speed_mem.1
    calc
      _ = 1*(B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, M s)) := by rw [one_mul]
      _ ≤ (K*speed B.γ t)*(B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, M s)) :=
        mul_le_mul_of_nonneg_right hspeed (mul_nonneg (inv_nonneg.mpr he.le) hMn)
      _ = K*(lam B t*(∫ s in (0:ℝ)..B.L, M s)) := by dsimp [lam]; ring
      _ ≤ K*(8*mass h) := mul_le_mul_of_nonneg_left hM hK.le
      _ = _ := by rw [abs_of_pos hK]; ring
  calc
    _ ≤ B.ε⁻¹ * (∑ j, D j*(∫ s in (0:ℝ)..B.L, M s)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hjI j) (inv_nonneg.mpr he.le)
    _ = Dsum * (B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, M s)) := by rw [← Finset.sum_mul]; ring
    _ ≤ Dsum * (8 * |K| * mass h) := mul_le_mul_of_nonneg_left hscale hDsum
    _ = _ := by ring

end GPFilament.EnergyParts
