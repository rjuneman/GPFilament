/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalCoreEnergy
import GPFilament.Linear.RegionalGeometry

/-! # Periodicity and locality for the two translation projections -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped InnerProductSpace

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem reduced_periodic {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (h : ℝ³ → ℂ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε)) :
    Periodic (fun s ↦ B.reduced t w h s y) B.L := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hv := H.phasePeriodic t ht y hy
  intro s
  have he := Exterior.tubePoint_periodic (LiftGeometry.large_tube H.toIsMovingTube ht) y s
  change B.point t (s + B.L) y = B.point t s y at he
  have hfield := (H.field (s + B.L) y hy).symm.trans ((congrArg (fun x ↦ B.V x t) he).trans (H.field s y hy))
  have hΘ : B.Θ (s + B.L) y t = B.Θ s y t := hv s
  rw [hΘ] at hfield
  have hvs := mul_left_cancel₀ (Complex.exp_ne_zero _) hfield
  unfold FilamentData.reduced
  dsimp only
  rw [hΘ,hvs,he]

theorem coreMoment_periodic {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (χ : ℝ → ℝ) (h : ℝ³ → ℂ) (j : Fin 2) :
    Periodic (fun s ↦ B.coreMoment t w χ h j s) B.L := by
  intro s
  unfold FilamentData.coreMoment cutoffMoment
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  have hy' : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by
      linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
  exact congrArg (fun z : ℂ ↦ χ ‖y‖ * ⟪fderiv ℝ (vortex w) y (EuclideanSpace.single j 1),z⟫_ℝ)
    (reduced_periodic H h hy' s)

theorem coreCoeff_periodic {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (χ : ℝ → ℝ) (h : ℝ³ → ℂ) : Periodic (B.coreCoeff t w χ h) B.L := by
  intro s
  have hG : B.coreGram t w χ (s + B.L) = B.coreGram t w χ s :=
    funext fun i ↦ funext fun j ↦ coreMoment_periodic H χ _ i s
  have hp : (fun i ↦ B.coreMoment t w χ h i (s + B.L)) =
      fun i ↦ B.coreMoment t w χ h i s :=
    funext fun i ↦ coreMoment_periodic H χ h i s
  unfold FilamentData.coreCoeff
  rw [hG,hp]

theorem farForm_sub_lift {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : Periodic a B.L) (h : ℝ³ → ℂ) :
    B.farForm t (fun x ↦ h x - B.lift t a x) = B.farForm t h := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hstat := H.toIsRateBackground.toIsStaticBackground
  rw [Regional.farForm_eq hstat,Regional.farForm_eq hstat]
  apply intervalIntegral.integral_congr
  intro s _
  apply setIntegral_congr_fun (Regional.measurable_annulus _ _)
  intro y hy
  have hdist : B.dist t (B.point t s y) = ‖y‖ := by
    exact Regional.dist_point hstat s
      ((show ‖y‖ < B.R from hy.2).trans (by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
  have hgt : 15 / 64 * B.R < B.dist t (B.point t s y) := by
    rw [hdist]
    linarith [hy.1, LiftGeometry.radius_pos H.toIsMovingTube]
  have hq : quotient (B.V · t) (fun x ↦ h x - B.lift t a x) =ᶠ[nhds (B.point t s y)]
      quotient (B.V · t) h := by
    filter_upwards [(isOpen_lt continuous_const (Metric.continuous_infDist_pt _)).mem_nhds hgt] with x hx
    simp [quotient, ((lift_tube H.toIsMovingTube ht ha).2 x hx.le).2]
  simp only [Regional.weightedLong,Regional.longGrad,Regional.ψ,Regional.V,hq.fderiv_eq]

end GPFilament.Projections

end
