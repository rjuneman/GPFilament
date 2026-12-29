/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateFrameSource
public import GPFilament.Linear.LiftRateArea
import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftMeasure

/-! # The volume-weighted material derivative of a centered source -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem pointPhase_norm (B : FilamentData) (p : Q) (t : ℝ) : ‖pointPhase B p t‖ = 1 := by
  rw [pointPhase,Complex.norm_exp]
  simp

theorem area_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    TimeBound (Icc 0 B.T) t (fun r ↦ B.area r s y) (2*K+6*K^2) := by
  have Ht := H t ht
  have hk := zero_le_one.trans (gram_background_K Ht)
  have hR : ‖y‖ ≤ Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hf := Exterior.tubeFactor_bounds Ht.tube s hR
  have hA₀ : 0 ≤ B.area t s y := mul_nonneg (gram_speed_pos Ht).le ((by norm_num : (0:ℝ) ≤ 1/2).trans hf.1)
  have hA₁ : B.area t s y ≤ 2*K := by
    change speed B.γ t*tubeMetric B t (s,y) ≤ _
    exact (mul_le_mul Ht.speed_mem.2 hf.2 ((by norm_num : (0:ℝ) ≤ 1/2).trans hf.1) hk).trans (by linarith)
  have hD := lift_divergence_le Ht (B.point t s y)
  refine ⟨?_,_,area_material_derivative H ht s hy,?_⟩
  · rw [Real.norm_of_nonneg hA₀]
    exact hA₁.trans (le_add_of_nonneg_right (by positivity))
  · rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hA₀]
    refine (mul_le_mul hD hA₁ hA₀ (by positivity)).trans ?_
    nlinarith only [hk]

set_option maxHeartbeats 850000 in
/-- The area-weighted derivative is a derivative of the centered weighted source minus half the divergence. -/
theorem weighted_movingDeriv_eq {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {f : ℝ³ → ℝ → ℂ} (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 B.T))
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) {g : ℝ → ℂ} {g₁ : ℂ}
    (hg : HasDerivWithinAt g g₁ (Icc 0 B.T) t)
    (he : ∀ r ∈ Icc 0 B.T, (B.area r s y : ℂ)*f (B.point r s y) r = pointPhase B (s,y) r*g r) :
    (B.area t s y : ℂ)*movingDeriv B.T B.Y B.θ f (B.point t s y) t =
      pointPhase B (s,y) t*(g₁-((fieldDivergence (B.Y · t) (B.point t s y)/2:ℝ):ℂ)*g t) := by
  let S := Icc 0 B.T
  let A (r : ℝ) := B.area r s y
  let u (r : ℝ) := f (B.point r s y) r
  let ds := fieldDivergence (B.Y · t) (B.point t s y)
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hA := area_material_derivative H ht s hy
  have hu : DifferentiableWithinAt ℝ u S t := by
    have hX := ((Ht.material t ht s y hy).1.prodMk (hasDerivWithinAt_id t S)).differentiableWithinAt
    have hmap : MapsTo (fun r ↦ (B.point r s y,r)) S (univ ×ˢ S) := fun r hr ↦ ⟨mem_univ _,hr⟩
    exact ((hf _ ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).comp t hX hmap
  have hp : y ∈ ball 0 (8*B.d/B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact ball_subset_ball (by linarith [LiftGeometry.radius_pos Ht.toIsMovingTube]) hy
  have hΘ : DifferentiableWithinAt ℝ (B.Θ s y) S t := by
    have hmap : MapsTo (fun r : ℝ ↦ ((s,y),r)) S ((univ ×ˢ ball (0:ℝ²) (8*B.d/B.ε)) ×ˢ S) :=
      fun r hr ↦ ⟨⟨mem_univ _,hp⟩,hr⟩
    have hs : ContDiffOn ℝ ∞ (B.Θ s y) S := Ht.tubeSmooth.1.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hmap
    exact (hs t ht).differentiableWithinAt (by simp)
  have hΘ' := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hΘ.hasDerivWithinAt).const_mul Complex.I
  have hPhase := (hΘ'.cexp.mul hg).congr (fun r hr ↦ he r hr) (he t ht)
  have h₀ := movingDeriv_tube Ht hf s hy
  have hcoupl := hPhase.derivWithin (uniqueDiffOn_Icc hT t ht)
  have hmul := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hA).mul hu.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)
  change derivWithin (fun r ↦ (A r:ℂ)*u r) S t = ((ds*A t:ℝ):ℂ)*u t+((A t:ℂ)*derivWithin u S t) at hmul
  change derivWithin (fun r ↦ (A r:ℂ)*u r) S t =
    pointPhase B (s,y) t*(Complex.I*((derivWithin (B.Θ s y) S t:ℝ):ℂ))*g t+
      pointPhase B (s,y) t*g₁ at hcoupl
  rw [hmul,← (Ht.material t ht s y hy).2] at hcoupl
  rw [h₀]
  change (A t:ℂ)*(derivWithin u S t+((ds/2:ℝ):ℂ)*u t-Complex.I*(B.θ (B.point t s y) t:ℂ)*u t) = _
  have hE := he t ht
  change (A t:ℂ)*u t = pointPhase B (s,y) t*g t at hE
  push_cast at hcoupl ⊢
  linear_combination hcoupl-(Complex.I*(B.θ (B.point t s y) t:ℂ))*hE-(ds:ℂ)/2*hE

end GPFilament.LiftRate

end
