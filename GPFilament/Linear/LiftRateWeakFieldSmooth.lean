/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakField
import GPFilament.Linear.LiftRateChartTime
import GPFilament.Linear.LiftStaticPeriods
import GPFilament.Linear.LiftBackgroundVelocity
import GPFilament.Linear.LiftMeasure

/-! # Smoothness, periodicity and support of the weak axial field -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem weakAxialPath_periodic {w K P B μ t} (H : IsLiftBackground w K P B μ t) (i : Fin 2) (y : ℝ²) :
    Periodic (fun s ↦ weakAxialPath B i (s,y) t) B.L := by
  have Hs := H.toIsRateBackground.toIsStaticBackground
  intro s
  unfold weakAxialPath smoothInverseMetric basisLift
  dsimp only
  have hM : tubeMetric B t (s+B.L,y) = tubeMetric B t (s,y) := tubeMetric_periodic Hs y s
  have hP : B.point t (s+B.L) y = B.point t s y := point_periodic Hs y s
  rw [hM,hP]

theorem weakAxialField_periodic {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (i : Fin 2) (y : ℝ²) :
    Periodic (fun s ↦ weakAxialField B t i (s,y)) B.L := by
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  intro s
  have he : EqOn (weakAxialPath B i (s+B.L,y)) (weakAxialPath B i (s,y)) (Icc 0 B.T) :=
    fun r hr ↦ weakAxialPath_periodic (H r hr) i y s
  unfold weakAxialField
  dsimp only
  have hP : B.point t (s+B.L) y = B.point t s y := point_periodic Hs y s
  rw [derivWithin_congr he (he ht),he ht,hP]

theorem fieldDivergence_slice_smooth {w K P B μ t} (H : IsLiftBackground w K P B μ t) :
    ContDiff ℝ ∞ (fieldDivergence (B.Y · t)) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hD : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (B.Y · t) x) :=
    (Moving.smooth_velocity H.data ht).fderiv_right (n := ∞) (by simp)
  have he : fieldDivergence (B.Y · t) = LiftBackground.traceMap ∘ (fun x ↦ fderiv ℝ (B.Y · t) x) := by
    funext x
    change fieldDivergence (B.Y · t) x = LiftBackground.traceMap (fderiv ℝ (B.Y · t) x)
    unfold fieldDivergence
    rw [LiftBackground.traceMap_eq]
  rw [he]
  exact LiftBackground.traceMap.contDiff.comp hD

theorem chart_time_smooth_slice {B : FilamentData} {t : ℝ} (hT : 0 < B.T) (ht : t ∈ Icc 0 B.T)
    {f : Q → ℝ → ℂ} (hf : ContDiffOn ℝ ∞ (uncurry f) ((univ : Set Q) ×ˢ Icc 0 B.T)) :
    ContDiff ℝ ∞ (fun p ↦ derivWithin (f p) (Icc 0 B.T) t) := by
  have hs := chart_time_smooth (D := (univ : Set Q)) (f := f) hT isOpen_univ hf
  have hmap : MapsTo (fun p : Q ↦ (p,t)) univ (univ ×ˢ Icc 0 B.T) := fun p _ ↦ ⟨mem_univ _,ht⟩
  exact contDiffOn_univ.mp (hs.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmap)

set_option maxHeartbeats 1500000 in
theorem weakAxialField_smooth {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (i : Fin 2) :
    ContDiff ℝ ∞ (weakAxialField B t i) := by
  let X := uncurry (B.point t)
  let Φ (p : Q) := (B.θ (X p) t : ℂ)
  let D (p : Q) := ((fieldDivergence (B.Y · t) (X p)/2:ℝ):ℂ)
  have Ht := H t ht
  have hp := Regional.point_smooth Ht.toIsRateBackground.toIsStaticBackground
  have hPath : ContDiffOn ℝ ∞ (uncurry (weakAxialPath B i)) ((univ : Set Q) ×ˢ Icc 0 B.T) := weakAxialPath_joint H ht i
  have hmap : MapsTo (fun p : Q ↦ (p,t)) univ (univ ×ˢ Icc 0 B.T) := fun p _ ↦ ⟨mem_univ _,ht⟩
  have hp₀ : ContDiff ℝ ∞ (fun p : Q ↦ (p,t)) := contDiff_id.prodMk contDiff_const
  have hf₀ : ContDiffOn ℝ ∞ ((uncurry (weakAxialPath B i)) ∘ (fun p : Q ↦ (p,t))) (univ : Set Q) :=
    hPath.comp hp₀.contDiffOn hmap
  have hf : ContDiff ℝ ∞ (fun p : Q ↦ weakAxialPath B i p t) := contDiffOn_univ.mp hf₀
  have hf₁ := chart_time_smooth_slice Ht.toIsMovingTube.positive.2.1 ht hPath
  have hΦ : ContDiff ℝ ∞ Φ := Complex.ofRealCLM.contDiff.comp ((Moving.smooth_phase Ht.data ht).comp hp)
  have hD : ContDiff ℝ ∞ D := Complex.ofRealCLM.contDiff.comp (((fieldDivergence_slice_smooth Ht).comp hp).div_const 2)
  change ContDiff ℝ ∞ (fun p ↦ derivWithin (weakAxialPath B i p) (Icc 0 B.T) t-(D p+Complex.I*Φ p)*weakAxialPath B i p t)
  exact hf₁.sub ((hD.add (contDiff_const.mul hΦ)).mul hf)

/-- The extension is needed only on the tube. A radial cutoff can give global compact transverse support. -/
def weakAxialSource (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  (matchingCutoff B.R p.2 : ℂ)*weakAxialField B t i p

theorem weakAxialSource_smooth {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (i : Fin 2) :
    ContDiff ℝ ∞ (weakAxialSource B t i) :=
  (Complex.ofRealCLM.contDiff.comp ((Matching.cutoff_smooth B.R).comp contDiff_snd)).mul (weakAxialField_smooth H ht i)

theorem weakAxialSource_periodic {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (i : Fin 2) (y : ℝ²) :
    Periodic (fun s ↦ weakAxialSource B t i (s,y)) B.L := by
  intro s
  change (matchingCutoff B.R y:ℂ)*weakAxialField B t i (s+B.L,y) = _
  have h : weakAxialField B t i (s+B.L,y) = weakAxialField B t i (s,y) := weakAxialField_periodic H ht i y s
  rw [h]
  rfl

theorem weakAxialSource_zero {w K P B μ t} (H : IsLiftBackground w K P B μ t) (i : Fin 2) (s : ℝ) (y : ℝ²)
    (hy : 15/16*B.R ≤ ‖y‖) : weakAxialSource B t i (s,y) = 0 := by
  unfold weakAxialSource
  change (matchingCutoff B.R y:ℂ)*_ = _
  rw [Matching.cutoff_zero (LiftGeometry.radius_pos H.toIsMovingTube) hy,Complex.ofReal_zero,zero_mul]

set_option maxHeartbeats 650000 in
theorem weakAxialSource_eq {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (i : Fin 2)
    {p : Q} (hp : p.2 ∈ ball 0 B.R)
    (hg : DifferentiableWithinAt ℝ (centeredAxialSecond B i p) (Icc 0 B.T) t) :
    weakAxialSource B t i p = chartWeightedRate B t p (centeredAxialSecond B i p) := by
  let S := Icc 0 B.T
  let x := B.point t p.1 p.2
  let f := centeredAxialSecond B i p
  let z := pointPhase B p
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hR : ‖p.2‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hp,LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hρ : p.2 ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr (by rwa [← Regional.radius])
  have hx : EqOn (weakAxialPath B i p) (fun r ↦ z r*f r) S := fun r hr ↦ weakAxialPath_eq (H r hr) hp i
  have hmap : MapsTo (fun r : ℝ ↦ (p,r)) S ((univ ×ˢ ball (0:ℝ²) (8*B.d/B.ε)) ×ˢ S) :=
    fun r hr ↦ ⟨⟨mem_univ _,hρ⟩,hr⟩
  have hΘ : DifferentiableWithinAt ℝ (B.Θ p.1 p.2) S t := by
    have hs : ContDiffOn ℝ ∞ (B.Θ p.1 p.2) S := Ht.tubeSmooth.1.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hmap
    exact (hs t ht).differentiableWithinAt (by simp)
  have hz : HasDerivWithinAt z (z t*(Complex.I*(B.θ x t:ℂ))) S t := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hΘ.hasDerivWithinAt).const_mul Complex.I
    have hθ := (Ht.material t ht p.1 p.2 hp).2
    rw [hθ]
    exact h.cexp
  have hD := ((hz.mul hg.hasDerivWithinAt).congr hx (hx ht)).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hW : weakAxialField B t i p = chartWeightedRate B t p f := by
    unfold weakAxialField chartWeightedRate
    rw [hD,hx ht]
    dsimp only [z,x]
    ring
  by_cases hy : ‖p.2‖ ≤ 7/8*B.R
  · unfold weakAxialSource
    rw [Matching.cutoff_one (LiftGeometry.radius_pos Ht.toIsMovingTube) hy,Complex.ofReal_one,one_mul,hW]
  have hg₀ : EqOn (weakAxialPath B i p) 0 S := fun r hr ↦
    weakAxialPath_support (H r hr) i p (by linarith [lt_of_not_ge hy,LiftGeometry.radius_pos Ht.toIsMovingTube]) hR
  have hW₀ : weakAxialField B t i p = 0 := by
    unfold weakAxialField
    rw [derivWithin_congr hg₀ (hg₀ ht),hg₀ ht]
    simp
  rw [← hW,hW₀]
  unfold weakAxialSource
  rw [hW₀,mul_zero]

end GPFilament.LiftRate

end
