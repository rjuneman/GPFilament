/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeightedDerivative
import GPFilament.Linear.LiftStaticRegularize
import GPFilament.Linear.LiftStaticPeriods
import GPFilament.Linear.LiftRateDirectionGeometry
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftChart
import GPFilament.Linear.LiftBackgroundVelocity

/-! # A smooth chart representative for the differentiated axial flux coefficient -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The extension of the inverse metric that agrees with it throughout the tube. -/
def smoothInverseMetric (B : FilamentData) (t : ℝ) (p : Q) : ℝ :=
  (Regional.lam B t * positiveFloor (1/2) (tubeMetric B t p))⁻¹

theorem smoothInverseMetric_eq {w K B t} (H : IsStaticBackground w K B t) {p : Q}
    (hp : ‖p.2‖ ≤ Regional.radius B) : smoothInverseMetric B t p = inverseMetric B t p := by
  unfold smoothInverseMetric inverseMetric
  have h : (1:ℝ)/2 ≤ tubeMetric B t p := (Exterior.tubeFactor_bounds H.tube p.1 hp).1
  rw [positiveFloor_eq (by norm_num) h]

theorem smoothInverseMetric_joint {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) :
    ContDiffOn ℝ ∞ (fun q : Q × ℝ ↦ smoothInverseMetric B q.2 q.1) (univ ×ˢ Icc 0 B.T) := by
  let S := (univ : Set Q) ×ˢ Icc 0 B.T
  have hmap : MapsTo (fun q : Q × ℝ ↦ (q.1.1,q.2)) S ((univ : Set ℝ) ×ˢ Icc 0 B.T) :=
    fun q hq ↦ ⟨mem_univ _,hq.2⟩
  have hκ := (tubeCurvature_smooth_joint H ht).comp (contDiff_fst.fst.prodMk contDiff_snd).contDiffOn hmap
  have hm : ContDiffOn ℝ ∞ (fun q : Q × ℝ ↦ tubeMetric B q.2 q.1) S :=
    contDiffOn_const.sub (hκ.inner ℝ contDiff_fst.snd.contDiffOn)
  have hLam : ContDiffOn ℝ ∞ (fun q : Q × ℝ ↦ Regional.lam B q.2) S :=
    ((liftSpeed_smooth H ht).comp contDiff_snd.contDiffOn
      (show MapsTo (fun q : Q × ℝ ↦ q.2) S (Icc 0 B.T) from fun q hq ↦ hq.2)).div_const _
  exact (hLam.mul ((positiveFloor_smooth (1/2)).comp_contDiffOn hm)).inv (fun q hq ↦
    mul_ne_zero (H q.2 hq.2).tube.framed.pos.ne' (positiveFloor_pos (by norm_num) _).ne')

/-- The second axial coefficient in Cartesian phase, extended smoothly in the chart. -/
def weakAxialPath (B : FilamentData) (i : Fin 2) (p : Q) (t : ℝ) : ℂ :=
  (smoothInverseMetric B t p : ℂ)*basisLift B t i p

/-- The weighted material derivative of the extended second axial coefficient. -/
def weakAxialField (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  let x := B.point t p.1 p.2
  derivWithin (weakAxialPath B i p) (Icc 0 B.T) t-
    (((fieldDivergence (B.Y · t) x/2:ℝ):ℂ)+Complex.I*(B.θ x t:ℂ))*weakAxialPath B i p t

theorem weakAxialPath_joint {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (i : Fin 2) :
    ContDiffOn ℝ ∞ (uncurry (weakAxialPath B i)) (univ ×ˢ Icc 0 B.T) := by
  let S := (univ : Set Q) ×ˢ Icc 0 B.T
  let X (q : Q × ℝ) := (B.point q.2 q.1.1 q.1.2,q.2)
  have Ht := H t ht
  have hX : ContDiffOn ℝ ∞ X S := (LiftGeometry.point_smooth Ht.toIsMovingTube).prodMk contDiff_snd.contDiffOn
  have hMap : MapsTo X S (univ ×ˢ Icc 0 B.T) := fun q hq ↦ ⟨mem_univ _,hq.2⟩
  have hF := (lift_slab Ht (a := fun _ ↦ e i) contDiff_const (fun _ ↦ rfl)).1
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (smoothInverseMetric_joint H ht)).mul (hF.comp hX hMap)

theorem weakAxialPath_support {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (i : Fin 2) (p : Q) (hp : B.R/2 ≤ ‖p.2‖) (hR : ‖p.2‖ < Regional.radius B) : weakAxialPath B i p t = 0 := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hx : 15/64*B.R ≤ B.dist t (B.point t p.1 p.2) := by
    rw [Regional.dist_point H.toIsRateBackground.toIsStaticBackground _ hR]
    linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hz : basisLift B t i p = 0 := ((lift_tube H.toIsMovingTube ht
    (a := fun _ ↦ e i) (fun _ ↦ rfl)).2 _ hx).2
  unfold weakAxialPath
  rw [hz,mul_zero]

theorem weakAxialPath_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : p.2 ∈ ball 0 B.R) (i : Fin 2) :
    weakAxialPath B i p t = pointPhase B p t*centeredAxialSecond B i p t := by
  have hR : ‖p.2‖ ≤ Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hp,LiftGeometry.radius_pos H.toIsMovingTube]
  unfold weakAxialPath centeredAxialSecond
  rw [smoothInverseMetric_eq H.toIsRateBackground.toIsStaticBackground hR,(centered_translation_eq H hp i).1]
  ring

end GPFilament.LiftRate

end
