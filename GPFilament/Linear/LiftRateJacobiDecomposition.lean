/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateJacobiResidualPairings
public import GPFilament.Linear.LiftRateSlab
public import GPFilament.Linear.LiftStaticPairing
import all GPFilament.Analysis.Sobolev
import GPFilament.Linear.LiftRateSupport
import GPFilament.Linear.LiftStaticFormTube
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftTimeSupport
import GPFilament.Linear.SymplecticDerivBounds

/-! # Removing the residual from the remaining Jacobi pairings -/

@[expose] public noncomputable section

open Set Function MeasureTheory Filter
open scoped ContDiff Laplacian InnerProductSpace Topology

namespace GPFilament.LiftRate

open Moving Sobolev LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The spatial and frame commutators in the source of the unadjusted lift. -/
def jacobiComm (B : FilamentData) (a : ℝ → ℝ²) (x : ℝ³) (t : ℝ) : ℂ :=
  LiftStatic.jacobiSource B a x t - residualSource B a x t

theorem jacobiComm_formula (B : FilamentData) (a : ℝ → ℝ²) (x : ℝ³) (t : ℝ) :
    let ξ (z : ℝ³) (r : ℝ) := B.normalField r a z
    let e := fun i : Fin 3 ↦ (EuclideanSpace.single i (1:ℝ) : ℝ³)
    jacobiComm B a x t = -(Complex.I*(B.c:ℂ)*fderiv ℝ (B.V · t) x (derivWithin (ξ x) (Icc 0 B.T) t)
      + fderiv ℝ (B.V · t) x ((Δ (ξ · t)) x) + 2*(∑ i : Fin 3,
        fderiv ℝ (fun z ↦ fderiv ℝ (B.V · t) z) x (e i) (fderiv ℝ (ξ · t) x (e i)))) := by
  unfold jacobiComm LiftStatic.jacobiSource residualSource
  dsimp only
  ring

theorem jacobiComm_slab {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    IsSlabSobolev B.T (jacobiComm B a) := by
  have Ht := H t ht
  exact slab_sub Ht.toIsMovingTube.positive.2.1 (jacobiSource_slab H ht ha hp) (residualSource_slab Ht ha hp)

theorem jacobiSource_eq_comm_add (B : FilamentData) (a : ℝ → ℝ²) (x : ℝ³) (t : ℝ) :
    LiftStatic.jacobiSource B a x t = jacobiComm B a x t + residualSource B a x t :=
  (sub_add_cancel _ _).symm

theorem movingDeriv_jacobiSource_eq_comm_add {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) (x : ℝ³) :
    movingDeriv B.T B.Y B.θ (LiftStatic.jacobiSource B a) x t =
      movingDeriv B.T B.Y B.θ (jacobiComm B a) x t + movingDeriv B.T B.Y B.θ (residualSource B a) x t := by
  have Ht := H t ht
  have h := movingDeriv_sum_mul (Y := B.Y) (θ := B.θ) Ht.toIsMovingTube.positive.2.1
    (jacobiComm_slab H ht ha hp) (residualSource_slab Ht ha hp) (z := 1) ht x
  simp only [one_mul] at h
  have he : LiftStatic.jacobiSource B a = fun x t ↦ jacobiComm B a x t + residualSource B a x t :=
    funext fun x ↦ funext fun t ↦ jacobiSource_eq_comm_add B a x t
  rw [← he] at h
  exact h

/-- Distribute both Jacobi pairings across the commutator and residual. -/
theorem jacobi_pairings_eq_comm_add {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :
    let J := LiftStatic.jacobiSource B a
    let S := jacobiComm B a
    let R := residualSource B a
    let DJ := fun x ↦ movingDeriv B.T B.Y B.θ J x t
    let DS := fun x ↦ movingDeriv B.T B.Y B.θ S x t
    let DR := fun x ↦ movingDeriv B.T B.Y B.θ R x t
    (∫ x, ⟪DJ x,u x⟫_ℝ) = (∫ x, ⟪DS x,u x⟫_ℝ)+(∫ x, ⟪DR x,u x⟫_ℝ) ∧
      (∫ x, ⟪J x t,u x⟫_ℝ) = (∫ x, ⟪S x t,u x⟫_ℝ)+(∫ x, ⟪R x t,u x⟫_ℝ) := by
  intro J S R DJ DS DR
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hS := jacobiComm_slab H ht ha hp
  have hR := residualSource_slab Ht ha hp
  have hS₂ := l2 (slab_smooth_slice hT hS ht)
  have hR₂ := l2 (slab_smooth_slice hT hR ht)
  have hDS₂ := l2 (slab_smooth_slice hT (movingDeriv_sobolev hT Ht.data hS) ht)
  have hDR₂ := l2 (slab_smooth_slice hT (movingDeriv_sobolev hT Ht.data hR) ht)
  have hDJ (x : ℝ³) : DJ x = DS x+DR x := movingDeriv_jacobiSource_eq_comm_add H ht ha hp x
  have hJ (x : ℝ³) : J x t = S x t+R x t := jacobiSource_eq_comm_add B a x t
  constructor
  · simp_rw [hDJ,inner_add_left]
    exact integral_add (l1_inner hDS₂ (l2 hu)) (l1_inner hDR₂ (l2 hu))
  · simp_rw [hJ,inner_add_left]
    exact integral_add (l1_inner hS₂ (l2 hu)) (l1_inner hR₂ (l2 hu))

theorem jacobiComm_zero_of_dist {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) {x : ℝ³}
    (hx : B.R/2 ≤ B.dist t x) : jacobiComm B a x t = 0 := by
  have Ht := H t ht
  have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
  have hdist : Continuous (B.dist t) := Metric.continuous_infDist_pt _
  have hx' : 15/64*B.R < B.dist t x := by linarith
  have hz (r : ℝ) (hr : r ∈ Icc 0 B.T) (z : ℝ³) (hz : 15/64*B.R ≤ B.dist r z) :
      B.lift r a z = 0 := ((lift_tube (H r hr).toIsMovingTube hr hp).2 z hz).2
  have hNear : B.lift t a =ᶠ[𝓝 x] 0 := by
    filter_upwards [hdist.continuousAt.eventually (Ioi_mem_nhds hx')] with z hz'
    exact hz t ht z hz'.le
  have he := LiftStatic.lift_operator_eq Ht ha hp x
  rw [LiftStatic.movingOperator_eq_zero_near hNear,movingDeriv_zero_of_dist Ht.toIsMovingTube ht hz hx',
    mul_zero,add_zero] at he
  unfold jacobiComm
  rw [← he,residualSource_zero Ht ht hp hx'.le,sub_zero]

/-- Convert either pairing of the differentiated commutator to the chart with its volume weight. -/
theorem jacobiComm_rate_pairing_eq {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {u : ℝ³ → ℂ} (hu : Continuous u) :
    let F (x : ℝ³) := movingDeriv B.T B.Y B.θ (jacobiComm B a) x t
    let G (s : ℝ) (y : ℝ²) := (B.area t s y : ℂ)*F (B.point t s y)
    (∫ x, ⟪F x,u x⟫_ℝ) = sourcePairing B t G u := by
  intro F G
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
  have hF : Continuous F :=
    (slab_smooth_slice hT (movingDeriv_sobolev hT Ht.data (jacobiComm_slab H ht ha hp)) ht).1.continuous
  have hZ (x : ℝ³) (hx : B.R ≤ B.dist t x) : ⟪F x,u x⟫_ℝ = 0 := by
    have h := movingDeriv_zero_of_dist Ht.toIsMovingTube ht
      (r := B.R/2) (fun r hr z hz ↦ jacobiComm_zero_of_dist H hr ha hp hz) (x := x) (by linarith)
    change F x = 0 at h
    rw [h,inner_zero_left]
  rw [LiftTime.tube_integral Ht.toIsMovingTube ht (hF.inner hu) hZ]
  unfold sourcePairing
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  dsimp only [G]
  rw [← Complex.real_smul,real_inner_smul_left]

end GPFilament.LiftRate

end
