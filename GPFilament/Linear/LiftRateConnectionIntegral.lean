/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRatePairings
public import GPFilament.Linear.LiftRateConnection
import GPFilament.Linear.LiftTimeSupport
import GPFilament.Linear.LiftChart
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.RegionalGeometry
import all GPFilament.Wave.FamilyIntegral

/-! # The connection integral on a fixed parameter domain -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The tube density of the connection, with the factor `ε⁻¹` left outside the integral. -/
def connectionDensity (B : FilamentData) (a : ℝ → ℝ²) (t : ℝ) (p : Q) : ℝ :=
  let x := B.point t p.1 p.2
  B.area t p.1 p.2 * ⟪Complex.I * (B.c : ℂ) * timeLift B a x t,B.lift t a x⟫_ℝ

theorem connection_tube {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    connection B a t = B.ε⁻¹ * ∫ p in Ioc 0 B.L ×ˢ ball (0 : ℝ²) B.R, connectionDensity B a t p := by
  let f (x : ℝ³) := ⟪Complex.I * (B.c : ℂ) * timeLift B a x t,B.lift t a x⟫_ℝ
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hz := Moving.slab_smooth_slice hT (timeLift_slab H ha hp) ht
  have hh := Moving.slab_smooth_slice hT (lift_slab H ha hp) ht
  have hf : Continuous f := (continuous_const.mul hz.1.continuous).inner hh.1.continuous
  have hzero (x : ℝ³) (hx : B.R ≤ B.dist t x) : f x = 0 := by
    change ⟪Complex.I * (B.c : ℂ) * LiftTime.materialLift B a t x,B.lift t a x⟫_ℝ = 0
    rw [LiftTime.materialLift_zero H hp hx,mul_zero,inner_zero_left]
  have h := LiftTime.tube_integral H.toIsMovingTube ht hf hzero
  unfold connection
  rw [h,intervalIntegral.integral_of_le H.scales.1.le]
  congr 1
  have harea₀ := (LiftGeometry.area_smooth H.toIsMovingTube).continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn
    (fun p (_ : p ∈ (univ : Set Q)) ↦ ⟨mem_univ _,ht⟩)
  have hc : Continuous (connectionDensity B a t) :=
    (continuousOn_univ.mp harea₀).mul (hf.comp (Regional.point_smooth H.toIsStaticBackground).continuous)
  have hi : IntegrableOn (connectionDensity B a t) (Ioc 0 B.L ×ˢ ball (0 : ℝ²) B.R) volume :=
    (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
    (prod_mono Ioc_subset_Icc_self ball_subset_closedBall)
  have hh' := integral_prod (connectionDensity B a t) (μ := volume.restrict (Ioc 0 B.L))
    (ν := volume.restrict (ball (0 : ℝ²) B.R)) (by rwa [Measure.prod_restrict])
  rw [Measure.prod_restrict] at hh'
  exact hh'.symm

theorem connectionDensity_smooth {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    ContDiffOn ℝ ∞ (uncurry (connectionDensity B a)) (Icc 0 B.T ×ˢ (univ : Set Q)) := by
  let S := Icc 0 B.T ×ˢ (univ : Set Q)
  let A (p : ℝ × Q) := (p.2,p.1)
  have hc : ContDiff ℝ ∞ A := contDiff_snd.prodMk contDiff_fst
  have hm : MapsTo A S (univ ×ˢ Icc 0 B.T) := fun p hp ↦ ⟨mem_univ _,hp.1⟩
  have harea := (LiftGeometry.area_smooth H.toIsMovingTube).comp hc.contDiffOn hm
  let X (p : ℝ × Q) := (LiftGeometry.pt B (A p),p.1)
  have hX : ContDiffOn ℝ ∞ X S :=
    ((LiftGeometry.point_smooth H.toIsMovingTube).comp hc.contDiffOn hm).prodMk contDiffOn_fst
  have hXm : MapsTo X S (univ ×ˢ Icc 0 B.T) := fun p hp ↦ ⟨mem_univ _,hp.1⟩
  have hf := (timeLift_slab H ha hp).1.comp hX hXm
  have hg := (lift_slab H ha hp).1.comp hX hXm
  exact harea.mul ((contDiffOn_const.mul hf).inner ℝ hg)

theorem connection_deriv_tube {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    HasDerivWithinAt (connection B a)
      (B.ε⁻¹ * ∫ p in Ioc 0 B.L ×ˢ ball (0 : ℝ²) B.R,
        derivWithin (fun r ↦ connectionDensity B a r p) (Icc 0 B.T) t) (Icc 0 B.T) t := by
  let S := Icc 0 B.T
  let K := Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R
  let V := Ioc 0 B.L ×ˢ ball (0 : ℝ²) B.R
  let F := uncurry (connectionDensity B a)
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hS := uniqueDiffOn_Icc hT
  let D (p : ℝ × Q) : ℝ →L[ℝ] ℝ :=
    (fderivWithin ℝ F (S ×ˢ univ) p).comp (ContinuousLinearMap.inl ℝ ℝ Q)
  have hf := connectionDensity_smooth Ht ha hp
  have hD : ContinuousOn D (S ×ˢ univ) :=
    (continuous_id.clm_comp_const (ContinuousLinearMap.inl ℝ ℝ Q)).comp_continuousOn
      (hf.fderivWithin (hS.prod uniqueDiffOn_univ) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).continuousOn
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hV : V ⊆ K := prod_mono Ioc_subset_Icc_self ball_subset_closedBall
  have hsub : S ×ˢ K ⊆ S ×ˢ univ := prod_mono_right (subset_univ _)
  have hDer (r : ℝ) (hr : r ∈ S) (p : Q) :
      HasFDerivWithinAt (fun u ↦ F (u,p)) (D (r,p)) S r :=
    Wave.partial_hasFDeriv hf hr (mem_univ _)
  have h := (Wave.compact_integral_derivative (μ := volume) (convex_Icc 0 B.T) hK hV
    (hf.continuousOn.mono hsub) (hD.mono hsub) (fun r hr p _ ↦ hDer r hr p) ht).hasDerivWithinAt
  have hID : IntegrableOn (fun p ↦ D (t,p)) V :=
    (((hD.mono hsub).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun p hp ↦ ⟨ht,hp⟩)).integrableOn_compact hK).mono_set hV
  rw [ContinuousLinearMap.integral_apply hID] at h
  have he (p : Q) : derivWithin (fun r ↦ connectionDensity B a r p) S t = D (t,p) 1 :=
    (hDer t ht p).hasDerivWithinAt.derivWithin (hS t ht)
  change HasDerivWithinAt _ (B.ε⁻¹ * ∫ p in V, derivWithin (fun r ↦ connectionDensity B a r p) S t) S t
  simp_rw [he]
  refine (h.const_mul B.ε⁻¹).congr ?_ ?_
  · intro r hr
    exact connection_tube (H r hr) ha hp
  · exact connection_tube Ht ha hp

end GPFilament.LiftRate

end
