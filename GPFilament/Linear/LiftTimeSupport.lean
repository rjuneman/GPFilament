/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Lift
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.MovingOperator
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.ExteriorIntegral

/-! # Spatial support and tube integration for the material derivative of a lift -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace Interval

namespace GPFilament.LiftTime

open Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def materialLift (B : FilamentData) (a : ℝ → ℝ²) (t : ℝ) (x : ℝ³) : ℂ :=
  movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ a x) x t

theorem materialLift_smooth {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    ContDiff ℝ ∞ (materialLift B a t) := by
  let f (x : ℝ³) (τ : ℝ) := B.lift τ a x
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hf : IsSlabSobolev B.T f := (lift_smooth H.toIsMovingTube ha' (fun _ _ ↦ hp)).2.1
  have hy := Moving.smooth_velocity H.data ht
  have hθ := Moving.smooth_phase H.data ht
  have hfs := (Moving.slab_smooth_slice hT hf ht).1
  have hdiv : ContDiff ℝ ∞ (fieldDivergence (B.Y · t)) := by
    have hD (i : Fin 3) : ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (B.Y · t) x
        (EuclideanSpace.single i 1) i) :=
      (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).contDiff.comp
        ((hy.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
    change ContDiff ℝ ∞ (fun x ↦ ∑ i : Fin 3,
      fderiv ℝ (B.Y · t) x (EuclideanSpace.single i 1) i)
    simp only [Fin.sum_univ_three]
    exact ((hD 0).add (hD 1)).add (hD 2)
  have htime := (Moving.slab_smooth_slice hT (Moving.time_sobolev hT hf) ht).1
  have he : (fun x ↦ derivWithin (f x) (Icc 0 B.T) t) = (Moving.time B.T f · t) :=
    funext fun x ↦ (Moving.time_eq hT hf.1 ht x).symm
  unfold materialLift movingDeriv
  rw [show (fun x ↦ derivWithin (f x) (Icc 0 B.T) t + transport (B.Y · t) (B.θ · t) (f · t) x) =
    (fun x ↦ Moving.time B.T f x t + transport (B.Y · t) (B.θ · t) (f · t) x) from
      funext fun x ↦ congrArg (· + _) (congrFun he x)]
  unfold transport
  exact htime.add ((((hfs.fderiv_right (m := ∞) (by simp)).clm_apply hy).add
    ((Complex.ofRealCLM.contDiff.comp (hdiv.div_const 2)).mul hfs)).sub
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ)).mul hfs))

theorem materialLift_zero {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (hp : Periodic a B.L) {x : ℝ³} (hx : B.R ≤ B.dist t x) :
    materialLift B a t x = 0 := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hr : B.R / 4 < B.dist t x := by linarith
  have hS : Continuous (B.dist t) := Metric.continuous_infDist_pt _
  have hxsp : B.lift t a =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hS.continuousAt.eventually (Ioi_mem_nhds hr)] with z hz
    exact ((lift_tube H.toIsMovingTube ht hp).2 z (by
      change B.R / 4 < B.dist t z at hz
      linarith)).2
  have hxTime : (fun τ ↦ B.lift τ a x) =ᶠ[𝓝[Icc 0 B.T] t] fun _ ↦ 0 := by
    obtain ⟨r, hr₀, hrS⟩ : ∃ r > 0, ∀ τ ∈ Icc 0 B.T, |τ - t| < r →
        ∀ s ∈ Icc 0 B.L, ‖B.curve τ s - B.curve t s‖ < B.R / 4 := by
      have hcurve := (LiftGeometry.curve_smooth H.toIsMovingTube).continuousOn
      have hcont : ContinuousOn (uncurry fun (s τ : ℝ) ↦ B.curve τ s)
          (Icc 0 B.L ×ˢ Icc 0 B.T) := hcurve.mono (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
      have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
      obtain ⟨r, hr₀, hδ⟩ := Metric.uniformContinuousOn_iff.mp hu (B.R / 4) (by positivity)
      refine ⟨r, hr₀, fun τ hτ hn s hs ↦ ?_⟩
      simpa only [dist_eq_norm,uncurry_apply_pair] using hδ (x := (s,τ)) (y := (s,t)) (show (s,τ) ∈ Icc 0 B.L ×ˢ Icc 0 B.T from ⟨hs,hτ⟩)
        (show (s,t) ∈ Icc 0 B.L ×ˢ Icc 0 B.T from ⟨hs,ht⟩) (by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
          exact hn)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hr₀)] with τ hτ hnear
    refine ((lift_tube H.toIsMovingTube hτ hp).2 x ?_).2
    unfold FilamentData.dist
    apply (le_infDist (range_nonempty _)).mpr
    rintro z ⟨s,rfl⟩
    obtain ⟨s',hs',heq⟩ := (H.toIsMovingTube.tubes τ hτ).periodic.1.exists_mem_Ico₀ H.scales.1 s
    rw [heq]
    have h₁ := infDist_le_dist_of_mem (x := x) (y := B.curve t s') (mem_range_self s')
    have h₂ := dist_triangle x (B.curve τ s') (B.curve t s')
    have h₃ := hrS τ hτ (by simpa [Real.dist_eq] using hnear) s' (Ico_subset_Icc_self hs')
    rw [dist_eq_norm (B.curve τ s') (B.curve t s')] at h₂
    change B.dist t x ≤ _ at h₁
    linarith only [hx,h₁,h₂,h₃,hR]
  unfold materialLift movingDeriv transport
  rw [hxTime.derivWithin_eq (hxTime.self_of_nhdsWithin ht), hxsp.fderiv_eq]
  simp [hxsp.eq_of_nhds]

theorem materialLift_sobolev {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    IsSobolevSmooth (materialLift B a t) := by
  let Z := materialLift B a t
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hZ := materialLift_smooth H ha hp
  have hcurve := (LiftGeometry.curve_smooth H.toIsMovingTube).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun s : ℝ ↦ ⟨mem_univ s, ht⟩)
  obtain ⟨m,hm⟩ := (isCompact_Icc (a := 0) (b := B.L)).exists_bound_of_continuousOn
    hcurve.continuousOn
  let r := max m 0 + B.R
  have hzero (x : ℝ³) (hx : r ≤ ‖x‖) : Z x = 0 := by
    apply materialLift_zero H hp
    unfold FilamentData.dist
    apply (le_infDist (range_nonempty _)).mpr
    rintro z ⟨s,rfl⟩
    obtain ⟨u,hu,he⟩ := (H.toIsMovingTube.tubes t ht).periodic.1.exists_mem_Ico₀ H.scales.1 s
    rw [he,dist_eq_norm]
    have hn := norm_add_le (x - B.curve t u) (B.curve t u)
    rw [sub_add_cancel] at hn
    have hc := (hm u (Ico_subset_Icc_self hu)).trans (le_max_left m 0)
    change ‖B.curve t u‖ ≤ max m 0 at hc
    dsimp only [r] at hx
    linarith only [hn,hc,hx]
  have hslab : IsSlabSobolev B.T (fun x (_ : ℝ) ↦ Z x) :=
    LiftGeometry.compact_slab hT (hZ.comp contDiff_fst).contDiffOn (fun _ _ ↦ hzero)
  exact Moving.slab_smooth_slice hT hslab ht

theorem tube_integral {K B t} (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    {f : ℝ³ → ℝ} (hf : Continuous f) (hz : ∀ x, B.R ≤ B.dist t x → f x = 0) :
    (∫ x, f x) = B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R,
      B.area t s y * f (B.point t s y) := by
  have hρ := LiftGeometry.large_tube H ht
  have hR := LiftGeometry.radius_pos H
  let jac := tubeJacobian (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t)
  have hi : IntegrableOn (fun p ↦ jac p * f (B.point t p.1 p.2)) (Ico 0 B.L ×ˢ ball 0 B.R) :=
    (((tubeJacobian_continuous hρ.framed).mul
      (hf.comp (tubePoint_smooth hρ.framed).continuous)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  calc
    _ = ∫ x in {x | Exterior.axisDist (B.curve t) x < B.R}, f x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ hz x (le_of_not_gt hx))).symm
    _ = ∫ s in Ico 0 B.L, ∫ y in ball 0 B.R, jac (s,y) * f (B.point t s y) :=
      Exterior.integral_tube_nested hρ hR (by linarith) hi
    _ = _ := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le H.positive.1.le,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      unfold jac tubeJacobian FilamentData.area
      ring

end GPFilament.LiftTime

end
