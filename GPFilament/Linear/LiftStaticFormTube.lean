/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticPairing
public import GPFilament.Linear.Moving
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.ExteriorIntegral
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalCoreEnergy

/-! # Changing variables in the form on the support of a lift -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Laplacian Topology

namespace GPFilament.LiftStatic

open Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem movingOperator_eq_zero_near {c : ℝ} {V h : ℝ³ → ℂ} {Y : ℝ³ → ℝ³}
    {θ : ℝ³ → ℝ} {x : ℝ³} (hh : h =ᶠ[𝓝 x] 0) :
    movingOperator c V Y θ h x = 0 := by
  have h₀ : h x = 0 := hh.eq_of_nhds
  have h₁ : fderiv ℝ h x = 0 := by
    have hh' : h =ᶠ[𝓝 x] fun _ : ℝ³ ↦ (0 : ℂ) := hh
    rw [hh'.fderiv_eq]
    exact fderiv_const_apply (0 : ℂ)
  have h₂ : Δ h x = 0 := by
    exact ((InnerProductSpace.laplacian_congr_nhds hh).eq_of_nhds).trans (congrFun
      (InnerProductSpace.laplacian_const (E := ℝ³) (c := (0 : ℂ))) x)
  unfold movingOperator transport
  simp [h₀,h₁,h₂]

theorem movingOperator_continuous {w K B t} (H : IsStaticBackground w K B t)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    Continuous (movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) h) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hv := (Regional.slice_smooth H).continuous
  have hy := Moving.smooth_velocity H.data ht
  have hθ := Moving.smooth_phase H.data ht
  have hd : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  have he : Continuous (fieldDivergence (B.Y · t)) := by
    unfold fieldDivergence
    exact continuous_finsetSum _ (fun i _ ↦
      (EuclideanSpace.proj i).continuous.comp
        ((hy.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hl : Continuous (Δ h) := by
    have H₀ : Δ h = fun x ↦ ∑ i : Fin 3,
        fderiv ℝ (fun z ↦ fderiv ℝ h z (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := funext (Moving.laplacian_eq_sum hh)
    rw [H₀]
    exact continuous_finsetSum _ (fun i _ ↦
      (((hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous_fderiv
        (by simp)).clm_apply continuous_const)
  unfold movingOperator transport
  fun_prop

theorem area_eq_scaled_jac {w K B t} (H : IsStaticBackground w K B t) (s : ℝ) (y : ℝ²) :
    B.area t s y = B.ε * Regional.jac B t (s,y) := by
  unfold FilamentData.area Regional.jac Exterior.tubeJacobian Regional.lam
  field_simp [H.scales.2.2.2.1.ne']

theorem form_lift_tube {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :
    movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) u =
      sourcePairing B t (fun s y ↦ (B.area t s y : ℂ) *
        movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) (B.point t s y)) u := by
  let f := B.lift t a
  let Op := movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) f
  let l (x : ℝ³) := ⟪Op x,u x⟫_ℝ
  let S := {x | axisDist (B.curve t) x < B.R}
  let A (p : ℝ × ℝ²) := Regional.jac B t p * l (B.point t p.1 p.2)
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hρ := LiftGeometry.large_tube H.toIsMovingTube ht
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hf := Moving.slab_smooth_slice hT
    (lift_smooth H.toIsMovingTube ha' (fun _ _ ↦ hp)).2.1 ht
  have heq : movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) f u = ∫ x, l x :=
    (movingForm_eq_operator hT H.data ht hf hu).2.2
  have hz (x : ℝ³) (hx : x ∉ S) : l x = 0 := by
    have hx' : B.R ≤ B.dist t x := le_of_not_gt hx
    have hxr : 15 / 64 * B.R < B.dist t x := by linarith
    have hcont : Continuous (B.dist t) := continuous_infDist_pt _
    have hn : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hxr] with z hz
      exact ((lift_tube H.toIsMovingTube ht hp).2 z hz.le).2
    exact (congrArg (fun v : ℂ ↦ ⟪v,u x⟫_ℝ) (movingOperator_eq_zero_near hn)).trans (inner_zero_left _)
  have hl : Continuous l := (movingOperator_continuous Hs hf.1).inner hu.1.continuous
  have hA : Continuous A :=
    (tubeJacobian_continuous H.tube.framed).mul (hl.comp (Regional.point_smooth Hs).continuous)
  have hi : IntegrableOn A (Ico 0 B.L ×ˢ ball 0 B.R) :=
    (hA.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  calc
    _ = ∫ x, l x := heq
    _ = ∫ x in S, l x := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ s in Ico 0 B.L, ∫ y in ball 0 B.R, A (s,y) :=
      integral_tube_nested H.tube hR (by rw [LiftGeometry.radius_eq]; linarith) hi
    _ = _ := by
      rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le H.scales.1.le]
      unfold sourcePairing
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      change (∫ y in ball 0 B.R, A (s,y)) =
        B.ε⁻¹ * (∫ y in ball 0 B.R, ⟪(B.area t s y : ℂ) * Op (B.point t s y),u (B.point t s y)⟫_ℝ)
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      change Regional.jac B t (s,y) * l (B.point t s y) =
        B.ε⁻¹ * ⟪(B.area t s y : ℂ) * Op (B.point t s y),u (B.point t s y)⟫_ℝ
      rw [← Complex.real_smul,real_inner_smul_left,area_eq_scaled_jac Hs]
      unfold l
      field_simp [H.scales.2.2.2.1.ne']

end GPFilament.LiftStatic

end
