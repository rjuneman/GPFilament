/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateIdentities
import GPFilament.Linear.LiftIdentitiesSlab
import GPFilament.Linear.MovingOperator
import GPFilament.Linear.Lift
import all GPFilament.Analysis.Sobolev
import all GPFilament.Analysis.SchrodingerCauchy

/-! # Slab regularity for the Jacobi source and the first material derivative -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftIdentities Moving Sobolev Schrodinger

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

theorem slab_const_mul {T : ℝ} (hT : 0 < T) (z : ℂ) {F : U}
    (hF : IsSlabSobolev T F) : IsSlabSobolev T (fun x t ↦ z * F x t) :=
  (slab_products hT (scale_bounded T z) hF hF).1

theorem movingDeriv_sobolev {T : ℝ} (hT : 0 < T) {V : U} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {h : U} (hh : IsSlabSobolev T h) :
    IsSlabSobolev T (movingDeriv T Y θ h) := by
  let A (c : ℝ) (x : ℝ³) (r : ℝ) :=
    movingOperator c (V · r) (Y · r) (θ · r) (h · r) x
  have ha (c : ℝ) : IsSlabSobolev T (A c) := operator_sobolev hT H hh
  have hd := slab_sub hT (ha 1) (ha 0)
  have hc := slab_const_mul hT (-Complex.I) hd
  refine SlabEq.sobolev ?_ (LiftIdentities.slab_add hT (time_sobolev hT hh) hc)
  intro x t ht
  change _ = time T h x t + -Complex.I * (A 1 x t - A 0 x t)
  unfold movingDeriv A
  rw [time_eq hT hh.1 ht]
  simp only [movingOperator,Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,zero_mul,add_zero]
  linear_combination (transport (Y · t) (θ · t) (h · t) x) * Complex.I_mul_I

theorem lift_slab {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    IsSlabSobolev B.T (fun x r ↦ B.lift r a x) :=
  (lift_smooth H.toIsMovingTube
    (show ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) from
      (ha.comp contDiff_fst).contDiffOn) (fun _ _ ↦ hp)).2.1

theorem timeLift_slab {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    IsSlabSobolev B.T (timeLift B a) :=
  movingDeriv_sobolev H.toIsMovingTube.positive.2.1 H.data (lift_slab H ha hp)

theorem jacobiSource_slab {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    IsSlabSobolev B.T (LiftStatic.jacobiSource B a) := by
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hA := operator_sobolev (c := B.c) hT Ht.data (lift_slab Ht ha hp)
  have hZ := slab_const_mul hT (Complex.I * (B.c : ℂ)) (timeLift_slab Ht ha hp)
  refine SlabEq.sobolev ?_ (slab_sub hT hA hZ)
  intro x r hr
  change _ = liftOperator B a x r - Complex.I * (B.c : ℂ) * timeLift B a x r
  exact eq_sub_of_add_eq (LiftStatic.lift_operator_eq (H r hr) ha hp x).symm

theorem movingDeriv_sum_mul {T : ℝ} (hT : 0 < T) {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    {h k : U} (hh : IsSlabSobolev T h) (hk : IsSlabSobolev T k)
    {z : ℂ} {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    movingDeriv T Y θ (fun x r ↦ h x r + z * k x r) x t =
      movingDeriv T Y θ h x t + z * movingDeriv T Y θ k x t := by
  have htime := (time_deriv hT hh.1 ht x).add ((time_deriv hT hk.1 ht x).const_mul z)
  have htime' : derivWithin (fun r ↦ h x r + z * k x r) (Icc 0 T) t =
      derivWithin (h x) (Icc 0 T) t + z * derivWithin (k x) (Icc 0 T) t := by
    change HasDerivWithinAt (fun r ↦ h x r + z * k x r) _ _ _ at htime
    simpa only [time_eq hT hh.1 ht,time_eq hT hk.1 ht] using
      htime.derivWithin (uniqueDiffOn_Icc hT t ht)
  have hs := ((slab_smooth_slice hT hh ht).1.differentiable (by simp) x).hasFDerivAt.add
    (((slab_smooth_slice hT hk ht).1.differentiable (by simp) x).hasFDerivAt.const_mul z)
  change HasFDerivAt (fun v ↦ h v t + z * k v t) _ _ at hs
  unfold movingDeriv transport
  rw [htime',hs.fderiv]
  simp only [FunLike.coe_add,Pi.add_apply,smul_apply,smul_eq_mul]
  ring

theorem movingDeriv_const_mul {T : ℝ} (hT : 0 < T) {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} {k : U} (hk : IsSlabSobolev T k)
    (z : ℂ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    movingDeriv T Y θ (fun x r ↦ z * k x r) x t = z * movingDeriv T Y θ k x t := by
  have hzero : IsSlabSobolev T (fun (_ : ℝ³) (_ : ℝ) ↦ (0 : ℂ)) :=
    SlabEq.sobolev (fun x r _ ↦ (zero_mul (k x r)).symm) (slab_const_mul hT 0 hk)
  have he := movingDeriv_sum_mul (Y := Y) (θ := θ) hT hzero hk (z := z) ht x
  have hzero' : movingDeriv T Y θ (fun (_ : ℝ³) (_ : ℝ) ↦ (0 : ℂ)) x t = 0 := by
    simp [movingDeriv,transport]
  simpa only [zero_add,hzero'] using he

theorem movingDeriv_liftOperator_eq {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (x : ℝ³) :
    movingDeriv B.T B.Y B.θ (liftOperator B a) x t =
      movingDeriv B.T B.Y B.θ (LiftStatic.jacobiSource B a) x t +
        Complex.I * (B.c : ℂ) * movingDeriv B.T B.Y B.θ (timeLift B a) x t := by
  have Ht := H t ht
  rw [movingDeriv_liftOperator H ha hp ht x]
  exact movingDeriv_sum_mul Ht.toIsMovingTube.positive.2.1
    (jacobiSource_slab H ht ha hp) (timeLift_slab Ht ha hp) ht x

end GPFilament.LiftRate

end
