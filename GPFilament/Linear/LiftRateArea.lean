/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftBackgroundStrain
import GPFilament.Linear.LiftBackgroundDirections
import GPFilament.Linear.LiftBackgroundScalar
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftChart
import GPFilament.Approximation.ModulationTime
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # The tube area and the divergence in the material lift -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem material_normal_derivative {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) (u : ℝ²) :
    fderiv ℝ (B.Y · t) (B.point t s y) (B.normalVector t u s) =
      u 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t +
      u 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hY := Moving.smooth_velocity H.data ht
  rw [LiftBackground.deriv_normal H.toIsMovingTube ht (hY.differentiable (by simp) _) u]
  let a := B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t
  let L : ℝ² →L[ℝ] ℝ³ :=
    (EuclideanSpace.proj 0).smulRight (derivWithin (B.e₁ s) (Icc 0 B.T) t) +
    (EuclideanSpace.proj 1).smulRight (derivWithin (B.e₂ s) (Icc 0 B.T) t)
  have he : (fun z ↦ B.Y (B.point t s z) t) =ᶠ[𝓝 y] fun z ↦ a + L z := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    rw [LiftStatic.material_velocity H s hz]
    exact add_assoc a _ _
  rw [he.fderiv_eq,(L.hasFDerivAt.const_add _).fderiv]
  rfl

set_option maxHeartbeats 1000000 in
theorem material_axis_derivative {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    HasDerivWithinAt (fun r ↦ deriv (fun v ↦ B.point r v y) s)
      (fderiv ℝ (B.Y · t) (B.point t s y) (deriv (fun v ↦ B.point t v y) s)) (Icc 0 B.T) t := by
  let X (s r : ℝ) := B.point r s y
  let S := Icc 0 B.T
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hX : ContDiffOn ℝ ∞ (uncurry X) (univ ×ˢ S) :=
    (LiftGeometry.point_smooth H.toIsMovingTube).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨mem_univ _,hp.2⟩)
  have hxs := ModulationTime.space_slice hX ht
  have hxt := ModulationTime.time_slice (f := fun u r ↦ deriv (X · r) u) (PhaseKernel.spatial_deriv_smooth (uniqueDiffOn_Icc hT) hX) s
  have hd := ((hxt t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hV : (fun u ↦ derivWithin (X u) S t) = fun u ↦ B.Y (X u t) t :=
    funext fun u ↦ (H.material t ht u y hy).1.derivWithin (uniqueDiffOn_Icc hT t ht)
  have hyx := ((Moving.smooth_velocity H.data ht).differentiable (by simp) (X s t)).hasFDerivAt.comp_hasDerivAt
    s ((hxs.differentiable (by simp) s).hasDerivAt)
  have he := LiftBackground.time_space_comm hT hX (s := s) ht
  change HasDerivAt (fun u ↦ B.Y (X u t) t) _ _ at hyx
  rw [hV,hyx.deriv] at he
  rw [← he] at hd
  exact hd

theorem area_eq_axis_inner {K B} (H : IsMovingTube K B) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) (y : ℝ²) :
    B.area t s y = B.ε * ⟪deriv (fun v ↦ B.point t v y) s,B.tangent t s⟫_ℝ := by
  have hf := (H.tubes t ht).framed
  have hd := (hf.hasFDerivAt_tubePoint s y).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
  change HasDerivAt (fun v ↦ B.point t v y) _ s at hd
  rw [hd.deriv]
  simp only [tubeLinear_apply,one_smul,PiLp.zero_apply,zero_smul,add_zero]
  rw [hf.tubeVelocity]
  have hTan : ‖B.tangent t s‖ = 1 := hf.norm_tangent s
  have h₁ : ⟪B.e₁ s t,B.tangent t s⟫_ℝ = 0 := (real_inner_comm _ _).trans (hf.inner_tangent_fst s)
  have h₂ : ⟪B.e₂ s t,B.tangent t s⟫_ℝ = 0 := (real_inner_comm _ _).trans (hf.inner_tangent_snd s)
  change _ = B.ε * ⟪_ • B.tangent t s + _ • B.e₁ s t + _ • B.e₂ s t,B.tangent t s⟫_ℝ
  simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hTan,h₁,h₂,
    one_pow,mul_one,mul_zero,add_zero,FilamentData.area]
  field_simp [H.positive.2.2.1.ne']

set_option maxHeartbeats 800000 in
/-- The tube area evolves by the trace of the actual material velocity. -/
theorem area_material_derivative {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    HasDerivWithinAt (fun r ↦ B.area r s y)
      (fieldDivergence (B.Y · t) (B.point t s y) * B.area t s y) (Icc 0 B.T) t := by
  have Ht := H t ht
  let S := Icc 0 B.T
  let T (r : ℝ) := B.tangent r s
  let G (r : ℝ) := deriv (fun v ↦ B.point r v y) s
  let A := fderiv ℝ (B.Y · t) (B.point t s y)
  have hT₀ := Ht.toIsMovingTube.positive.2.1
  have hU := uniqueDiffOn_Icc hT₀ t ht
  have hG : HasDerivWithinAt G (A (G t)) S t := material_axis_derivative Ht s hy
  have he (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :=
    (ModulationTime.time_slice (Ht.frameSmooth f hf) s t ht).differentiableWithinAt (by simp)
  have hN₁ : HasDerivWithinAt (B.e₁ s) (A (B.e₁ s t)) S t := by
    have hh := material_normal_derivative Ht s hy (EuclideanSpace.single (0 : Fin 2) 1)
    simpa [A,FilamentData.normalVector,EuclideanSpace.single] using
      (he B.e₁ (by simp)).hasDerivWithinAt.congr_deriv (by
        simpa [A,FilamentData.normalVector,EuclideanSpace.single] using hh.symm)
  have hN₂ : HasDerivWithinAt (B.e₂ s) (A (B.e₂ s t)) S t := by
    have hh := material_normal_derivative Ht s hy (EuclideanSpace.single (1 : Fin 2) 1)
    simpa [A,FilamentData.normalVector,EuclideanSpace.single] using
      (he B.e₂ (by simp)).hasDerivWithinAt.congr_deriv (by
        simpa [A,FilamentData.normalVector,EuclideanSpace.single] using hh.symm)
  obtain ⟨u,hu,_⟩ := gram_speed_section Ht .time s
  have hG₀ := ModulationTime.time_slice (f := fun u r ↦ deriv (B.curve r) u)
    (PhaseKernel.spatial_deriv_smooth (f := fun u r ↦ B.curve r u) (uniqueDiffOn_Icc hT₀)
      (LiftGeometry.curve_smooth Ht.toIsMovingTube)) s t ht
  change HasDerivWithinAt (speed B.γ) u S t at hu
  let T' := derivWithin T S t
  have hT : HasDerivWithinAt T T' S t := by
    have hh := ((hu.const_mul B.ε⁻¹).inv
      (mul_ne_zero (inv_ne_zero Ht.scales.2.2.2.1.ne') (gram_speed_pos Ht).ne')).smul
        (hG₀.differentiableWithinAt (by simp)).hasDerivWithinAt
    have hT' : EqOn (fun r ↦ (B.ε⁻¹ * speed B.γ r)⁻¹ • deriv (B.curve r) s) T S := by
      intro r hr
      have hf := ((H r hr).tubes r hr).framed
      change (B.ε⁻¹ * speed B.γ r)⁻¹ • deriv (B.curve r) s = T r
      rw [← hf.tangentB s,smul_smul,show B.ε⁻¹ * speed B.γ r = speed B.γ r / B.ε by ring]
      simp only [inv_mul_cancel₀ hf.pos.ne',one_smul]
      rfl
    exact (hh.congr (fun r hr ↦ (hT' hr).symm) (hT' ht).symm).differentiableWithinAt.hasDerivWithinAt
  have hTN₁ : ⟪T',B.e₁ s t⟫_ℝ + ⟪T t,A (B.e₁ s t)⟫_ℝ = 0 := by
    have he (r : ℝ) (hr : r ∈ S) : ⟪T r,B.e₁ s r⟫_ℝ = 0 := ((H r hr).tubes r hr).framed.inner_tangent_fst s
    have hh := ((hT.inner ℝ hN₁).congr (fun r hr ↦ (he r hr).symm) (he t ht).symm).derivWithin hU
    rw [show (fun (_ : ℝ) ↦ (0:ℝ)) = Function.const ℝ 0 from rfl,derivWithin_const] at hh
    simpa only [add_comm,Pi.zero_apply] using hh.symm
  have hTN₂ : ⟪T',B.e₂ s t⟫_ℝ + ⟪T t,A (B.e₂ s t)⟫_ℝ = 0 := by
    have he (r : ℝ) (hr : r ∈ S) : ⟪T r,B.e₂ s r⟫_ℝ = 0 := ((H r hr).tubes r hr).framed.inner_tangent_snd s
    have hh := ((hT.inner ℝ hN₂).congr (fun r hr ↦ (he r hr).symm) (he t ht).symm).derivWithin hU
    rw [show (fun (_ : ℝ) ↦ (0:ℝ)) = Function.const ℝ 0 from rfl,derivWithin_const] at hh
    simpa only [add_comm,Pi.zero_apply] using hh.symm
  have hdNorm {f : ℝ → ℝ³} {v : ℝ³} (hf : HasDerivWithinAt f v S t)
      (hn : ∀ r ∈ S, ‖f r‖ = 1) : ⟪f t,v⟫_ℝ = 0 := by
    have he (r : ℝ) (hr : r ∈ S) : ⟪f r,f r⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hn r hr,one_pow]
    have hh := ((hf.inner ℝ hf).congr (fun r hr ↦ (he r hr).symm) (he t ht).symm).derivWithin hU
    rw [show (fun (_ : ℝ) ↦ (1:ℝ)) = Function.const ℝ 1 from rfl,
      derivWithin_const,real_inner_comm v (f t)] at hh
    simp only [Pi.zero_apply] at hh
    calc
      ⟪f t,v⟫_ℝ = ⟪v,f t⟫_ℝ := real_inner_comm _ _
      _ = 0 := by linarith only [hh]
  have hTT := hdNorm hT (fun r hr ↦ ((H r hr).tubes r hr).framed.norm_tangent s)
  have hNN₁ := hdNorm hN₁ (fun r hr ↦ (((H r hr).tubes r hr).framed.orthonormal s).norm_eq_one 0)
  have hNN₂ := hdNorm hN₂ (fun r hr ↦ (((H r hr).tubes r hr).framed.orthonormal s).norm_eq_one 1)
  have hdiv : fieldDivergence (B.Y · t) (B.point t s y) = ⟪T t,A (T t)⟫_ℝ := by
    have hf := (Ht.tubes t ht).framed
    have hh := LinearMap.trace_eq_sum_inner A.toLinearMap (hf.basis s)
    rw [hf.basis_coe s,Fin.sum_univ_three] at hh
    have he : LinearMap.trace ℝ ℝ³ A.toLinearMap = fieldDivergence (B.Y · t) (B.point t s y) := by
      rw [LinearMap.trace_eq_sum_inner A.toLinearMap (EuclideanSpace.basisFun (Fin 3) ℝ)]
      simp [fieldDivergence,A,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
    rw [he] at hh
    change fieldDivergence (B.Y · t) (B.point t s y) =
      ⟪T t,A (T t)⟫_ℝ + ⟪B.e₁ s t,A (B.e₁ s t)⟫_ℝ + ⟪B.e₂ s t,A (B.e₂ s t)⟫_ℝ at hh
    simpa only [hNN₁,hNN₂,add_zero] using hh
  have hrate : ⟪A (G t),T t⟫_ℝ + ⟪G t,T'⟫_ℝ = ⟪T t,A (T t)⟫_ℝ * ⟪G t,T t⟫_ℝ := by
    let a := ⟪G t,T t⟫_ℝ
    let b := ⟪G t,B.e₁ s t⟫_ℝ
    let c := ⟪G t,B.e₂ s t⟫_ℝ
    have he : a • T t + b • B.e₁ s t + c • B.e₂ s t = G t := (Ht.tubes t ht).framed.expand s _
    change _ = _ * a
    conv_lhs => rw [← he]
    simp only [map_add,map_smul,inner_add_left,real_inner_smul_left]
    have h₁ : ⟪A (B.e₁ s t),T t⟫_ℝ + ⟪B.e₁ s t,T'⟫_ℝ = 0 := by
      simpa only [real_inner_comm (A (B.e₁ s t)) (T t),
        real_inner_comm (B.e₁ s t) T',add_comm] using hTN₁
    have h₂ : ⟪A (B.e₂ s t),T t⟫_ℝ + ⟪B.e₂ s t,T'⟫_ℝ = 0 := by
      simpa only [real_inner_comm (A (B.e₂ s t)) (T t),
        real_inner_comm (B.e₂ s t) T',add_comm] using hTN₂
    simp only [hTT,mul_zero,zero_add,real_inner_comm (T t) (A (T t))]
    linear_combination b * h₁ + c * h₂
  have he := ((hG.inner ℝ hT).const_mul B.ε).congr
    (fun r hr ↦ area_eq_axis_inner (H r hr).toIsMovingTube hr s y)
    (area_eq_axis_inner Ht.toIsMovingTube ht s y)
  apply he.congr_deriv
  rw [hdiv,area_eq_axis_inner Ht.toIsMovingTube ht s y]
  simp only [add_comm ⟪G t,T'⟫_ℝ]
  rw [hrate]
  ring

end GPFilament.LiftRate

end
