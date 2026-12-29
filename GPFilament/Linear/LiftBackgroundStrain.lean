/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundVelocity
public import GPFilament.Linear.LiftBackgroundDirections
import GPFilament.Approximation.ChartMotionModel
import GPFilament.Approximation.ChartMotionRates
import GPFilament.Approximation.ModulationTime
import GPFilament.Phase.Derivatives
import GPFilament.Linear.TerminalTubeTimeModels

/-! # The strain at the axis and its controlled variation across the tube -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem time_space_comm {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ → ℝ³}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T)) {s t : ℝ} (ht : t ∈ Icc 0 T) :
    deriv (fun s ↦ derivWithin (g s) (Icc 0 T) t) s =
      derivWithin (fun t ↦ deriv (g · t) s) (Icc 0 T) t := by
  let I := Icc 0 T
  have hI := uniqueDiffOn_Icc hT
  have he {f : ℝ → ℝ → ℝ³}
      (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ I)) (s : ℝ) :
      ChartMotion.parameterRate I 1 (uncurry f) (s,t) = derivWithin (f s) I t := by
    rw [ChartMotion.parameterRate_slice hI hf 1 ⟨mem_univ _,ht⟩,fderivWithin_derivWithin]
    rfl
  have H := ChartMotion.spatial_iterate_rate hI hg 1 1 ht s
  simp only [iteratedDeriv_one] at H
  change ChartMotion.parameterRate I 1 (uncurry fun s t ↦ deriv (g · t) s) (s,t) =
    deriv (fun s ↦ ChartMotion.parameterRate I 1 (uncurry g) (s,t)) s at H
  rw [he (f := fun s t ↦ deriv (g · t) s) (PhaseKernel.spatial_deriv_smooth hI hg), show
    (fun s ↦ ChartMotion.parameterRate I 1 (uncurry g) (s,t)) =
      (fun s ↦ derivWithin (g s) I t) from funext (he hg)] at H
  exact H.symm

theorem derivative_axis_tangent {B : FilamentData} {K t s : ℝ}
    (h : IsMovingTube K B) (hg : IsGaugeBackground K B t) (ht : t ∈ Icc 0 B.T) :
    fderiv ℝ (B.Y · t) (B.point t s 0) (deriv (B.curve t) s) =
      B.ε⁻¹ • derivWithin (fun u ↦ deriv (B.γ · u) s) (Icc 0 B.T) t := by
  have hY := ModulationTime.space_slice (velocity_smooth hg) ht
  have hTube := (h.tubes t ht).framed
  have hPoint : (fun s ↦ B.point t s 0) = B.curve t := by
    funext s
    simp [FilamentData.point,tubePoint]
  have hComp := (hY.differentiable (by simp) (B.curve t s)).hasFDerivAt.comp_hasDerivAt s
    (hTube.smooth.differentiable (by simp) s).hasDerivAt
  have hEq : (fun s ↦ B.Y (B.curve t s) t) =
      (fun s ↦ B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t) := by
    funext u
    rw [← congrFun hPoint u, material_velocity h hg ht u (by
      simp only [norm_zero]
      exact div_pos (mul_pos (by norm_num) h.positive.2.2.2) h.positive.2.2.1)]
    simp
  rw [← congrFun hPoint s] at hComp
  rw [← hComp.deriv]
  change deriv (fun u ↦ B.Y (B.curve t u) t) s = _
  rw [hEq]
  change deriv (B.ε⁻¹ • (fun u ↦ derivWithin (B.γ u) (Icc 0 B.T) t)) s = _
  rw [deriv_const_smul_field,time_space_comm h.positive.2.1 (h.frameSmooth B.γ (by simp)) ht]

theorem derivative_axis_normal {B : FilamentData} {K t s : ℝ}
    (h : IsMovingTube K B) (hg : IsGaugeBackground K B t) (ht : t ∈ Icc 0 B.T) (u : ℝ²) :
    fderiv ℝ (B.Y · t) (B.point t s 0) (B.normalVector t u s) =
      u 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t + u 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t := by
  have hY := ModulationTime.space_slice (velocity_smooth hg) ht
  rw [deriv_normal h ht (hY.differentiable (by simp) _) u]
  have hEq : (fun y ↦ B.Y (B.point t s y) t) =ᶠ[𝓝 (0 : ℝ²)]
      fun y ↦ B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t +
        y 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t + y 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t := by
    have hr := div_pos (mul_pos (by norm_num : (0:ℝ) < 5) h.positive.2.2.2) h.positive.2.2.1
    filter_upwards [ball_mem_nhds (0 : ℝ²) hr] with y hy
    exact material_velocity h hg ht s (mem_ball_zero_iff.mp hy)
  rw [hEq.fderiv_eq]
  let L : ℝ² →L[ℝ] ℝ³ :=
    (EuclideanSpace.proj 0).smulRight (derivWithin (B.e₁ s) (Icc 0 B.T) t) +
    (EuclideanSpace.proj 1).smulRight (derivWithin (B.e₂ s) (Icc 0 B.T) t)
  have he : (fun y : ℝ² ↦ B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t +
        y 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t + y 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t)
      = fun y ↦ B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t + L y := by
    funext y
    change B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t +
      y 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t + y 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t =
      B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t +
        (y 0 • derivWithin (B.e₁ s) (Icc 0 B.T) t + y 1 • derivWithin (B.e₂ s) (Icc 0 B.T) t)
    exact
      add_assoc (B.ε⁻¹ • derivWithin (B.γ s) (Icc 0 B.T) t) _ _
  rw [he,(L.hasFDerivAt.const_add _).fderiv]
  rfl

def strainBilinear (A : ℝ³ →L[ℝ] ℝ³) (u v : ℝ³) : ℝ :=
  ⟪A u,v⟫_ℝ + ⟪A v,u⟫_ℝ

theorem strain_axis {B : FilamentData} {K t s : ℝ}
    (h : IsMovingTube K B) (hg : IsGaugeBackground K B t) (ht : t ∈ Icc 0 B.T)
    (u v : ℝ³) :
    let A := fderiv ℝ (B.Y · t) (B.point t s 0)
    let T := B.tangent t s
    strainBilinear A u v = ⟪u,T⟫_ℝ * ⟪v,T⟫_ℝ * strainBilinear A T T := by
  intro A T
  let I := Icc 0 B.T
  have hI := uniqueDiffOn_Icc h.positive.2.1
  let G (t : ℝ) := deriv (B.curve t) s
  let N (u : ℝ²) (t : ℝ) := B.normalVector t u s
  have hD (f : ℝ → ℝ → ℝ³) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ I)) :
      HasDerivWithinAt (f s) (derivWithin (f s) I t) I t :=
    ((ModulationTime.time_slice hf s t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hDG : HasDerivWithinAt G (A (G t)) I t := by
    have H := (hD (fun s t ↦ deriv (B.γ · t) s)
      (PhaseKernel.spatial_deriv_smooth hI (h.frameSmooth B.γ (by simp)))).const_smul B.ε⁻¹
    change HasDerivWithinAt (fun τ ↦ B.ε⁻¹ • deriv (B.γ · τ) s)
      (B.ε⁻¹ • derivWithin (fun τ ↦ deriv (B.γ · τ) s) I t) I t at H
    rw [show (fun τ ↦ B.ε⁻¹ • deriv (B.γ · τ) s) = G from
      funext (fun τ ↦ (deriv_const_smul_field B.ε⁻¹ (B.γ · τ)).symm)] at H
    rw [show A (G t) = _ from derivative_axis_tangent (s := s) h hg ht]
    exact H
  have hN (u : ℝ²) : HasDerivWithinAt (N u) (A (N u t)) I t := by
    have hD (f : ℝ → ℝ → ℝ³) (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :=
      ((ModulationTime.time_slice (h.frameSmooth f hf) s t ht).differentiableWithinAt
        (by simp)).hasDerivWithinAt
    rw [show A (N u t) = _ from derivative_axis_normal (s := s) h hg ht u]
    exact ((hD B.e₁ (by simp)).const_smul (u 0)).add ((hD B.e₂ (by simp)).const_smul (u 1))
  have hNN (a b : ℝ²) : strainBilinear A (N a t) (N b t) = 0 := by
    have hConst : EqOn (fun τ ↦ ⟪N a τ,N b τ⟫_ℝ) (fun _ ↦ ⟪a,b⟫_ℝ) I := by
      intro τ hτ
      have hF := (h.tubes τ hτ).framed
      simp only [N,FilamentData.normalVector,inner_add_right,real_inner_smul_right,
        (hF.normal_coeffs s a).2.1,(hF.normal_coeffs s a).2.2,innerPlane,mul_comm]
    have H := (((hN a).inner ℝ (hN b)).congr (fun _ hx ↦ (hConst hx).symm) (hConst ht).symm).derivWithin
      (hI t ht)
    change derivWithin (Function.const ℝ ⟪a,b⟫_ℝ) I t = _ at H
    rw [derivWithin_const] at H
    unfold strainBilinear
    rw [real_inner_comm (A (N b t)) (N a t)] at H
    rw [add_comm]
    exact H.symm
  have hGN (a : ℝ²) : strainBilinear A (G t) (N a t) = 0 := by
    have hConst : EqOn (fun τ ↦ ⟪G τ,N a τ⟫_ℝ) (fun _ ↦ 0) I := by
      intro τ hτ
      have hF := (h.tubes τ hτ).framed
      change ⟪deriv (B.curve τ) s,N a τ⟫_ℝ = 0
      rw [← hF.tangentB s,real_inner_smul_left,real_inner_comm,
        show ⟪N a τ,framedTangent (speed B.γ τ / B.ε) (B.curve τ) s⟫_ℝ = 0 from (hF.normal_coeffs s a).1,mul_zero]
    have H := ((hDG.inner ℝ (hN a)).congr (fun _ hx ↦ (hConst hx).symm) (hConst ht).symm).derivWithin
      (hI t ht)
    change derivWithin (Function.const ℝ (0:ℝ)) I t = _ at H
    rw [derivWithin_const] at H
    unfold strainBilinear
    rw [real_inner_comm (A (N a t)) (G t)] at H
    rw [add_comm]
    exact H.symm
  have hTN (a : ℝ²) : strainBilinear A T (N a t) = 0 := by
    have hF := (h.tubes t ht).framed
    have H := hGN a
    rw [show G t = (speed B.γ t / B.ε) • T from (hF.tangentB s).symm] at H
    have H' : (speed B.γ t / B.ε) * strainBilinear A T (N a t) = 0 := by
      simpa only [strainBilinear,map_smul,real_inner_smul_left,real_inner_smul_right,mul_add] using H
    exact (mul_eq_zero.mp H').resolve_left hF.pos.ne'
  let a := ⟪u,T⟫_ℝ
  let b := ⟪v,T⟫_ℝ
  let n : ℝ² := !₂[⟪u,B.e₁ s t⟫_ℝ,⟪u,B.e₂ s t⟫_ℝ]
  let m : ℝ² := !₂[⟪v,B.e₁ s t⟫_ℝ,⟪v,B.e₂ s t⟫_ℝ]
  have hu : u = a • T + N n t := (frame_split (s := s) h ht u).1
  have hv : v = b • T + N m t := (frame_split (s := s) h ht v).1
  change strainBilinear A u v = a * b * strainBilinear A T T
  rw [hu,hv]
  have hAlg : strainBilinear A (a • T + N n t) (b • T + N m t) =
      a * b * strainBilinear A T T + a * strainBilinear A T (N m t) +
      b * strainBilinear A T (N n t) + strainBilinear A (N n t) (N m t) := by
    simp only [strainBilinear,map_add,map_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
    ring
  rw [hAlg,hTN,hTN,hNN]
  ring

end GPFilament.LiftBackground
