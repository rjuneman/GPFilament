/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundScalar
import GPFilament.Linear.GaugeFieldGeometry
import GPFilament.Approximation.ModulationTime
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Vanishing of the phase rate and the velocity at the outside interfaces -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology
open InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem dist_above_local {B : FilamentData} {K r : ℝ} (h : IsMovingTube K B)
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 B.T) (hx : r < B.dist t x) :
    ∀ᶠ p in 𝓝[Slab B.T] (x,t), r < B.dist p.2 p.1 := by
  let A (p : Q) := (B.ε • p.1,p.2)
  have he := h.positive.2.2.1
  have hc : Continuous A := (continuous_const (y := B.ε) |>.smul continuous_fst).prodMk continuous_snd
  have hA : Tendsto A (𝓝[Slab B.T] (x,t)) (𝓝[Slab B.T] (A (x,t))) :=
    hc.continuousWithinAt.tendsto_nhdsWithin (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
  have H := GaugeField.dist_above h ht (r := B.ε*r) (x := B.ε • x) (by
    rw [GaugeField.dist_scale B he]
    exact mul_lt_mul_of_pos_left hx he)
  filter_upwards [hA.eventually H] with p hp
  change B.ε * r < GaugeField.dist B p.2 (B.ε • p.1) at hp
  rw [GaugeField.dist_scale B he] at hp
  exact lt_of_mul_lt_mul_left hp he.le

theorem dist_below_local {B : FilamentData} {K r : ℝ} (h : IsMovingTube K B)
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 B.T) (hx : B.dist t x < r) :
    ∀ᶠ p in 𝓝[Slab B.T] (x,t), B.dist p.2 p.1 < r := by
  let A (p : Q) := (B.ε • p.1,p.2)
  have he := h.positive.2.2.1
  have hc : Continuous A := (continuous_const (y := B.ε) |>.smul continuous_fst).prodMk continuous_snd
  have hA : Tendsto A (𝓝[Slab B.T] (x,t)) (𝓝[Slab B.T] (A (x,t))) :=
    hc.continuousWithinAt.tendsto_nhdsWithin (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
  have H := GaugeField.dist_below h ht (r := B.ε*r) (x := B.ε • x) (by
    rw [GaugeField.dist_scale B he]
    exact mul_lt_mul_of_pos_left hx he)
  filter_upwards [hA.eventually H] with p hp
  change GaugeField.dist B p.2 (B.ε • p.1) < B.ε * r at hp
  rw [GaugeField.dist_scale B he] at hp
  exact lt_of_mul_lt_mul_left hp he.le

theorem phase_motion_zero {B : FilamentData} {K t : ℝ} (h : IsMovingTube K B)
    (hg : IsGaugeBackground K B t) (ht : t ∈ Icc 0 B.T) {x : ℝ³}
    (hx : 19/4 * B.d/B.ε < B.dist t x) :
    let q := phaseMotion B.T B.V B.Y B.θ
    q x t = 0 ∧ fderiv ℝ (q · t) x = 0 ∧ (Δ (q · t)) x = 0 ∧
      scalarMotion B.T B.Y q x t = 0 := by
  intro q
  have hEq : uncurry q =ᶠ[𝓝[Slab B.T] (x,t)] fun _ ↦ 0 := by
    filter_upwards [dist_above_local h ht hx,self_mem_nhdsWithin] with p hp hs
    exact hg.outer p.2 hs.2 p.1 hp.le
  have hS : Tendsto (fun u : ℝ³ ↦ (u,t)) (𝓝 x) (𝓝[Slab B.T] (x,t)) := by
    rw [← nhdsWithin_univ]
    exact (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin
      (fun _ _ ↦ ⟨mem_univ _,ht⟩)
  have hT : Tendsto (fun τ : ℝ ↦ (x,τ)) (𝓝[Icc 0 B.T] t) (𝓝[Slab B.T] (x,t)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hu ↦ ⟨mem_univ _,hu⟩)
  have heqS : (q · t) =ᶠ[𝓝 x] fun _ ↦ 0 := hS.eventually hEq
  have heqT : q x =ᶠ[𝓝[Icc 0 B.T] t] fun _ ↦ 0 := hT.eventually hEq
  have h₀ : q x t = 0 := hg.outer t ht x hx.le
  have h₁ : fderiv ℝ (q · t) x = 0 := heqS.fderiv_eq.trans (congrFun (fderiv_const (𝕜 := ℝ) (E := ℝ³) (0:ℝ)) x)
  have h₂ : (Δ (q · t)) x = 0 := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    change (∑ i, iteratedFDeriv ℝ 2 (q · t) x
      ![EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i]) = _
    rw [(heqS.iteratedFDeriv (𝕜 := ℝ) (n := 2)).eq_of_nhds,iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0)]
    simp
  have h₃ : derivWithin (q x) (Icc 0 B.T) t = 0 :=
    (heqT.derivWithin_eq h₀).trans (congrFun (derivWithin_const (Icc 0 B.T) (0:ℝ)) t)
  exact ⟨h₀,h₁,h₂,by simp only [scalarMotion,h₃,h₁,zero_apply,add_zero]⟩

end GPFilament.LiftBackground
