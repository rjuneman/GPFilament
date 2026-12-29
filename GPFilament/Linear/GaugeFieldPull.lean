/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldChart
public import GPFilament.Linear.TerminalTubeTimeModels
import GPFilament.Approximation.ModulationTime
import GPFilament.Linear.TerminalOuterJets

/-! # Cutoff pullbacks and differentiation along the moving tube -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.GaugeField

open PhaseKernel FarPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem pull_zero {B : FilamentData} {K R : ℝ} (h : IsMovingTube K B)
    {f : ℝ → ℝ² → ℝ → E} (hZero : ∀ s z t, t ∈ Icc 0 B.T → R ≤ ‖z‖ → f s z t = 0)
    {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 B.T) (hx : R ≤ dist B t x) :
    pull B f x t = 0 := by
  classical
  unfold pull
  split
  · rename_i hRep
    have H := point_in_tube h ht hRep.choose.1 hRep.choose_spec.2.1
    rw [hRep.choose_spec.2.2] at H
    exact hZero _ _ _ ht (hx.trans_eq H)
  · rfl

theorem pull_smooth {B : FilamentData} {K J R : ℝ} (h : IsMovingTube K B)
    {f : ℝ → ℝ² → ℝ → E}
    (hK : 1 ≤ K) (hLam : ∀ t ∈ Icc 0 B.T, speed B.γ t ∈ Icc K⁻¹ K)
    (hChart : JetBound 1 (tube (8*B.d) ×ˢ Icc 0 B.T) (fun p ↦ point B p.2 p.1.1 p.1.2) J)
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2) (tube (8*B.d) ×ˢ Icc 0 B.T))
    (hper : ∀ t ∈ Icc 0 B.T, ∀ z, ‖z‖ < 8*B.d → Periodic (fun s ↦ f s z t) B.L)
    (hR : R < 8*B.d) (hZero : ∀ s z t, t ∈ Icc 0 B.T → R ≤ ‖z‖ → f s z t = 0) :
    ContDiffOn ℝ ∞ (uncurry (pull B f)) (slab B.T) := by
  rintro ⟨x,t⟩ hp
  have ht : t ∈ Icc 0 B.T := hp.2
  by_cases hx : dist B t x < 8*B.d
  · exact pull_smooth_at h hK hLam hChart hf hper ht hx
  · have H : uncurry (pull B f) =ᶠ[𝓝[slab B.T] (x,t)] fun _ ↦ 0 := by
      filter_upwards [dist_above h ht (hR.trans_le (le_of_not_gt hx)),self_mem_nhdsWithin]
        with q hq hq' using pull_zero h hZero hq'.2 hq.le
    exact contDiffWithinAt_const.congr_of_eventuallyEq H (H.eq_of_nhdsWithin hp)

theorem pull_bound {B : FilamentData} {K D R : ℝ} {n : ℕ} (h : IsMovingTube K B)
    {f : ℝ → ℝ² → ℝ → E} {C : ℝ} (hD : 0 ≤ D)
    (hf : ContDiffOn ℝ ∞ (uncurry (pull B f)) (slab B.T))
    (hper : ∀ t ∈ Icc 0 B.T, ∀ z, ‖z‖ < 8*B.d → Periodic (fun s ↦ f s z t) B.L)
    (hR : R < 8*B.d) (hZero : ∀ s z t, t ∈ Icc 0 B.T → R ≤ ‖z‖ → f s z t = 0)
    (hModel : ∀ t ∈ Icc 0 B.T, JetBound n (tube (8*B.d)) (fun p : Q ↦ f p.1 p.2 t) C)
    (hBound : ∀ t ∈ Icc 0 B.T, ∀ {g : Q → E} {F : ℝ³ → E} {A : ℝ},
      JetBound n (tube (8*B.d)) g A →
      EqOn (F ∘ uncurry (tubePoint (B.γ · t) (B.e₁ · t) (B.e₂ · t))) g (tube (8*B.d)) →
      ∀ p ∈ tube (8*B.d), ContDiff ℝ ∞ F →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i F (point B t p.1 p.2)‖ ≤ D*A) :
    ∀ t ∈ Icc 0 B.T, JetBound n univ (pull B f · t) (D*C) := by
  intro t ht
  have hFs := ModulationTime.space_slice hf ht
  refine ⟨mul_nonneg hD (hModel t ht).nonneg,hFs.contDiffOn,?_⟩
  intro i hi x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx : dist B t x < 8*B.d
  · obtain ⟨p,hp,hz,rfl⟩ := point_exists h ht hx
    exact hBound t ht (F := (pull B f · t)) (hModel t ht)
      (fun p hp ↦ pull_point h ht (hper t ht) p.1 (mem_ball_zero_iff.mp hp.2))
      p ⟨mem_univ _,mem_ball_zero_iff.mpr hz⟩ hFs i hi
  · have hd : R < dist B t x := hR.trans_le (le_of_not_gt hx)
    have hE : (pull B f · t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_infDist_pt _)).mem_nhds hd]
        with y hy using pull_zero h hZero ht hy.le
    rw [(hE.iteratedFDeriv (𝕜 := ℝ) (n := i)).eq_of_nhds,← iteratedFDerivWithin_univ]
    exact (JetBound.const (N := i) (S := univ) (0:E)).bound i le_rfl x (mem_univ x) |>.trans
      (by rw [norm_zero]; positivity [hModel t ht |>.nonneg])

/-- Derivative at fixed tube coordinates, in ambient space-time variables. -/
theorem material_chain {T : ℝ} (hT : 0 < T) {g : ℝ³ → ℝ → E}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (slab T)) {X : ℝ → ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    {v : ℝ³} (hX : HasDerivWithinAt X v (Icc 0 T) t) :
    HasDerivWithinAt (fun τ ↦ g (X τ) τ)
      (derivWithin (g (X t)) (Icc 0 T) t + fderiv ℝ (g · t) (X t) v) (Icc 0 T) t := by
  have hp : (X t,t) ∈ slab T := ⟨mem_univ _,ht⟩
  have hP := hX.prodMk (hasDerivWithinAt_id _ _)
  have hD := ((hg (X t,t) hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have H := HasFDerivWithinAt.comp_hasDerivWithinAt (x := t) (f := fun τ ↦ (X τ,τ))
    hD hP (fun τ hτ ↦ show (X τ,τ) ∈ slab T from ⟨mem_univ _,hτ⟩)
  have h₁ := time_slice hT hg ht (X t)
  have h₂ := direction_slice uniqueDiffOn_univ (uniqueDiffOn_Icc hT) hg (mem_univ (X t)) ht v
  rw [directionWithin,fderivWithin_univ] at h₂
  rw [directionWithin] at h₁
  rw [h₁,h₂]
  change HasDerivWithinAt _ (_ + fderivWithin ℝ (uncurry g) (slab T) (X t,t) (v,0)) _ _
  rw [← map_add,show ((0,1) : ℝ³ × ℝ)+(v,0) = (v,1) by simp]
  exact H

theorem point_rate (B : FilamentData) {K : ℝ} (h : IsMovingTube K B) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (s : ℝ) (z : ℝ²) :
    HasDerivWithinAt (fun τ ↦ point B τ s z)
      (tubePoint (fun s ↦ derivWithin (B.γ s) (Icc 0 B.T) t)
        (fun s ↦ derivWithin (B.e₁ s) (Icc 0 B.T) t)
        (fun s ↦ derivWithin (B.e₂ s) (Icc 0 B.T) t) s z) (Icc 0 B.T) t := by
  have hDeriv (f : ℝ → ℝ → ℝ³)
      (hf : f ∈ ({B.γ,B.e₁,B.e₂} : Set (ℝ → ℝ → ℝ³))) :=
    ((ModulationTime.time_slice (h.frameSmooth f hf) s t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  exact ((hDeriv B.γ (mem_insert _ _)).add
    ((hDeriv B.e₁ (by simp)).const_smul (z 0))).add ((hDeriv B.e₂ (by simp)).const_smul (z 1))

end GPFilament.GaugeField
