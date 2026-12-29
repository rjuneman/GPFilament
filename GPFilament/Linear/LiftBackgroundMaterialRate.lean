/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundScalar
public import GPFilament.Linear.LiftBackgroundTubeJets
import GPFilament.Linear.PhaseFormJets

/-! # Time derivatives of the scalar motion on the material chart -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem scalar_chain_at {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {Y : ℝ³ → ℝ → ℝ³} {g : ℝ³ → ℝ → ℝ} {X : ℝ → ℝ³}
    (hX : HasDerivWithinAt X (Y (X t) t) (Icc 0 T) t)
    (hg : ContDiffWithinAt ℝ ∞ (uncurry g) (Slab T) (X t,t)) :
    HasDerivWithinAt (fun τ ↦ g (X τ) τ) (scalarMotion T Y g (X t) t) (Icc 0 T) t := by
  have H := hg.differentiableWithinAt (by simp) |>.hasFDerivWithinAt
  have hP := hX.prodMk (hasDerivWithinAt_id _ _)
  have h := H.comp_hasDerivWithinAt (f := fun u ↦ (X u,u)) t hP
    (show MapsTo (fun u ↦ (X u,u)) (Icc 0 T) (Slab T) from fun _ hu ↦ ⟨mem_univ _,hu⟩)
  rw [material_direction hT ht hg] at h
  exact h

theorem material_scalar_rate {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ}
    (hw : IsVortexProfile w)
    (h : ∀ t ∈ Icc 0 B.T, IsTubeBackground w K P B μ t ∧ IsGaugeBackground K B t)
    {t s : ℝ} (ht : t ∈ Icc 0 B.T) {y : ℝ²} (hr : B.r₁ / 2 < ‖y‖)
    (hy : ‖y‖ < 5*B.d/B.ε) :
    let x := B.point t s y
    let m₂ := iteratedDerivWithin 2 (μ s y) (Icc 0 B.T) t
    scalarMotion B.T B.Y (phaseMotion B.T B.V B.Y B.θ) x t = m₂.im ∧
      scalarMotion B.T B.Y (densityMotion B.T B.V B.Y B.θ) x t =
        2*m₂.re + scalarMotion B.T B.Y (fun x t ↦ fieldDivergence (B.Y · t) x) x t := by
  intro x m₂
  let I := Icc 0 B.T
  let X (u : ℝ) := B.point u s y
  let a := phaseMotion B.T B.V B.Y B.θ
  let k := densityMotion B.T B.V B.Y B.θ
  let divY (x : ℝ³) (t : ℝ) := fieldDivergence (B.Y · t) x
  let m (u : ℝ) := derivWithin (μ s y) I u
  obtain ⟨hb,hg⟩ := h t ht
  have hT := hb.positive.2.1
  have hD : IsOpen {z : ℝ² | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hy₀ : ‖y‖ < 8 * B.d / B.ε :=
    hy.trans (div_lt_div_of_pos_right (by linarith [hb.positive.2.2.2]) hb.positive.2.2.1)
  have hy' : y ∈ {z : ℝ² | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε} := ⟨hr,hy₀⟩
  have hm : ContDiffOn ℝ ∞ m I :=
    tube_time_smooth (s := s) (f := fun s y u ↦ derivWithin (μ s y) I u) hy'
      (tube_time_jet_smooth hT hD hb.tubeSmooth.2.2)
  have hm₂ : HasDerivWithinAt m m₂ I t := by
    change HasDerivWithinAt m (iteratedDerivWithin (1+1) (μ s y) I t) I t
    rw [iteratedDerivWithin_succ,iteratedDerivWithin_one]
    exact ((hm t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hX := (hg.material t ht s y (mem_ball_zero_iff.mpr hy)).1
  obtain ⟨ha,hk⟩ := scalar_smooth_at hg hT hb.fieldSmooth ht
    (nonzero_at_point hw hb s hr hy₀)
  have hdiv := divergence_smooth hg hT (x,t) ⟨mem_univ _,ht⟩
  have he (u : ℝ) (hu : u ∈ I) :
      a (X u) u = (m u).im ∧ k (X u) u = 2*(m u).re + divY (X u) u :=
    material_scalar hw (h u hu).1 (h u hu).2 s hr hy
  have ha₁ := (scalar_chain_at hT ht hX ha).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hk₁ := (scalar_chain_at hT ht hX hk).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hdiv₁ := scalar_chain_at (g := divY) hT ht hX hdiv
  have ha₂ := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hm₂).congr
    (fun u hu ↦ (he u hu).1) (he t ht).1
  have hk₂ := (((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hm₂).const_mul 2).add hdiv₁).congr
    (fun u hu ↦ (he u hu).2) (he t ht).2
  exact ⟨ha₁.symm.trans (ha₂.derivWithin (uniqueDiffOn_Icc hT t ht)),
    hk₁.symm.trans (hk₂.derivWithin (uniqueDiffOn_Icc hT t ht))⟩

end GPFilament.LiftBackground
