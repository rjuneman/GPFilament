/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundVelocity
import GPFilament.Approximation.CutSourceCalculus
import GPFilament.Linear.PhaseFormJets

/-! # Slab derivatives of the scalar phase and density coefficients -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ³ × ℝ
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

theorem space_fderivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {g : ℝ³ → ℝ → E} {x : ℝ³}
    (ht : t ∈ Icc 0 T) (hg : ContDiffWithinAt ℝ ∞ (uncurry g) (Slab T) (x,t))
    (v : ℝ³) :
    fderivWithin ℝ (uncurry g) (Slab T) (x,t) (v,0) = fderiv ℝ (g · t) x v := by
  have H := (hg.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hd := H.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).hasFDerivWithinAt
    (show MapsTo (fun y : ℝ³ ↦ (y,t)) univ (Slab T) from fun _ _ ↦ ⟨mem_univ _,ht⟩)
  rw [hasFDerivWithinAt_univ] at hd
  exact (congrArg (fun A : ℝ³ →L[ℝ] E ↦ A v) hd.fderiv).symm

theorem time_fderivWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {g : ℝ³ → ℝ → E} {x : ℝ³} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hg : ContDiffWithinAt ℝ ∞ (uncurry g) (Slab T) (x,t)) :
    fderivWithin ℝ (uncurry g) (Slab T) (x,t) (0,1) =
      derivWithin (g x) (Icc 0 T) t := by
  have H := (hg.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact ((H.comp_hasDerivWithinAt t h.hasDerivWithinAt
    (fun _ hv ↦ ⟨mem_univ _,hv⟩)).derivWithin (uniqueDiffOn_Icc hT t ht)).symm

theorem material_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {g : ℝ³ → ℝ → E} {x v : ℝ³} (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (hg : ContDiffWithinAt ℝ ∞ (uncurry g) (Slab T) (x,t)) :
    fderivWithin ℝ (uncurry g) (Slab T) (x,t) (v,1) =
      derivWithin (g x) (Icc 0 T) t + fderiv ℝ (g · t) x v := by
  rw [← time_fderivWithin hT ht hg,← space_fderivWithin ht hg,← map_add]
  congr 1
  simp

theorem spatial_slice_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {g : ℝ³ → ℝ → E} {x : ℝ³}
    (ht : t ∈ Icc 0 T) (hg : ContDiffWithinAt ℝ ∞ (uncurry g) (Slab T) (x,t)) :
    ContDiffAt ℝ ∞ (g · t) x :=
  contDiffWithinAt_univ.mp <| hg.comp x
    (contDiff_id.prodMk (contDiff_const (c := t))).contDiffWithinAt
    (fun _ _ ↦ show (_,t) ∈ Slab T from ⟨mem_univ _,ht⟩)

theorem time_slice_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {g : ℝ³ → ℝ → E} {x : ℝ³}
    (hg : ContDiffWithinAt ℝ ∞ (uncurry g) (Slab T) (x,t)) :
    ContDiffWithinAt ℝ ∞ (g x) (Icc 0 T) t :=
  hg.comp t (contDiff_const.prodMk contDiff_id).contDiffWithinAt
    (fun _ hu ↦ ⟨mem_univ x,hu⟩)

theorem divergence_smooth {B : FilamentData} {K t : ℝ} (h : IsGaugeBackground K B t)
    (hT : 0 < B.T) :
    ContDiffOn ℝ ∞ (fun p : Q ↦ fieldDivergence (B.Y · p.2) p.1) (Slab B.T) := by
  let A := (ContinuousLinearMap.compL ℝ ℝ³ Q ℝ³).flip
    (ContinuousLinearMap.inl ℝ ℝ³ ℝ)
  let F (p : Q) := fderivWithin ℝ (uncurry B.Y) (Slab B.T) p
  have hF : ContDiffOn ℝ ∞ F (Slab B.T) :=
    (velocity_smooth h).fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (by simp)
  have he : EqOn (fun p : Q ↦ fieldDivergence (B.Y · p.2) p.1)
      (traceMap ∘ A ∘ F) (Slab B.T) := by
    intro p hp
    change fieldDivergence (B.Y · p.2) p.1 = traceMap (A (F p))
    unfold fieldDivergence
    rw [traceMap_eq]
    congr 1
    funext j
    rw [← space_fderivWithin hp.2 (velocity_smooth h p hp)]
    rfl
  exact (traceMap.contDiff.comp_contDiffOn (A.contDiff.comp_contDiffOn hF)).congr he

theorem defect_smooth {B : FilamentData} {K t : ℝ} (h : IsGaugeBackground K B t)
    (hT : 0 < B.T) (hV : ContDiffOn ℝ ∞ (uncurry B.V) (Slab B.T)) :
    ContDiffOn ℝ ∞ (uncurry (backgroundDefect B.T B.V B.Y B.θ)) (Slab B.T) := by
  let S := Slab B.T
  let F (p : Q) := fderivWithin ℝ (uncurry B.V) S p
  have hF : ContDiffOn ℝ ∞ F S :=
    hV.fderivWithin (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (by simp)
  let f (p : Q) := F p (B.Y p.1 p.2,1) -
      Complex.I * (B.θ p.1 p.2 : ℂ) * B.V p.1 p.2
  have hf : ContDiffOn ℝ ∞ f S :=
    (hF.clm_apply ((velocity_smooth h).prodMk contDiffOn_const)).sub
      ((contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (gauge_smooth h))).mul hV)
  exact hf.congr (fun p hp ↦ by
    change backgroundDefect B.T B.V B.Y B.θ p.1 p.2 = f p
    dsimp only [f,F]
    rw [material_direction hT hp.2 (hV p hp)]
    rfl)

theorem scalar_smooth_at {B : FilamentData} {K t : ℝ} (h : IsGaugeBackground K B t)
    (hT : 0 < B.T) (hV : ContDiffOn ℝ ∞ (uncurry B.V) (Slab B.T))
    (ht : t ∈ Icc 0 B.T) {x : ℝ³} (hx : B.V x t ≠ 0) :
    ContDiffWithinAt ℝ ∞ (uncurry (phaseMotion B.T B.V B.Y B.θ)) (Slab B.T) (x,t) ∧
    ContDiffWithinAt ℝ ∞ (uncurry (densityMotion B.T B.V B.Y B.θ)) (Slab B.T) (x,t) := by
  let S := Slab B.T
  have hV' := hV (x,t) ⟨mem_univ _,ht⟩
  have hD := defect_smooth h hT hV (x,t) ⟨mem_univ _,ht⟩
  have hQ : ContDiffWithinAt ℝ ∞
      (fun p : Q ↦ backgroundDefect B.T B.V B.Y B.θ p.1 p.2 / B.V p.1 p.2) S (x,t) := by
    change ContDiffWithinAt ℝ ∞ _ _ _ at hD
    simp only [div_eq_mul_inv]
    exact hD.mul (hV'.inv hx)
  have hP : ContDiffWithinAt ℝ ∞
      (fun p : Q ↦ (backgroundDefect B.T B.V B.Y B.θ p.1 p.2 / B.V p.1 p.2).im) S (x,t) :=
    Complex.imCLM.contDiff.contDiffAt.comp_contDiffWithinAt (x,t) hQ
  have hR : ContDiffWithinAt ℝ ∞
      (fun p : Q ↦ (backgroundDefect B.T B.V B.Y B.θ p.1 p.2 / B.V p.1 p.2).re) S (x,t) :=
    Complex.reCLM.contDiff.contDiffAt.comp_contDiffWithinAt (x,t) hQ
  have hEq : uncurry (phaseMotion B.T B.V B.Y B.θ) = _ := funext fun _ ↦
    (PhaseForm.imag_div _ _).symm
  have hEq' : uncurry (densityMotion B.T B.V B.Y B.θ) = fun p : Q ↦
      2 * (backgroundDefect B.T B.V B.Y B.θ p.1 p.2 / B.V p.1 p.2).re +
        fieldDivergence (B.Y · p.2) p.1 := by
    funext p
    unfold uncurry densityMotion
    rw [PhaseForm.real_div,mul_div_assoc]
  rw [hEq,hEq']
  exact ⟨hP,(contDiffWithinAt_const.mul hR).add
    (divergence_smooth h hT (x,t) ⟨mem_univ _,ht⟩)⟩

end GPFilament.LiftBackground
