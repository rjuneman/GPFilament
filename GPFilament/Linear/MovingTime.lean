/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingIntegral
public import GPFilament.Linear.MovingTransport
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The Eulerian time derivative and the transport flux -/

@[expose] public noncomputable section

open MeasureTheory Set Function InnerProductSpace
open scoped ContDiff

namespace GPFilament.Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

/-- The time derivative of an Eulerian path on the closed slab. -/
abbrev dt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (f : ℝ³ → ℝ → E) (x : ℝ³) (t : ℝ) : E := derivWithin (f x) (Icc 0 T) t

theorem dt_jet_eq {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (time T (space T i f) · t) = dx i (dt T f · t) := by
  have hdt : ContDiffOn ℝ ∞ (uncurry (time T f)) (slab T) := by
    change ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ fderivWithin ℝ (uncurry f) (slab T) p (0,1)) (slab T)
    exact (hf.fderivWithin (Sobolev.slab_uniqueDiff hT) (by simp)).clm_apply contDiffOn_const
  rw [← show (time T f · t) = (dt T f · t) from funext (time_eq hT hf ht), ← space_eq hT hdt i ht]
  exact funext fun x ↦ (space_time hT hf i ht x).symm

theorem time_smooth_dx {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    HasDerivWithinAt (fun r ↦ dx i (f · r) x) (dx i (dt T f · t) x) (Icc 0 T) t := by
  have hsp : ContDiffOn ℝ ∞ (uncurry (space T i f)) (slab T) := by
    change ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ fderivWithin ℝ (uncurry f) (slab T) p (e i,0)) (slab T)
    exact (hf.fderivWithin (Sobolev.slab_uniqueDiff hT) (by simp)).clm_apply contDiffOn_const
  have he (r : ℝ) (hr : r ∈ Icc 0 T) : space T i f x r = dx i (f · r) x :=
    congrFun (space_eq hT hf i hr) x
  have hd := time_deriv hT hsp ht x
  rw [congrFun (dt_jet_eq hT hf i ht) x] at hd
  exact hd.congr (fun r hr ↦ (he r hr).symm) (he t ht).symm

private theorem dt_real {T : ℝ} (hT : 0 < T) {a : ℝ³ → ℝ → ℂ}
    (ha : ContDiffOn ℝ ∞ (uncurry a) (slab T)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    HasDerivWithinAt (fun r ↦ (a x r).re) ((time T a x t).re) (Icc 0 T) t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (time_deriv hT ha ht x)

private theorem time_Y {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) (i : Fin 3) :
    HasDerivWithinAt (fun r ↦ Y x r i) (dt T Y x t i) (Icc 0 T) t := by
  have hh (j : Fin 3) := dt_real hT (H.velocity j).1 ht x
  have hpi : DifferentiableWithinAt ℝ (fun r j ↦ Y x r j) (Icc 0 T) t :=
    differentiableWithinAt_pi.mpr (fun j ↦ (hh j).differentiableWithinAt)
  have hd : DifferentiableWithinAt ℝ (Y x) (Icc 0 T) t :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.differentiableAt.comp_differentiableWithinAt t hpi
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t
    hd.hasDerivWithinAt

/-- The ordinary time derivative of the Eulerian density, with all arguments varying. -/
def eulerianRate (c T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (θ : ℝ³ → ℝ → ℝ)
    (h : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℝ :=
  diagonalRate c (V x t) (h x t) (dt T V x t) (dt T h x t) (Y x t) (dt (E := ℝ³) T Y x t)
    (θ x t) (dt T θ x t) (fun i ↦ dx i (h · t) x) (fun i ↦ dx i (dt T h · t) x)

theorem density_time_deriv {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev T h) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ movingDensity c (V · r) (Y · r) (θ · r) (h · r) (h · r) x)
      (eulerianRate c T V Y θ h x t) (Icc 0 T) t := by
  have hV := time_deriv hT H.field.1 ht x
  have hh₀ := time_deriv hT hh.1 ht x
  rw [time_eq hT H.field.1 ht x] at hV
  rw [time_eq hT hh.1 ht x] at hh₀
  have hθ : HasDerivWithinAt (θ x) (dt T θ x t) (Icc 0 T) t :=
    (dt_real hT H.phase.1 ht x).differentiableWithinAt.hasDerivWithinAt
  simp_rw [density_eq_diagonal]
  exact diagonal_hasDeriv hV hh₀ (time_Y hT H ht x) hθ (fun i ↦ time_smooth_dx hT hh.1 i ht x)

theorem uniform_congr {T : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : ℝ³ → ℝ → E}
    (hf : UniformBound T f) (h : ∀ x t, t ∈ Icc 0 T → f x t = g x t) : UniformBound T g := by
  obtain ⟨m,hm,hb⟩ := hf.2
  exact ⟨fun t ht ↦ (funext fun x ↦ h x t ht) ▸ hf.1 t ht,m,hm,fun x t ht ↦ (h x t ht) ▸ hb x t ht⟩

theorem uniform_dt {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ} (hf : IsSlabBounded T f) :
    UniformBound T (dt T f) :=
  uniform_congr (slab_uniform (dir_bounded hT hf (0,1))) (fun x _ ht ↦ time_eq hT hf.1 ht x)

theorem uniform_dx {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ} (hf : IsSlabBounded T f) (i : Fin 3) :
    UniformBound T (fun x t ↦ dx i (f · t) x) :=
  uniform_congr (slab_uniform (dir_bounded hT hf (e i,0))) (fun x _ ht ↦ congrFun (space_eq hT hf.1 i ht) x)

theorem uniform_dx_real {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ} (hf : IsSlabBounded T f) (i : Fin 3) :
    UniformBound T (fun x t ↦ dx i (fun x ↦ (f x t).re) x) :=
  uniform_congr (uniform_dx hT hf i).re (fun x _ ht ↦
    (congrFun (dx_re ((smooth_at_time hf.1 ht).differentiable (by simp)) i) x).symm)

theorem envelope_dx {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ} (hf : IsSlabSobolev T f) (i : Fin 3) :
    Envelope T 2 (fun x t ↦ dx i (f · t) x) :=
  (slab_envelope hT (space_sobolev hT hf i)).congr (fun x _ ht ↦ congrFun (space_eq hT hf.1 i ht) x)

theorem envelope_dx_dx {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ} (hf : IsSlabSobolev T f) (i j : Fin 3) :
    Envelope T 2 (fun x t ↦ dx i (dx j (f · t)) x) :=
  (envelope_dx hT (space_sobolev hT hf j) i).congr (fun x _ ht ↦ by rw [space_eq hT hf.1 j ht])

theorem eulerianRate_envelope {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {h : ℝ³ → ℝ → ℂ}
    (hh : IsSlabSobolev T h) : Envelope T 1 (eulerianRate c T V Y θ h) := by
  have hy (i : Fin 3) : UniformBound T (fun x t ↦ dt T Y x t i) :=
    uniform_congr (slab_uniform (dir_bounded hT (H.velocity i) (0,1))).re (fun x t ht ↦
      let hd := uniqueDiffOn_Icc hT t ht
      ((dt_real hT (H.velocity i).1 ht x).derivWithin hd).symm.trans
        ((time_Y hT H ht x i).derivWithin hd))
  have hθ : UniformBound T (dt T θ) :=
    uniform_congr (slab_uniform (dir_bounded hT H.phase (0,1))).re (fun x t ht ↦
      ((dt_real hT H.phase.1 ht x).derivWithin (uniqueDiffOn_Icc hT t ht)).symm)
  have ht := (slab_envelope hT (time_sobolev hT hh)).congr (fun x _ hx ↦ time_eq hT hh.1 hx x)
  have htg (i : Fin 3) := (slab_envelope hT (time_sobolev hT (space_sobolev hT hh i))).congr
    (fun x _ hs ↦ congrFun (dt_jet_eq hT hh.1 i hs) x)
  exact diagonalRate_envelope (slab_uniform H.field) (uniform_dt hT H.field)
    (slab_envelope hT hh) ht (fun i ↦ (slab_uniform (H.velocity i)).re) hy (slab_uniform H.phase).re hθ
    (envelope_dx hT hh) htg

theorem density_dx_envelope {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {h : ℝ³ → ℝ → ℂ}
    (hh : IsSlabSobolev T h) (i : Fin 3) :
    Envelope T 1 (fun x t ↦ dx i (movingDensity c (V · t) (Y · t) (θ · t) (h · t) (h · t)) x) := by
  apply (diagonalRate_envelope (c := c) (slab_uniform H.field) (uniform_dx hT H.field i)
    (slab_envelope hT hh) (envelope_dx hT hh i) (fun j ↦ (slab_uniform (H.velocity j)).re)
    (fun j ↦ uniform_dx_real hT (H.velocity j) i) (slab_uniform H.phase).re (uniform_dx_real hT H.phase i)
    (envelope_dx hT hh) (envelope_dx_dx hT hh i)).congr
  intro x t ht
  exact (dx_diagonal ((smooth_at_time H.field.1 ht).differentiable (by simp))
    ((smooth_velocity H ht).differentiable (by simp)) ((smooth_phase H ht).differentiable (by simp))
    (smooth_at_time hh.1 ht) i x).symm

end GPFilament.Moving
