/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceCalculus
import all GPFilament.Wave.KirchhoffFormula
import GPFilament.Wave.Commute
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Spatial and time derivatives on the slab -/

@[expose] public noncomputable section

open Set Function MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "P" => ℝ³ × ℝ
local notation "e" => fun j : Fin 3 ↦ (EuclideanSpace.single j (1:ℝ) : ℝ³)

abbrev rate := slabRate
abbrev dx (j : Fin 3) (f : Field) := slabDeriv f j

def direction (T : ℝ) (v : P) (f : Field) : Field :=
  fun x t ↦ fderivWithin ℝ (uncurry f) (slab T) (x,t) v

theorem smooth_congr {T : ℝ} {f g : Field} (hf : Smooth T f)
    (he : ∀ x t, t ∈ Icc 0 T → g x t = f x t) : Smooth T g :=
  hf.congr (fun p hp ↦ he p.1 p.2 hp.2)

theorem jet_congr {T : ℝ} {f g : Field}
    (he : ∀ x t, t ∈ Icc 0 T → g x t = f x t) (k : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    jet T g k x t = jet T f k x t := by
  have h : EqOn (uncurry g) (uncurry f) (slab T) := fun p hp ↦ he p.1 p.2 hp.2
  exact congrArg norm (iteratedFDerivWithin_congr h ⟨mem_univ _,ht⟩ k)

theorem Weighted.congr {T A : ℝ} {m : ℕ} {f g : Field} {w : ℝ³ → ℝ}
    (h : Weighted T m A w f) (he : ∀ x t, t ∈ Icc 0 T → g x t = f x t) : Weighted T m A w g :=
  ⟨smooth_congr h.1 he,h.2.1,fun k hk x t ht ↦ (jet_congr he k x ht).trans_le (h.2.2 k hk x t ht)⟩

theorem Square.congr {T A : ℝ} {m : ℕ} {f g : Field}
    (h : Square T m A f) (he : ∀ x t, t ∈ Icc 0 T → g x t = f x t) : Square T m A g := by
  refine ⟨smooth_congr h.1 he,h.2.1,fun t ht ↦ ?_⟩
  obtain ⟨H,hi,hb,hh⟩ := h.2.2 t ht
  exact ⟨H,hi,hb,fun k hk x ↦ (jet_congr he k x ht).trans_le (hh k hk x)⟩

theorem direction_smooth {T : ℝ} (hT : 0 < T) (v : P) {f : Field} (hf : Smooth T f) :
    Smooth T (direction T v f) :=
  (hf.fderivWithin (Wave.slab_uniqueDiff hT) (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply contDiffOn_const

theorem dir_jet {T : ℝ} (hT : 0 < T) {v : P} (hv : ‖v‖ ≤ 1) {f : Field} (hf : Smooth T f)
    (k : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) : jet T (direction T v f) k x t ≤ jet T f (k+1) x t := by
  let L := ContinuousLinearMap.apply ℝ ℝ v
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun A ↦ by
    change ‖A v‖ ≤ 1 * ‖A‖
    rw [one_mul]
    exact (A.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg A) hv)
  have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  have hu := Wave.slab_uniqueDiff hT
  have hd := (hf _ hp).fderivWithin_right hu (by simp : (∞:ℕ∞ω)+1 ≤ ∞) hp
  refine (L.norm_iteratedFDerivWithin_comp_left hd hu hp (by simp : (k:ℕ∞ω) ≤ ∞)).trans ?_
  rw [norm_iteratedFDerivWithin_fderivWithin hu hp]
  exact mul_le_of_le_one_left (norm_nonneg _) hL

theorem direction_extension {T : ℝ} (hT : 0 < T) {f g : Field}
    (hg : ContDiff ℝ ∞ (uncurry g)) (he : ∀ x t, t ∈ Icc 0 T → f x t = g x t)
    (v : P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    direction T v f x t = Wave.dir v (uncurry g) (x,t) := by
  unfold direction Wave.dir
  have h : EqOn (uncurry f) (uncurry g) (slab T) := fun p hp ↦ he p.1 p.2 hp.2
  rw [fderivWithin_congr' h ⟨mem_univ _,ht⟩,
    ((hg.differentiable (by simp)) (x,t)).fderivWithin (Wave.slab_uniqueDiff hT _ ⟨mem_univ _,ht⟩)]

theorem rate_direction {T : ℝ} (hT : 0 < T) {f : Field} (hf : Smooth T f)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) : rate T f x t = direction T Wave.temporal f x t := by
  obtain ⟨g,hg,he⟩ := GPFilament.exists_smooth_extension hT hf
  rw [direction_extension hT hg (fun x t ht ↦ (he x t ht).symm) _ _ ht]
  exact (derivWithin_congr (he x) (he x t ht)).symm.trans
    ((Wave.dir_time hg x t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht))

theorem dx_direction {T : ℝ} (hT : 0 < T) {f : Field} (hf : Smooth T f) (i : Fin 3)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) : dx i f x t = direction T (Wave.spatial i) f x t := by
  obtain ⟨g,hg,he⟩ := GPFilament.exists_smooth_extension hT hf
  rw [direction_extension hT hg (fun x t ht ↦ (he x t ht).symm) _ _ ht]
  have hv : (f · t) = (g · t) := funext fun y ↦ (he y t ht).symm
  change fderiv ℝ (f · t) x (e i) = _
  rw [hv]
  exact Wave.dir_space hg x t i

theorem smooth_rate {T : ℝ} (hT : 0 < T) {f : Field} (hf : Smooth T f) : Smooth T (rate T f) :=
  smooth_congr (direction_smooth hT _ hf) (fun x _ ht ↦ rate_direction hT hf x ht)

theorem smooth_dx {T : ℝ} (hT : 0 < T) {f : Field} (hf : Smooth T f) (i : Fin 3) :
    Smooth T (dx i f) :=
  smooth_congr (direction_smooth hT _ hf) (fun x _ ht ↦ dx_direction hT hf i x ht)

theorem Weighted.direction {T A : ℝ} (hT : 0 < T) {v : P} (hv : ‖v‖ ≤ 1) {m : ℕ}
    {f : Field} {w : ℝ³ → ℝ} (h : Weighted T (m+1) A w f) : Weighted T m A w (direction T v f) :=
  ⟨direction_smooth hT _ h.1,h.2.1,fun k hk x t ht ↦
    (dir_jet hT hv h.1 k x ht).trans (h.2.2 (k+1) (by omega) x t ht)⟩

theorem Square.direction {T A : ℝ} (hT : 0 < T) {v : P} (hv : ‖v‖ ≤ 1) {m : ℕ}
    {f : Field} (h : Square T (m+1) A f) : Square T m A (direction T v f) := by
  refine ⟨direction_smooth hT _ h.1,h.2.1,fun t ht ↦ ?_⟩
  obtain ⟨H,hi,hb,hh⟩ := h.2.2 t ht
  exact ⟨H,hi,hb,fun k hk x ↦ (dir_jet hT hv h.1 k x ht).trans (hh (k+1) (by omega) x)⟩

theorem Weighted.rate {T A : ℝ} (hT : 0 < T) {m : ℕ} {f : Field} {w : ℝ³ → ℝ}
    (h : Weighted T (m+1) A w f) : Weighted T m A w (rate T f) :=
  (h.direction hT Wave.norm_temporal.le).congr (fun x _ ht ↦ rate_direction hT h.1 x ht)

theorem Square.rate {T A : ℝ} (hT : 0 < T) {m : ℕ} {f : Field}
    (h : Square T (m+1) A f) : Square T m A (rate T f) :=
  (h.direction hT Wave.norm_temporal.le).congr (fun x _ ht ↦ rate_direction hT h.1 x ht)

theorem Weighted.dx {T A : ℝ} (hT : 0 < T) {m : ℕ} {f : Field} {w : ℝ³ → ℝ}
    (h : Weighted T (m+1) A w f) (i : Fin 3) : Weighted T m A w (dx i f) :=
  (h.direction hT (Wave.norm_spatial i).le).congr (fun x _ ht ↦ dx_direction hT h.1 i x ht)

theorem Square.dx {T A : ℝ} (hT : 0 < T) {m : ℕ} {f : Field}
    (h : Square T (m+1) A f) (i : Fin 3) : Square T m A (dx i f) :=
  (h.direction hT (Wave.norm_spatial i).le).congr (fun x _ ht ↦ dx_direction hT h.1 i x ht)

theorem direction_comm {T : ℝ} (hT : 0 < T) {f : Field} (hf : Smooth T f) (u v : P)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    direction T u (direction T v f) x t = direction T v (direction T u f) x t := by
  obtain ⟨g,hg,he⟩ := GPFilament.exists_smooth_extension hT hf
  let gD (v : P) : Field := fun x t ↦ Wave.dir v (uncurry g) (x,t)
  have hgD (v : P) : ContDiff ℝ ∞ (uncurry (gD v)) := Wave.dir_smooth hg v
  have hD (v : P) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) : direction T v f x t = gD v x t :=
    direction_extension hT hg (fun x t ht ↦ (he x t ht).symm) v x ht
  rw [direction_extension hT (hgD v) (hD v) u x ht, direction_extension hT (hgD u) (hD u) v x ht]
  exact congrFun (Wave.dir_comm hg u v) (x,t)

theorem rate_dx {T : ℝ} (hT : 0 < T) {f : Field} (hf : Smooth T f) (i : Fin 3)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) : rate T (dx i f) x t = dx i (rate T f) x t := by
  rw [rate_direction hT (smooth_dx hT hf i) x ht,dx_direction hT (smooth_rate hT hf) i x ht]
  have hp : (x,t) ∈ slab T := ⟨mem_univ _,ht⟩
  unfold direction
  have hs : EqOn (uncurry (dx i f)) (uncurry (direction T (Wave.spatial i) f)) (slab T) :=
    fun p h ↦ dx_direction hT hf i p.1 h.2
  have ht' : EqOn (uncurry (rate T f)) (uncurry (direction T Wave.temporal f)) (slab T) :=
    fun p h ↦ rate_direction hT hf p.1 h.2
  rw [fderivWithin_congr' hs hp,fderivWithin_congr' ht' hp]
  exact direction_comm hT hf _ _ x ht

theorem time_derivative {T : ℝ} (hT : 0 < T) {f : Field} (hf : Smooth T f)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (f x) (rate T f x t) (Icc 0 T) t := by
  obtain ⟨g,hg,he⟩ := GPFilament.exists_smooth_extension hT hf
  have h := (Wave.dir_time hg x t).hasDerivWithinAt.congr (fun s hs ↦ (he x s hs).symm) (he x t ht).symm
  change HasDerivWithinAt (f x) (derivWithin (f x) (Icc 0 T) t) (Icc 0 T) t
  rw [h.derivWithin (uniqueDiffOn_Icc hT t ht)]
  exact h

theorem rate_congr {T : ℝ} {f g : Field} (he : ∀ x t, t ∈ Icc 0 T → f x t = g x t)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) : rate T f x t = rate T g x t :=
  derivWithin_congr (he x) (he x t ht)

theorem grad_coord (f : Field) (j : Fin 3) (x : ℝ³) (t : ℝ) :
    gradient (f · t) x j = dx j f x t := by
  change (gradient (f · t) x) j = fderiv ℝ (f · t) x (e j)
  calc
    _ = ⟪gradient (f · t) x, e j⟫_ℝ := by rw [EuclideanSpace.inner_single_right]; simp
    _ = _ := inner_gradient_left

theorem lap_eq {T : ℝ} {f : Field} (hf : Smooth T f) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (Δ (f · t)) x = ∑ j : Fin 3, dx j (dx j f) x t := by
  have hs : ContDiff ℝ ∞ (f · t) := contDiffOn_univ.mp
    (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx ↦ ⟨hx,ht⟩))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [EuclideanSpace.basisFun_apply,Wave.jet_step hs]
  simp only [iteratedFDeriv_one_apply,slabDeriv]
  rfl

end GPFilament.FarSource
