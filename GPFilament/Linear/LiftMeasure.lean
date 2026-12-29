/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftSmooth
import GPFilament.Phase.Derivatives
import all GPFilament.Wave.FamilyIntegral
import GPFilament.Linear.ExteriorIntegral

/-! # Smoothness and periodicity of the lift measurements -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory Filter
open scoped ContDiff InnerProductSpace Interval Matrix

namespace GPFilament.LiftGeometry

open Exterior PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "J" => ℝ × ℝ

theorem area_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) :
    ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ B.area p.2 p.1.1 p.1.2) (univ ×ˢ Icc 0 B.T) := by
  let S := (univ : Set Q) ×ˢ Icc 0 B.T
  let A (p : Q × ℝ) : J := (p.1.1,p.2)
  let c (s t : ℝ) := B.curve t s
  let F (s t : ℝ) := deriv (c · t) s
  let G (s t : ℝ) := deriv (F · t) s
  have hu := uniqueDiffOn_Icc H.positive.2.1
  have hc : ContDiffOn ℝ ∞ (uncurry c) (univ ×ˢ Icc 0 B.T) := curve_smooth H
  have hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 B.T) := spatial_deriv_smooth hu hc
  have hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ Icc 0 B.T) := spatial_deriv_smooth hu hF
  have hA : ContDiff ℝ ∞ A := contDiff_fst.fst.prodMk contDiff_snd
  have hm : MapsTo A S (univ ×ˢ Icc 0 B.T) := fun _ h ↦ ⟨mem_univ _,h.2⟩
  let l (p : Q × ℝ) := ‖F p.1.1 p.2‖
  have hl (p : Q × ℝ) (hp : p ∈ S) : l p = speed B.γ p.2 / B.ε :=
    (H.tubes p.2 hp.2).framed.speed p.1.1
  have hlp (p : Q × ℝ) (hp : p ∈ S) : 0 < l p := by
    rw [hl p hp]
    exact (H.tubes p.2 hp.2).framed.pos
  have hls : ContDiffOn ℝ ∞ l S :=
    (hF.comp hA.contDiffOn hm).norm ℝ (fun p hp ↦ norm_ne_zero_iff.mp (hlp p hp).ne')
  have hs : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ speed B.γ p.2) S := by
    refine (hls.const_smul B.ε).congr (fun p hp ↦ ?_)
    change speed B.γ p.2 = B.ε*l p
    rw [hl p hp]
    field_simp [H.positive.2.2.1.ne']
  have hG' := hG.comp hA.contDiffOn hm
  have h₁ := (H.frameSmooth B.e₁ (by simp)).comp hA.contDiffOn hm
  have h₂ := (H.frameSmooth B.e₂ (by simp)).comp hA.contDiffOn hm
  have hj (i : Fin 2) : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ p.1.2 i) S :=
    ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_fst.snd).contDiffOn
  have hk₁ := (hG'.inner ℝ h₁).div (hls.pow 2) (fun p hp ↦ pow_ne_zero _ (hlp p hp).ne')
  have hk₂ := (hG'.inner ℝ h₂).div (hls.pow 2) (fun p hp ↦ pow_ne_zero _ (hlp p hp).ne')
  refine (hs.mul ((contDiffOn_const (c := (1:ℝ))).sub ((hk₁.mul (hj 0)).add (hk₂.mul (hj 1))))).congr (fun p hp ↦ ?_)
  simp only [FilamentData.area,tubeFactor,normalCurvature,PiLp.inner_apply,Fin.sum_univ_two,
    Real.inner_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.div_apply, Function.comp_apply,Function.uncurry,A,G,F,c,hl p hp]

theorem area_periodic {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) {t : ℝ}
    (ht : t ∈ Icc 0 B.T) (y : ℝ²) : Periodic (B.area t · y) B.L := by
  have hp := (H.tubes t ht).periodic
  have pd {g : ℝ → ℝ³} (hg : Periodic g B.L) : Periodic (deriv g) B.L :=
    fun s ↦ (deriv_comp_add_const g B.L s).symm.trans (congrArg (fun f ↦ deriv f s) (funext hg))
  have hd : Periodic (deriv (deriv (B.curve t))) B.L := pd (pd hp.1)
  intro s
  simp only [FilamentData.area,tubeFactor,normalCurvature,hd s,hp.2.1 s,hp.2.2 s]

theorem translation_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ B.translation p.2 j p.1.1 p.1.2) (univ ×ˢ Icc 0 B.T) := by
  let S := (univ : Set Q) ×ˢ Icc 0 B.T
  let A (p : Q × ℝ) : J := (p.1.1,p.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.fst.prodMk contDiff_snd
  have hm : MapsTo A S (univ ×ˢ Icc 0 B.T) := fun p hp ↦ ⟨mem_univ _,hp.2⟩
  let F (p : Q × ℝ) := (pt B p,p.2)
  have hF : ContDiffOn ℝ ∞ F S := (point_smooth H).prodMk contDiffOn_snd
  have hFM : MapsTo F S (univ ×ˢ Icc 0 B.T) := fun _ hp ↦ ⟨mem_univ _,hp.2⟩
  have hn : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ B.normalVector p.2
      (EuclideanSpace.single j 1) p.1.1) S :=
    (((H.frameSmooth B.e₁ (by simp)).comp hA.contDiffOn hm).const_smul _).add
      (((H.frameSmooth B.e₂ (by simp)).comp hA.contDiffOn hm).const_smul _)
  have hχ : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ (matchingCutoff (B.R/4) p.1.2 : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
    ((Matching.cutoff_smooth (B.R/4)).comp_contDiffOn contDiffOn_fst.snd)
  exact hχ.mul (((differential_smooth H).comp hF hFM).clm_apply hn)

theorem translation_periodic {K : ℝ} {B : FilamentData} (H : IsMovingTube K B)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (j : Fin 2) (y : ℝ²) :
    Periodic (fun s ↦ B.translation t j s y) B.L := by
  intro s
  have hp : B.point t (s+B.L) y = B.point t s y := tubePoint_periodic (H.tubes t ht) y s
  have hper : Periodic (fun _ : ℝ ↦ EuclideanSpace.single j (1:ℝ)) B.L := fun _ ↦ rfl
  have hn := normal_periodic H ht hper s
  change B.normalVector t (EuclideanSpace.single j 1) (s+B.L) =
    B.normalVector t (EuclideanSpace.single j 1) s at hn
  simp only [FilamentData.translation,hp,hn]

theorem integrate_disc {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : J → ℝ² → E}
    (hf : ContDiffOn ℝ ∞ (uncurry f) ((univ ×ˢ Icc 0 T) ×ˢ closedBall 0 R)) :
    ContDiffOn ℝ ∞ (fun p ↦ ∫ y in ball 0 R, f p y) (univ ×ˢ Icc 0 T) := by
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc 0 T) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hc : Convex ℝ ((univ : Set ℝ) ×ˢ Icc 0 T) := convex_univ.prod (convex_Icc _ _)
  have hD : UniqueDiffOn ℝ (closedBall (0:ℝ²) R) := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ hR.ne']
    exact ⟨0,mem_ball_self hR⟩)
  exact Wave.smooth_setIntegral_within hc hS (isCompact_closedBall _ _) hD ball_subset_closedBall hf

end GPFilament.LiftGeometry

end
