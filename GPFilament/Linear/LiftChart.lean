/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftTube
import GPFilament.Approximation.TransferSymbolInverse
import GPFilament.Phase.Derivatives
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! # Smooth coordinates for the moving tube on the closed slab -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftGeometry

open Exterior TransferSymbol PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

abbrev pt (B : FilamentData) (p : Q × ℝ) : ℝ³ :=
  B.point p.2 p.1.1 p.1.2

theorem curve_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ B.curve p.2 p.1) (univ ×ˢ Icc 0 B.T) :=
  (H.frameSmooth B.γ (by simp)).const_smul _

theorem point_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) :
    ContDiffOn ℝ ∞ (pt B) (univ ×ˢ Icc 0 B.T) := by
  let A (p : Q × ℝ) := (p.1.1,p.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.fst.prodMk contDiff_snd
  have hm : MapsTo A ((univ : Set Q) ×ˢ Icc 0 B.T) (univ ×ˢ Icc 0 B.T) :=
    fun p hp ↦ ⟨mem_univ _,hp.2⟩
  have hγ := (curve_smooth H).comp hA.contDiffOn hm
  have h₁ := (H.frameSmooth B.e₁ (by simp)).comp hA.contDiffOn hm
  have h₂ := (H.frameSmooth B.e₂ (by simp)).comp hA.contDiffOn hm
  have hz (i : Fin 2) : ContDiff ℝ ∞ (fun p : Q × ℝ ↦ p.1.2 i) :=
    (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_fst.snd
  exact (hγ.add ((hz 0).contDiffOn.smul h₁)).add ((hz 1).contDiffOn.smul h₂)

theorem spatial_derivative {K : ℝ} {B : FilamentData} (H : IsMovingTube K B)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (x v : ℝ³) :
    fderiv ℝ (B.V · t) x v =
      fderivWithin ℝ (uncurry B.V) (univ ×ˢ Icc 0 B.T) (x,t) (v,0) := by
  have hd := ((H.fieldSmooth (x,t) ⟨mem_univ _,ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hl := hasFDerivAt_prodMk_left (𝕜 := ℝ) x t
  have hm : MapsTo (fun y : ℝ³ ↦ (y,t)) univ (univ ×ˢ Icc 0 B.T) :=
    fun _ _ ↦ ⟨mem_univ _,ht⟩
  have h := ((hd.comp x hl.hasFDerivWithinAt hm).hasFDerivAt (by simp)).fderiv
  exact DFunLike.congr_fun h v

theorem differential_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ fderiv ℝ (B.V · p.2) p.1) (univ ×ˢ Icc 0 B.T) := by
  let L := (compL ℝ ℝ³ (ℝ³ × ℝ) ℂ).flip (inl ℝ ℝ³ ℝ)
  have hS : UniqueDiffOn ℝ ((univ : Set ℝ³) ×ˢ Icc 0 B.T) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc H.positive.2.1)
  apply (L.contDiff.comp_contDiffOn (H.fieldSmooth.fderivWithin hS (by simp))).congr
  intro p hp
  ext v
  exact spatial_derivative H hp.2 p.1 v

theorem fixed_fiber_equiv {K : ℝ} {B : FilamentData} (H : IsMovingTube K B)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < 2*B.R) :
    ∃ e : Q ≃L[ℝ] ℝ³,
      fderiv ℝ (fun p : Q ↦ B.point t p.1 p.2) (s,y) = (e : Q →L[ℝ] ℝ³) := by
  obtain ⟨I,hI,hx,he⟩ := tubePoint_local_inverse (large_tube H ht) s hy
  let G (p : Q) := B.point t p.1 p.2
  let x := G (s,y)
  change I x = (s,y) at hx
  have hG : ContDiff ℝ ∞ G := tubePoint_smooth (H.tubes t ht).framed
  have hd' : HasFDerivAt G (fderiv ℝ G (s,y)) (I x) := by
    rw [hx]
    exact (hG.differentiable (by simp) _).hasFDerivAt
  have hd := hd'.comp x (hI.differentiableAt (by simp)).hasFDerivAt
  have he' : G ∘ I =ᶠ[𝓝 x] id := he
  have hD := (hd.congr_of_eventuallyEq he'.symm).fderiv
  rw [fderiv_id] at hD
  have hsur : Surjective (fderiv ℝ G (s,y)) :=
    fun u ↦ ⟨fderiv ℝ I x u,DFunLike.congr_fun hD.symm u⟩
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ G (s,y)).toLinearMap) (by simp [Module.finrank_prod])).mpr hsur
  exact ⟨(LinearEquiv.ofBijective (fderiv ℝ G (s,y)).toLinearMap ⟨hinj,hsur⟩).toContinuousLinearEquiv,rfl⟩

set_option maxHeartbeats 850000 in
theorem moving_inverse {K : ℝ} {B : FilamentData} (H : IsMovingTube K B)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < B.R) :
    ∃ O : Set (ℝ³ × ℝ), IsOpen O ∧ (B.point t s y,t) ∈ O ∧
      ∃ I : ℝ³ × ℝ → Q × ℝ, I (B.point t s y,t) = ((s,y),t) ∧
        ContDiffOn ℝ ∞ I (O ∩ univ ×ˢ Icc 0 B.T) ∧
        ∀ x ∈ O ∩ univ ×ˢ Icc 0 B.T, ‖(I x).1.2‖ < B.R ∧
          (B.point x.2 (I x).1.1 (I x).1.2) = x.1 := by
  let a := (s,y)
  let r := (B.R-‖y‖)/2
  let U := ball a r
  let Kt := Icc 0 B.T
  let S := (univ : Set Q) ×ˢ Kt
  let C := closedBall a r ×ˢ Kt
  have hr : 0 < r := half_pos (sub_pos.mpr hy)
  have hC : IsCompact C := (isCompact_closedBall _ _).prod isCompact_Icc
  have hCS : C ⊆ S := fun p hp ↦ ⟨mem_univ _,hp.2⟩
  have hUC : U ×ˢ Kt ⊆ C := prod_mono_left ball_subset_closedBall
  have hKu : UniqueDiffOn ℝ Kt := uniqueDiffOn_Icc H.positive.2.1
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hG := point_smooth H
  have hcR (p : Q × ℝ) (hp : p ∈ C) : ‖p.1.2‖ < B.R := by
    have H₁ : ‖p.1-a‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hp.1
    have H₂ := (norm_snd_le (p.1-a)).trans H₁
    have H₃ : ‖p.1.2‖ ≤ ‖p.1.2-y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (p.1.2-y) y
    change ‖p.1.2-y‖ ≤ r at H₂
    dsimp [r] at H₂
    linarith
  let D := fderivWithin ℝ (pt B) S
  let A (p : Q × ℝ) := (D p).comp (inl ℝ Q ℝ)
  have hD := hG.fderivWithin hSu (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  have hA : ContinuousOn A C :=
    ((compL ℝ Q (Q × ℝ) ℝ³).flip (inl ℝ Q ℝ)).continuous.comp_continuousOn (hD.continuousOn.mono hCS)
  have hEq (p : Q × ℝ) (hp : p ∈ S) :
      A p = fderiv ℝ (fun q : Q ↦ B.point p.2 q.1 q.2) p.1 := by
    have h := ((hG p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp p.1
      (hasFDerivAt_prodMk_left p.1 p.2).hasFDerivWithinAt
      (show MapsTo (fun q : Q ↦ (q,p.2)) univ S from fun _ _ ↦ ⟨mem_univ _,hp.2⟩)
    exact (h.hasFDerivAt (by simp)).fderiv.symm
  have hE (p : Q × ℝ) (hp : p ∈ C) : ∃ e : Q ≃L[ℝ] ℝ³, A p = (e : Q →L[ℝ] ℝ³) := by
    rw [hEq p (hCS hp)]
    exact fixed_fiber_equiv H hp.2 p.1.1 ((hcR p hp).trans (by linarith [radius_pos H]))
  have hInv : ContinuousOn (fun p ↦ (A p).inverse) C := by
    let E := range ((↑) : (Q ≃L[ℝ] ℝ³) → Q →L[ℝ] ℝ³)
    have hcont : ContinuousOn (ContinuousLinearMap.inverse : (Q →L[ℝ] ℝ³) → ℝ³ →L[ℝ] Q) E := by
      rintro _ ⟨e,rfl⟩
      exact (contDiffAt_map_inverse e (n := (1:ℕ∞ω))).continuousAt.continuousWithinAt
    exact hcont.comp hA (fun p hp ↦ by
      obtain ⟨e,he⟩ := hE p hp
      exact ⟨e,he.symm⟩)
  obtain ⟨D₀,hD₀⟩ := hC.exists_bound_of_continuousOn hInv
  obtain ⟨B₀,hB₀⟩ := hC.exists_bound_of_continuousOn (hG.continuousOn.mono hCS)
  obtain ⟨B₁,hB₁⟩ := hC.exists_bound_of_continuousOn (hD.continuousOn.mono hCS)
  let N := max 0 (max B₀ B₁)
  have hN : 0 ≤ N := le_max_left _ _
  obtain ⟨_,_,hi⟩ := local_inverse_jet (H := Q) (X := ℝ³) (P := ℝ) 0 (D := D₀) hN
  have hUS := hUC.trans hCS
  have hSets (p : Q × ℝ) (hp : p ∈ U ×ˢ Kt) : U ×ˢ Kt =ᶠ[𝓝 p] S := by
    filter_upwards [(continuous_fst.tendsto p) (isOpen_ball.mem_nhds hp.1)] with q hq
    exact ⟨fun h ↦ hUS h,fun h ↦ ⟨hq,h.2⟩⟩
  have hJ : JetBound 1 (U ×ˢ Kt) (pt B) N := by
    refine ⟨hN,hG.mono hUS,?_⟩
    intro i hi p hp
    rw [iteratedFDerivWithin_congr_set (hSets p hp)]
    interval_cases i
    · rw [norm_iteratedFDerivWithin_zero]
      exact (hB₀ p (hUC hp)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [norm_iteratedFDerivWithin_one (pt B) (hSu p (hUS hp))]
      exact (hB₁ p (hUC hp)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hF (p : Q × ℝ) (hp : p ∈ U ×ˢ Kt) :
      ∃ e : Q ≃L[ℝ] ℝ³, fiberDeriv (pt B) U Kt p = (e : Q →L[ℝ] ℝ³) ∧
        ‖(e.symm : ℝ³ →L[ℝ] Q)‖ ≤ D₀ := by
    obtain ⟨e,he⟩ := hE p (hUC hp)
    refine ⟨e,?_,?_⟩
    · unfold fiberDeriv
      rw [fderivWithin_congr_set (hSets p hp)]
      exact he
    · simpa only [he,inverse_equiv] using hD₀ p (hUC hp)
  obtain ⟨O,hO,hx,I,hi,hmap,hs,hh,_⟩ := hi isOpen_ball (convex_ball _ _) (convex_Icc _ _)
    hKu (mem_ball_self hr) ht hJ hF
  refine ⟨O,hO,hx,I,hi,hs,fun x hx ↦ ⟨hcR (I x) (hUC (hmap hx)),?_⟩⟩
  have htime := congrArg Prod.snd (hh x hx)
  have hpoint := congrArg Prod.fst (hh x hx)
  change (I x).2 = x.2 at htime
  change B.point (I x).2 (I x).1.1 (I x).1.2 = x.1 at hpoint
  rwa [htime] at hpoint

end GPFilament.LiftGeometry

end
