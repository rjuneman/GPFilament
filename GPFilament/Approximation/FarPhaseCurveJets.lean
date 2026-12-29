/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseDirections

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FarPhase

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev slab (T : ℝ) : Set (ℝ³ × ℝ) := univ ×ˢ Icc 0 T

def timeRate (T : ℝ) (γ : ℝ → ℝ → ℝ³) (s t : ℝ) := derivWithin (γ s) (Icc 0 T) t
def tangent (γ : ℝ → ℝ → ℝ³) (s t : ℝ) := deriv (γ · t) s

theorem space_slice {T : ℝ} (hT : 0 < T) {W : Set ℝ³} (_hW : IsOpen W)
    {f : ℝ³ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (W ×ˢ Icc 0 T))
    {x : ℝ³} (hx : x ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T) (v : ℝ³) :
    fderiv ℝ (f · t) x v =
      directionWithin (W ×ˢ Icc 0 T) (v,0) (uncurry f) (x,t) := by
  rw [← fderivWithin_of_mem_nhds (_hW.mem_nhds hx)]
  exact direction_slice _hW.uniqueDiffOn (uniqueDiffOn_Icc hT) hf hx ht v

theorem time_slice_open {T : ℝ} (hT : 0 < T) {W : Set ℝ³} (_hW : IsOpen W)
    {f : ℝ³ → ℝ → ℝ} (hf : ContDiffOn ℝ ∞ (uncurry f) (W ×ˢ Icc 0 T))
    {x : ℝ³} (hx : x ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    derivWithin (f x) (Icc 0 T) t = directionWithin (W ×ˢ Icc 0 T) (0,1) (uncurry f) (x,t) := by
  let A := freezeLeft (J := ℝ) x
  have hm : MapsTo A (Icc 0 T) (W ×ˢ Icc 0 T) := fun _ hz ↦ ⟨hx,hz⟩
  have hd := (hf.differentiableOn (by simp) (x,t) ⟨hx,ht⟩).hasFDerivWithinAt
  have he := (hd.comp t A.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (uniqueDiffOn_Icc hT t ht)
  exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) he

theorem time_tangent {T : ℝ} (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T)) :
    EqOn (uncurry (timeRate T (tangent γ))) (uncurry (tangent (timeRate T γ))) (univ ×ˢ Icc 0 T) := by
  let S : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  have hK := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have ht := spatial_deriv_smooth hK hγ
  have htime : ContDiffOn ℝ ∞ (uncurry (timeRate T γ)) S := by
    have H := (hγ.fderivWithin hS (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := ((0,1):ℝ × ℝ)))
    exact H.congr (fun z hz ↦ time_slice hT hγ hz.2 z.1)
  have he : EqOn (uncurry (timeRate T γ)) (directionWithin S (0,1) (uncurry γ)) S :=
    fun z hz ↦ time_slice hT hγ hz.2 z.1
  have he' : EqOn (uncurry (tangent γ)) (directionWithin S (1,0) (uncurry γ)) S :=
    spatial_deriv_eq hK hγ
  intro z hz
  have hi : z ∈ closure (interior S) := by
    change z ∈ closure (interior ((univ : Set ℝ) ×ˢ Icc 0 T))
    rw [interior_prod_eq,interior_univ,interior_Icc,closure_prod_eq,closure_univ,closure_Ioo hT.ne]
    exact hz
  change derivWithin (tangent γ z.1) (Icc 0 T) z.2 = deriv (timeRate T γ · z.2) z.1
  rw [time_slice hT ht hz.2,spatial_deriv_eq hK htime z hz]
  unfold directionWithin
  rw [fderivWithin_congr he' (he' hz),fderivWithin_congr he (he hz)]
  exact direction_commute hS hγ hz hi (0,1) (1,0)

structure CurveJets (n : ℕ) (T : ℝ) (γ : ℝ → ℝ → ℝ³) (C D : ℝ) : Prop where
  position : JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry γ) C
  velocity : JetBound (n+1) (univ ×ˢ Icc 0 T) (uncurry (timeRate T γ)) D

theorem curveJets (n : ℕ) {T C D : ℝ} (_hT : 0 < T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {γ : ℝ → ℝ → ℝ³}
    (hγ : IsBoundedFamily (n+1) (fun _ ↦ C) (Icc 0 T) γ)
    (ht : IsBoundedFamily (n+1) (fun _ ↦ D) (Icc 0 T) (timeRate T γ)) :
    CurveJets n T γ C D :=
  ⟨⟨hC,hγ.smooth,hγ.bound⟩,⟨hD,ht.smooth,ht.bound⟩⟩

theorem CurveJets.mono {n : ℕ} {T C D C' D' : ℝ} {γ : ℝ → ℝ → ℝ³}
    (h : CurveJets n T γ C D) (hc : C ≤ C') (hd : D ≤ D') :
    CurveJets n T γ C' D' :=
  ⟨h.position.mono hc,h.velocity.mono hd⟩

theorem curve_value_bound {T C : ℝ} {n : ℕ} {γ : ℝ → ℝ → ℝ³}
    (h : JetBound n (univ ×ˢ Icc 0 T) (uncurry γ) C)
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) : ‖γ s t‖ ≤ C := by
  have H := h.bound 0 (Nat.zero_le n) (s,t) ⟨mem_univ _,ht⟩
  rw [norm_iteratedFDerivWithin_zero] at H
  exact H

theorem CurveJets.of_le_order {n k : ℕ} {T C D : ℝ} {γ : ℝ → ℝ → ℝ³}
    (h : CurveJets n T γ C D) (hk : k ≤ n) : CurveJets k T γ C D :=
  ⟨h.position.of_le_order (Nat.succ_le_succ hk),h.velocity.of_le_order (Nat.succ_le_succ hk)⟩

private def freezeS (s : ℝ) : (ℝ³ × ℝ) →ᴬ[ℝ] (ℝ × ℝ) :=
  (freezeLeft s).comp (ContinuousLinearMap.snd ℝ ℝ³ ℝ).toContinuousAffineMap

theorem freeze_jet {n : ℕ} {T C : ℝ} (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (hγ : JetBound n (univ ×ˢ Icc 0 T) (uncurry γ) C)
    (W : Set ℝ³) (hW : IsOpen W) (s : ℝ) :
    JetBound n (W ×ˢ Icc 0 T) (fun p ↦ γ s p.2) C := by
  have hK := uniqueDiffOn_Icc hT
  have H := hγ.affine (freezeS s) (uniqueDiffOn_univ.prod hK) (hW.uniqueDiffOn.prod hK)
    (fun p hp ↦ ⟨mem_univ _,hp.2⟩) (by
      change ‖(ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ³ ℝ)‖ ≤ 1
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_mul ((by exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp)) (ContinuousLinearMap.norm_snd_le _ _ _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact H.congr (fun _ _ ↦ rfl)

theorem direction_time_on {T : ℝ} (hT : 0 < T) {W : Set ℝ³} (hW : IsOpen W) {γ : ℝ → ℝ → ℝ³}
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T)) (s : ℝ) :
    EqOn (directionWithin (W ×ˢ Icc 0 T) (0,1) (fun p : ℝ³ × ℝ ↦ γ s p.2))
      (fun p ↦ timeRate T γ s p.2) (W ×ˢ Icc 0 T) := by
  intro p hp
  have h := (hγ.differentiableOn (by simp) (s,p.2) ⟨mem_univ _,hp.2⟩).hasFDerivWithinAt
  have hm : MapsTo (freezeS s) (W ×ˢ Icc 0 T) (univ ×ˢ Icc 0 T) := fun _ hz ↦ ⟨mem_univ _,hz.2⟩
  have H := h.comp p (freezeS s).hasFDerivAt.hasFDerivWithinAt hm
  have hd := H.fderivWithin ((hW.uniqueDiffOn.prod (uniqueDiffOn_Icc hT)) p hp)
  have E := DFunLike.congr_fun hd ((0,1):ℝ³ × ℝ)
  change _ = derivWithin (γ s) (Icc 0 T) p.2
  rw [time_slice hT hγ hp.2]
  exact E

theorem CurveJets.frozen {n : ℕ} {T C D : ℝ} (hT : 0 < T) {γ : ℝ → ℝ → ℝ³}
    (h : CurveJets n T γ C D) {W : Set ℝ³} (hW : IsOpen W) (s : ℝ) :
    DirectionalBounds n (W ×ˢ Icc 0 T) (0,1) (fun p ↦ γ s p.2) (fun _ ↦ C) (fun _ ↦ D) ∧
    DirectionalBounds n (W ×ˢ Icc 0 T) (0,1) (fun p ↦ tangent γ s p.2) (fun _ ↦ C) (fun _ ↦ D) := by
  have hK := uniqueDiffOn_Icc hT
  have h₀ := direction_time_on hT hW h.position.smooth s
  have h₁ := direction_time_on hT hW (γ := tangent γ) (spatial_deriv_smooth hK h.position.smooth) s
  refine ⟨⟨Bounds.ofJetBound (freeze_jet hT (h.position.of_le_order (by omega)) W hW s),
    (Bounds.ofJetBound (freeze_jet hT (h.velocity.of_le_order (by omega)) W hW s)).congr h₀⟩, ?_⟩
  refine ⟨Bounds.ofJetBound (freeze_jet hT (spatial_jetBound hK h.position) W hW s),?_⟩
  exact (Bounds.ofJetBound (freeze_jet hT (spatial_jetBound hK h.velocity) W hW s)).congr
    (fun p hp ↦ (h₁ hp).trans (time_tangent hT h.position.smooth (x := (s,p.2)) ⟨mem_univ _,hp.2⟩))

end GPFilament.FarPhase
