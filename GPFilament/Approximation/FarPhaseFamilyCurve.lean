/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseModel

/-! # Curve jets with a specified time direction in the parameter space -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FarPhaseFamily

open PhaseKernel FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {K : Set Q} {u : Q} {γ : ℝ → Q → ℝ³}

def tangent (γ : ℝ → Q → ℝ³) (s : ℝ) (p : Q) : ℝ³ := deriv (γ · p) s

def velocity (K : Set Q) (u : Q) (γ : ℝ → Q → ℝ³) (s : ℝ) (p : Q) : ℝ³ :=
  directionWithin (univ ×ˢ K) (0,u) (uncurry γ) (s,p)

structure CurveJets (n : ℕ) (K : Set Q) (u : Q) (γ : ℝ → Q → ℝ³) (C D : ℝ) : Prop where
  position : JetBound (n+1) (univ ×ˢ K) (uncurry γ) C
  rate : JetBound (n+1) (univ ×ˢ K) (uncurry (velocity K u γ)) D

theorem CurveJets.mono {n : ℕ} {C D C' D' : ℝ}
    (h : CurveJets n K u γ C D) (hc : C ≤ C') (hd : D ≤ D') :
    CurveJets n K u γ C' D' :=
  ⟨h.position.mono hc,h.rate.mono hd⟩

theorem curve_value_bound {C : ℝ} {n : ℕ} (h : JetBound n (univ ×ˢ K) (uncurry γ) C)
    (s : ℝ) {p : Q} (hp : p ∈ K) : ‖γ s p‖ ≤ C := by
  have H := h.bound 0 (Nat.zero_le n) (s,p) ⟨mem_univ _,hp⟩
  rwa [norm_iteratedFDerivWithin_zero] at H

theorem curve_smooth_at (hf : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) {p : Q} (hp : p ∈ K) :
    ContDiff ℝ ∞ (γ · p) :=
  contDiffOn_univ.mp (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hs ↦ ⟨hs,hp⟩))

private def freezeS (s : ℝ) : (ℝ³ × Q) →ᴬ[ℝ] (ℝ × Q) :=
  (freezeLeft s).comp (ContinuousLinearMap.snd ℝ ℝ³ Q).toContinuousAffineMap

theorem freeze_jet {n : ℕ} {C : ℝ} (hK : UniqueDiffOn ℝ K)
    (hγ : JetBound n (univ ×ˢ K) (uncurry γ) C)
    (W : Set ℝ³) (hW : IsOpen W) (s : ℝ) :
    JetBound n (W ×ˢ K) (fun p ↦ γ s p.2) C := by
  have H := hγ.affine (freezeS s) (uniqueDiffOn_univ.prod hK) (hW.uniqueDiffOn.prod hK)
    (fun p hp ↦ ⟨mem_univ _,hp.2⟩) (by
      change ‖(ContinuousLinearMap.inr ℝ ℝ Q).comp (ContinuousLinearMap.snd ℝ ℝ³ Q)‖ ≤ 1
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_mul (ContinuousLinearMap.norm_inr_le_one _ _ _) (ContinuousLinearMap.norm_snd_le _ _ _)
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact H.congr (fun _ _ ↦ rfl)

theorem direction_freeze {W : Set ℝ³} (hW : IsOpen W) (hK : UniqueDiffOn ℝ K)
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) (s : ℝ) :
    EqOn (directionWithin (W ×ˢ K) (0,u) (fun p : ℝ³ × Q ↦ γ s p.2))
      (fun p ↦ velocity K u γ s p.2) (W ×ˢ K) := by
  intro p hp
  have h := (hγ.differentiableOn (by simp) (s,p.2) ⟨mem_univ _,hp.2⟩).hasFDerivWithinAt
  have hm : MapsTo (freezeS s) (W ×ˢ K) (univ ×ˢ K) := fun _ hz ↦ ⟨mem_univ _,hz.2⟩
  have H := h.comp p (freezeS s).hasFDerivAt.hasFDerivWithinAt hm
  exact DFunLike.congr_fun (H.fderivWithin ((hW.uniqueDiffOn.prod hK) p hp)) (0,u)

theorem velocity_tangent (hK : UniqueDiffOn ℝ K) (hI : K ⊆ closure (interior K))
    (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K)) :
    EqOn (uncurry (velocity K u (tangent γ))) (uncurry (tangent (velocity K u γ))) (univ ×ˢ K) := by
  let S : Set (ℝ × Q) := univ ×ˢ K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hvel : ContDiffOn ℝ ∞ (uncurry (velocity K u γ)) S :=
    (hγ.fderivWithin hS (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply
      (contDiffOn_const (c := ((0,u):ℝ × Q)))
  have he : EqOn (uncurry (tangent γ)) (directionWithin S (1,0) (uncurry γ)) S :=
    spatial_deriv_eq hK hγ
  intro z hz
  have hi : z ∈ closure (interior S) := by
    change z ∈ closure (interior ((univ : Set ℝ) ×ˢ K))
    rw [interior_prod_eq,interior_univ,closure_prod_eq,closure_univ]
    exact ⟨mem_univ _,hI hz.2⟩
  change directionWithin S (0,u) (uncurry (tangent γ)) z = _
  rw [show uncurry (tangent (velocity K u γ)) z = _ from spatial_deriv_eq hK hvel z hz]
  unfold directionWithin
  rw [fderivWithin_congr he (he hz)]
  exact direction_commute hS hγ hz hi (0,u) (1,0)

theorem CurveJets.frozen {n : ℕ} {C D : ℝ} (hK : UniqueDiffOn ℝ K)
    (hI : K ⊆ closure (interior K)) (h : CurveJets n K u γ C D) {W : Set ℝ³} (hW : IsOpen W) (s : ℝ) :
    DirectionalBounds n (W ×ˢ K) (0,u) (fun p ↦ γ s p.2) (fun _ ↦ C) (fun _ ↦ D) ∧
    DirectionalBounds n (W ×ˢ K) (0,u) (fun p ↦ tangent γ s p.2) (fun _ ↦ C) (fun _ ↦ D) := by
  have h₀ := direction_freeze (u := u) hW hK h.position.smooth s
  have h₁ := direction_freeze (u := u) hW hK (γ := tangent γ) (spatial_deriv_smooth hK h.position.smooth) s
  refine ⟨⟨Bounds.ofJetBound (freeze_jet hK (h.position.of_le_order (by omega)) W hW s),
    (Bounds.ofJetBound (freeze_jet hK (h.rate.of_le_order (by omega)) W hW s)).congr h₀⟩, ?_⟩
  refine ⟨Bounds.ofJetBound (freeze_jet hK (spatial_jetBound hK h.position) W hW s),?_⟩
  exact (Bounds.ofJetBound (freeze_jet hK (spatial_jetBound hK h.rate) W hW s)).congr
    (fun p hp ↦ (h₁ hp).trans (velocity_tangent (u := u) hK hI h.position.smooth (x := (s,p.2)) ⟨mem_univ _,hp.2⟩))

end GPFilament.FarPhaseFamily
