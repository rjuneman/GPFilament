/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CycleFamilySmooth
public import GPFilament.Approximation.CycleFinish
public import GPFilament.Approximation.CycleWaveCutoffFamily
public import GPFilament.Approximation.FarSourceFamily

/-! # Exterior identities and phase derivative bounds for the family cycle -/

@[expose] public noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace GPFilament.CycleFamily

open CycleWave FarResidual
open FarSource (Field Smooth)
open FarSourceFamily (onJets_value)

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem family_slab_spatial_bound {V : Set P} {T B : ℝ} {n q : ℕ} {a : P → Field}
    (hV : IsOpen V) (hT : 0 < T) (hB : 0 ≤ B) (ha : IsSmoothSlabFamily V T a)
    (h : ∀ k, 1 ≤ k → k ≤ n+q+1 → ∀ p ∈ V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ k (fun z : P × ℝ³ × ℝ ↦ a z.1 z.2.1 z.2.2)
        (V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 T) p‖ ≤ B) :
    OnJets V q a (fun f ↦ ∀ i, HasSlabBound T n B (slabDeriv f i)) := by
  intro j hj p hp v hv
  apply GPFilament.Cycle.slab_spatial_bound hT hB ((ha.paramJet hV.uniqueDiffOn hT j v).slice hp)
  intro k hk hk' z hz
  exact (norm_iteratedFDerivWithin_paramJet_le ha hV.uniqueDiffOn hT hp z.1 hz.2 j k v hv).trans
    (h (j+k) (by omega) (by omega) _ ⟨hp,hz⟩)

omit [NormedSpace ℝ P] in
theorem slice_field_zero {V : Set P} {T : ℝ} {U : P → ℝ³ → ℝ → ℂ} {χ : P → Field}
    (hz : ∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, U p x t = 0 →
      ∀ᶠ z in 𝓝[V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 T] (p,x,t), χ z.1 z.2.1 z.2.2 = 1)
    {p : P} (hp : p ∈ V) (x : ℝ³) (t : ℝ) (ht : t ∈ Icc 0 T) (h : U p x t = 0) :
    ∀ᶠ q in 𝓝[slab T] (x,t), uncurry (χ p) q = 1 := by
  have hm : Tendsto (fun q : ℝ³ × ℝ ↦ (p,q)) (𝓝[slab T] (x,t))
      (𝓝[V ×ˢ (univ : Set ℝ³) ×ˢ Icc 0 T] (p,x,t)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (fun q hq ↦ ⟨hp,hq⟩)
  exact hm.eventually (hz p hp x t ht h)

set_option maxHeartbeats 1300000 in
theorem family_tail_identity {V : Set P} {L ε T ϱ : ℝ}
    {Γ γ g : ℝ → ℝ × P → ℝ³} {α β a b χ χ₁ ζ H₁ H₂ : P → Field}
    {U : P → ℝ³ → ℝ → ℂ} (hL : 0 < L) (hε : 0 < ε) (hε₁ : ε < 1)
    (hT : 0 < T) (hϱ : 0 < ϱ) :
    let c := scale ε
    (∀ p ∈ V, ContDiffOn ℝ ∞ (uncurry fun s t ↦ Γ s (t,p)) (univ ×ˢ Icc 0 (c*T))) →
    (∀ p ∈ V, ∀ t ∈ Icc 0 (c*T), Periodic (fun s ↦ Γ s (t,p)) L) →
    ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ (Icc 0 T ×ˢ V)) →
    ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ (Icc 0 T ×ˢ V)) →
    (∀ v ∈ Icc 0 T ×ˢ V, Periodic (γ · v) L ∧ Periodic (g · v) L) →
    (∀ p ∈ V, CloseCurves ϱ c T (fun s t ↦ Γ s (t,p)) (fun s t ↦ γ s (t,p)) (fun s t ↦ g s (t,p))) →
    (∀ f ∈ ({α,β,a,b,H₂} : Set (P → Field)), IsSmoothSlabFamily V T f) →
    (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, b p x t = amplitude ε T (H₂ p) (a p) x t) →
    (∀ p ∈ V, IsExteriorWave L T ε (3/4*ϱ) (fun s t ↦ Γ s (t,p)) (fun s t ↦ γ s (t,p)) (α p) (β p) (H₁ p) (H₂ p) (a p)) →
    (∀ p ∈ V, IsExteriorField L T c (2/3*ϱ) (fun s t ↦ Γ s (t,p)) (fun s t ↦ (γ+g) s (t,p)) ((α+a) p) ((β+b) p) (χ p) (U p)) →
    (∀ p ∈ V, ContDiffOn ℝ ∞ (uncurry (cutResidual ε (c*T) (χ p) (U p))) (slab (c*T))) →
    (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, Exterior (fun s t ↦ Γ s (t,p)) c (13/15*ϱ) x t → ζ p x t = 1) →
    (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, χ₁ p x t ≠ 1 → StrictExterior (fun s t ↦ Γ s (t,p)) c (13/15*ϱ) x t) →
    let W : P → ℝ³ → ℝ → ℝ³ := fun p x t ↦ ζ p x t • velocity L (fun s t ↦ γ s (t,p)) x t
    let Φ : P → Field := fun p x t ↦ ζ p x t * increment L (fun s t ↦ γ s (t,p)) (fun s t ↦ g s (t,p)) x t
    IsSmoothSlabFamily V T Φ →
    ∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, χ₁ p x t ≠ 1 →
      source ε T c (χ p) (U p) x t = farSource ε T (W p) (α p) (β p) (a p) (b p) (Φ p) x t ∧
        imagResidual ε T c (χ p) (U p) x t = farImag ε T (W p) (α p) (β p) (a p) (b p) (Φ p) x t := by
  intro c hΓ hpΓ hγ hg hper hClose hSm hAmp hOld hExt hRes hFar hNear W Φ hΦ p hp x t ht hx
  have hα := (hSm α (by simp)).slice hp
  have hβ := (hSm β (by simp)).slice hp
  have ha := (hSm a (by simp)).slice hp
  have hb := (hSm b (by simp)).slice hp
  have hsm (f : Field) (hf : f ∈ ({α p,β p,a p,H₂ p} : Set Field)) : Smooth T f := by
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    exacts [hα,hβ,ha,(hSm H₂ (by simp)).slice hp]
  have hper' (t : ℝ) (ht : t ∈ Icc 0 T) := hper (t,p) ⟨ht,hp⟩
  have hγ' := family_slab_slice hγ hp
  have hg' := family_slab_slice hg hp
  have hre := exterior_cut_residual hL hε hε₁ hT hϱ (hΓ p hp) (hpΓ p hp) hγ' hg'
    hper' (hClose p hp) hsm (hAmp p hp) (hOld p hp) (hExt p hp)
  exact far_tail_identity hL (scale_pos hε hε₁) hT hϱ (hΓ p hp) (hpΓ p hp) hγ' hg' hper'
    (hClose p hp) hα hβ ha hb (hExt p hp) (hRes p hp) (hFar p hp) hre (hΦ.slice hp) x t ht (hNear p hp x t ht hx)

end GPFilament.CycleFamily

end
