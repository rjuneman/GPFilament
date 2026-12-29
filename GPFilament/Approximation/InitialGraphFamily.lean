/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InitialGraphFamilyCoordinates
public import GPFilament.Approximation.InitialGraphFamilyInverse
public import GPFilament.Approximation.InitialGraphFamilyNormalize
public import GPFilament.Approximation.InitialGraphFamilyLaw

public import GPFilament.Approximation.InitialGraphFamilySmall

/-! # Initial curves in the reference graph chart -/

@[expose] public noncomputable section

open Set Function MeasureTheory ContinuousLinearMap
open scoped ContDiff

namespace GPFilament

open InitialGraphFamily PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A11: the curves near the reference curve are graphs over it. The curve `b.c + ε h(·, p)`, in the parametrisation of constant speed, is a graph with the bounds of `IsInitialGraph`, smooth in the parameter. -/
theorem initial_graph_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {L 𝔞 ρ₁ : ℝ} (hL : 0 < L) (hρ₁ : 0 < ρ₁) {b : Background} (hb : b.IsSmooth L 𝔞) (Mh : ℕ → ℝ) :
    ∃ Mg : ℕ → ℝ, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {V : Set P} {h : ℝ → P → ℝ³}, IsOpen V → Convex ℝ V → (∀ p ∈ V, Periodic (h · p) L) → (∀ n, IsBoundedFamily n Mh V h) →
      ∃ (g : ℝ → P → ℝ² × ℝ) (gₜ : ℝ → P → ℝ) (lam : P → ℝ), IsInitialGraph L Mg ε V g ∧ ∀ p ∈ V, b.IsChart L ρ₁ (fun s ↦ (g s p).1) (g 0 p).2 (gₜ · p) (lam p) ∧
        IsReparametrisation L (fun s ↦ b.c s + ε • h s p) (b.graph (fun s ↦ (g s p).1) (gₜ · p)) := by
  obtain ⟨k₀,a,ha,hGraph⟩ :=
    initial_graph_family_small (P := P) hL hρ₁ hb 0 (a_g := 1) zero_lt_one
  obtain ⟨Mg,hGraph⟩ := hGraph Mh
  obtain ⟨B,hB,hBounds⟩ := boundedFamily_jetBound (H := P) (E := ℝ³) k₀ Mh
  let ε₀ := min 1 (a/(1+B))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (div_pos ha (by positivity))
  refine ⟨Mg,ε₀,hε₀,?_⟩
  intro ε he V h hV hVc hp hh
  have he₁ : ε ≤ 1 := he.2.le.trans (min_le_left _ _)
  have heB : ε*B ≤ a := by
    have H := (le_div_iff₀ (show 0 < 1+B by positivity)).mp
      (he.2.le.trans (min_le_right _ _ : ε₀ ≤ a/(1+B)))
    linarith only [H,he.1.le]
  have hsmall : IsBoundedFamily k₀ (fun _ ↦ a) V (fun s p ↦ ε • h s p) := by
    have H := scale_bound (hBounds (hh k₀)) (uniqueDiffOn_univ.prod hV.uniqueDiffOn) ε
    rw [abs_of_pos he.1] at H
    exact ⟨H.smooth,fun j hj p hp ↦ (H.bound j hj p hp).trans heB⟩
  obtain ⟨g,gₜ,lam,hg,hChart⟩ := hGraph ε ⟨he.1,he₁⟩ hV hVc hp hsmall hh
  exact ⟨g,gₜ,lam,⟨hg.shape,hg.bound⟩,hChart⟩

end GPFilament

end
