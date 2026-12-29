/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilySplit

/-! # The far wave source for a family of curves -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open FarSourceFamily
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A11: `far_source` for a family. All functions depend on the parameter, and the bounds hold for the derivatives in the parameter up to the order `q`. -/
theorem far_source_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (m q : ℕ) : ∃ (n : ℕ) (C : ℝ), ∀ {V : Set P} {ε T G A B β₀ : ℝ} {W : P → ℝ³ → ℝ → ℝ³} {α β a b Φ D R : P → ℝ³ → ℝ → ℝ},
    IsOpen V → Convex ℝ V → 0 < ε → ε ≤ 1 → 0 < T → 1 ≤ G → ε * G ≤ 1 → 0 ≤ A → A ≤ ε → B ≤ ε ^ 2 * G → B ≤ A * G → β₀ ≤ ε ^ 2 * G → β₀ * B ≤ ε ^ 3 * A * G →
      (∀ i, IsSmoothSlabFamily V T (fun p x t ↦ W p x t i)) → (∀ f ∈ ({α, β, a, b, Φ, R} : Set (P → ℝ³ → ℝ → ℝ)), IsSmoothSlabFamily V T f) →
      (∀ i, OnJets V q (fun p x t ↦ W p x t i) (HasCubicDecay T (m + 4) G)) → OnJets V q α (fun f ↦ ∀ i, HasSlabBound T (m + 4) (ε * G) (slabDeriv f i)) → OnJets V q β (HasSlabBound T (m + 4) β₀) →
      OnJets V q a (fun f ↦ (∀ i, HasSlabBound T (m + 4) A (slabDeriv f i) ∧ HasSobolevBound T (m + 4) A (slabDeriv f i)) ∧ HasSlabBound T (m + 4) A (slabRate T f) ∧ HasSobolevBound T (m + 4) A (slabRate T f)) →
      OnJets V q b (fun f ↦ HasSlabBound T (m + 4) B f ∧ HasSobolevBound T (m + 4) B f ∧ HasSlabBound T (m + 4) (ε * A * G) (slabRate T f) ∧ HasSobolevBound T (m + 4) (ε * A * G) (slabRate T f)) →
      OnJets V q Φ (fun f ↦ (∀ i, HasCubicDecay T (m + 4) (A * G) (slabDeriv f i)) ∧
        ∀ k ≤ m + 4, ∀ x, ∀ t ∈ Icc 0 T, ‖iteratedFDerivWithin ℝ k (uncurry (slabRate T f)) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ ε * A * G * (1 + ‖x‖ ^ 2)⁻¹) →
      (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, slabRate T (slabRate T (Φ p)) x t = D p x t + R p x t) → OnJets V q R (HasCubicDecay T m (ε * A * G)) →
        let F : P → ℝ³ → ℝ → ℝ := fun p ↦ farSource ε T (W p) (α p) (β p) (a p) (b p) (Φ p)
        let H : P → ℝ³ → ℝ → ℝ := fun p ↦ farImag ε T (W p) (α p) (β p) (a p) (b p) (Φ p)
        IsSmoothSlabFamily V T F ∧ IsSmoothSlabFamily V T H ∧ OnJets V q H (fun f ↦ HasSlabBound T (m + 1) (C * G ^ n * (ε ^ 2 * A)) f ∧ HasSobolevBound T (m + 1) (C * G ^ n * (ε ^ 2 * A)) f) ∧
        ∃ F₁ F₂ : P → ℝ³ → ℝ → ℝ, IsSmoothSlabFamily V T F₁ ∧ IsSmoothSlabFamily V T F₂ ∧ (∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, F p x t = F₁ p x t + D p x t + F₂ p x t) ∧
          OnJets V q F₁ (HasCubicDecay T m (C * G ^ n * (ε * A))) ∧ OnJets V q F₂ (HasSobolevBound T m (C * G ^ n * (ε ^ 2 * A))) := by
  obtain ⟨C,hC,h⟩ := family_source_bounds (P := P) (m := m) (q := q)
  refine ⟨3,C,?_⟩
  intro V ε T G A B β₀ W α β a b Φ D R hV hconv he he₁ hT hG heG hA hAe hBe hBA hβe hβB
    hW hF hWj hα hβ ha hb hΦ hΦtt hR F H
  by_cases hn : V.Nonempty
  · let i : Input P m q :=
      ⟨ε,T,G,A,B,β₀,V,hV,hn,hconv,W,α,β,a,b,Φ,D,R,he,he₁,hT,hG,heG,hA,hAe,hBe,hBA,hβe,hβB,
        hW,hF,hWj,hα,hβ,ha,hb,hΦ,hΦtt,hR⟩
    obtain ⟨hHs,hHj,hY,hS⟩ := h i
    have hΦt := (i.sf i.Φ (by simp)).slabRate hV.uniqueDiffOn hT
    have hΦtt' := hΦt.slabRate hV.uniqueDiffOn hT
    have hD : IsSmoothSlabFamily V T D :=
      (hΦtt'.sub (i.sf i.R (by simp))).congr (fun z hz ↦ by
        have hh := i.Φtt z.1 hz.1 z.2.1 z.2.2 hz.2.2
        change slabRate T (slabRate T (Φ z.1)) z.2.1 z.2.2 = _ at hh
        change D z.1 z.2.1 z.2.2 = slabRate T (slabRate T (Φ z.1)) z.2.1 z.2.2 - R z.1 z.2.1 z.2.2
        rw [hh]
        ring)
    have hFs : IsSmoothSlabFamily V T F :=
      ((hY.1.add hD).add hS.1).congr (fun z hz ↦ source_eq i z.1 hz.1 z.2.1 hz.2.2)
    exact ⟨hFs,hHs,hHj,partY i,partS i,hY.1,hS.1,fun p hp x t ht ↦ source_eq i p hp x ht,hY.2,hS.2⟩
  · have he : V = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    subst V
    simp [IsSmoothSlabFamily,OnJets]

end GPFilament

end
