/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Conclusion.TerminalFieldJets
import GPFilament.Approximation.TransferSymbolTube

/-! # Restriction and composition in the spatial coordinates of a stage -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalField

open PhaseKernel TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Joint" => (ℝ × ℝ) × ℝ²

abbrev material (ε : ℝ) (γ e₁ e₂ : ℝ → ℝ → ℝ³) (p : Joint) : ℝ³ × ℝ :=
  (tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (ε • p.2),p.1.2)

set_option maxHeartbeats 1000000 in
theorem material_jet {L m₀ : ℝ} (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 1, ∀ {ε R T : ℝ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³},
      0 < T → 0 < ε → ε ≤ 1 → ε*R ≤ 1 →
      IsTubeFamily L n M m₀ (Icc 0 T) lam γ e₁ e₂ →
      let S : Set Joint := (univ ×ˢ Icc 0 T) ×ˢ ball 0 R
      ContDiffOn ℝ ∞ (material ε γ e₁ e₂) S ∧
        ∀ k, 1 ≤ k → k ≤ n → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k (material ε γ e₁ e₂) S p‖ ≤ C := by
  obtain ⟨B,hB,hTube⟩ := tubeMap_jet (P := ℝ) n M (d := 1) le_rfl
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro ε R T lam γ e₁ e₂ hT he he₁ heR hF S
  let V := tubeDomain 1 ×ˢ Icc 0 T
  have ht := uniqueDiffOn_Icc hT
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod ht).prod isOpen_ball.uniqueDiffOn
  have hV : UniqueDiffOn ℝ V := (uniqueDiffOn_univ.prod isOpen_ball.uniqueDiffOn).prod ht
  let A : Joint →L[ℝ] (ℝ × ℝ²) × ℝ :=
    ((((fst ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) ℝ²)).prod (ε • snd ℝ (ℝ × ℝ) ℝ²))).prod
      ((snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) ℝ²))
  have hA : ‖A‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun p ↦ ?_
    change max (max ‖p.1.1‖ ‖ε • p.2‖) ‖p.1.2‖ ≤ 1*‖p‖
    rw [one_mul,norm_smul,Real.norm_of_nonneg he.le]
    exact max_le (max_le ((norm_fst_le p.1).trans (norm_fst_le p))
      ((mul_le_of_le_one_left (norm_nonneg _) he₁).trans (norm_snd_le p)))
      ((norm_snd_le p.1).trans (norm_fst_le p))
  have hm : MapsTo A S V := fun p hp ↦
    ⟨⟨mem_univ _,mem_ball_zero_iff.mpr (by
      change ‖ε • p.2‖ < 1
      rw [norm_smul,Real.norm_of_nonneg he.le]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hp.2) he).trans_le heR)⟩,hp.1.2⟩
  have H := (hTube ht hF).affine A.toContinuousAffineMap hV hS hm hA
  let P := (snd ℝ ℝ ℝ).comp (fst ℝ (ℝ × ℝ) ℝ²)
  have hP₁ : ‖P‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun p ↦ ?_
    exact ((norm_snd_le p.1).trans (norm_fst_le p)).trans_eq (one_mul _).symm
  have hP (k : ℕ) (hk : 1 ≤ k) (p : Joint) (hp : p ∈ S) :
      ‖iteratedFDerivWithin ℝ k P S p‖ ≤ 1 := by
    rcases k with _ | k
    · omega
    · rcases k with _ | k
      · rw [norm_iteratedFDerivWithin_one _ (hS p hp),
          P.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hS p hp)]
        exact hP₁
      · rw [← norm_iteratedFDerivWithin_fderivWithin hS hp]
        have hEq : EqOn (fderivWithin ℝ P S) (fun _ ↦ P) S := fun q hq ↦
          P.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hS q hq)
        rw [(hEq.iteratedFDerivWithin (𝕜 := ℝ) (k+1) hp),
          iteratedFDerivWithin_const_of_ne (by omega : k+1 ≠ 0),Pi.zero_apply,norm_zero]
        exact zero_le_one
  have hPP : ContDiffOn ℝ ∞ P S := P.contDiff.contDiffOn
  refine ⟨H.smooth.prodMk hPP,fun k hk hkn p hp ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k (fun p ↦ ((tubeMap γ e₁ e₂ ∘ ⇑A.toContinuousAffineMap) p,P p)) S p‖ ≤ _
  rw [iteratedFDerivWithin_prodMk (H.smooth p hp) (hPP p hp) hS hp (by simp : (k : ℕ∞ω) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (H.bound k hkn p hp) (hP k hk p hp) |>.trans_eq (max_comm _ _)


/-- Positive derivatives of a composition use only the positive derivatives of the outer function. -/
theorem positive_comp {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ} {S : Set E} {W : Set F} {f : E → F} {g : F → G} {A B : ℝ}
    (hS : UniqueDiffOn ℝ S) (hW : UniqueDiffOn ℝ W) (hm : MapsTo f S W)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hf : ContDiffOn ℝ ∞ f S)
    (hfB : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ S, ‖iteratedFDerivWithin ℝ i f S x‖ ≤ B)
    (hg : ContDiffOn ℝ ∞ g W)
    (h : ∀ i, 1 ≤ i → i ≤ n → ∀ x ∈ W, ‖iteratedFDerivWithin ℝ i g W x‖ ≤ A)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) {x : E} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ k (g ∘ f) S x‖ ≤ (n.factorial:ℝ)*A*B^n := by
  let g' (y : F) := g y - g (f x)
  have hg' := hg.sub (contDiffOn_const (c := g (f x)))
  have hG (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i g' W (f x)‖ ≤ A := by
    by_cases h0 : i = 0
    · subst i
      rw [norm_iteratedFDerivWithin_zero]
      simpa only [g',sub_self,norm_zero] using hA
    · unfold g'
      rw [iteratedFDerivWithin_sub_const_apply (by omega : 1 ≤ i) hW (hm hx)]
      exact h i (by omega) (hi.trans hkn) _ (hm hx)
  have H := norm_iteratedFDerivWithin_comp_le hg' hf
    (by simp : (k : ℕ∞ω) ≤ ∞) hW hS hm hx hG (D := B)
    (fun j hj hjk ↦ (hfB j hj (hjk.trans hkn) x hx).trans (le_self_pow₀ hB (by omega)))
  change ‖iteratedFDerivWithin ℝ k (fun y ↦ (g ∘ f) y - g (f x)) S x‖ ≤ _ at H
  rw [iteratedFDerivWithin_sub_const_apply hk hS hx] at H
  exact H.trans (mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hkn) hA)
    (pow_le_pow_right₀ hB hkn) (by positivity) (by positivity))

theorem spatial_first_at {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T B : ℝ} {f : E → ℝ → F} (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : E)
    (h : ‖iteratedFDerivWithin ℝ 1 (uncurry f) (univ ×ˢ Icc 0 T) (x,t)‖ ≤ B) :
    DifferentiableAt ℝ (f · t) x ∧ ‖fderiv ℝ (f · t) x‖ ≤ B := by
  let S : Set (E × ℝ) := univ ×ˢ Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hq : (x,t) ∈ S := ⟨mem_univ _,ht⟩
  have hA : HasFDerivAt (fun z : E ↦ (z,t)) (inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hm : MapsTo (fun z : E ↦ (z,t)) univ S := fun _ hz ↦ ⟨hz,ht⟩
  have H := (((hf.differentiableOn (by simp)) _ hq).hasFDerivWithinAt.comp x
    hA.hasFDerivWithinAt hm).hasFDerivAt (univ_mem)
  refine ⟨H.differentiableAt,?_⟩
  rw [show fderiv ℝ (f · t) x = _ from H.fderiv]
  have h' := h
  rw [norm_iteratedFDerivWithin_one _ (hS _ hq)] at h'
  exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one _ _ _))).trans h'

theorem spatial_first {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T B : ℝ} {f : E → ℝ → F} (hT : 0 < T)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T))
    (h : ∀ q ∈ (univ : Set E) ×ˢ Icc 0 T,
      ‖iteratedFDerivWithin ℝ 1 (uncurry f) (univ ×ˢ Icc 0 T) q‖ ≤ B)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : E) :
    DifferentiableAt ℝ (f · t) x ∧ ‖fderiv ℝ (f · t) x‖ ≤ B :=
  spatial_first_at hT hf ht x (h _ ⟨mem_univ _,ht⟩)

end GPFilament.TerminalField
