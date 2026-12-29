/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateTimeJets
public import GPFilament.Linear.LiftRateTimeBound

/-! # Time differentiation and bounds for evaluated mixed chart jets -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem mixed_jet_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    {F : ℝ → ℝ² → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) (i k : ℕ) (u : Fin i → ℝ²) :
    HasDerivWithinAt (fun r ↦ tubeJet T F i k 0 s y r u)
      (tubeJet T F i k 1 s y t u) (Icc 0 T) t := by
  let g (v r : ℝ) := iteratedFDeriv ℝ i (fun z ↦ F v z r) y
  let G (v r : ℝ) := iteratedDeriv k (g · r) v
  let L : (ℝ² [×i]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ u
  have hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ Icc 0 T) := gram_multilinear_smooth hT hD hy hF i
  have hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ Icc 0 T) := by
    unfold G
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hg
    | succ k ih =>
      simpa only [iteratedDeriv_succ,Function.uncurry_def] using
        PhaseKernel.spatial_deriv_smooth (f := fun v r ↦ iteratedDeriv k (g · r) v) (uniqueDiffOn_Icc hT) ih
  have hS : ContDiffOn ℝ ∞ (G s) (Icc 0 T) := hG.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun r hr ↦ ⟨mem_univ _,hr⟩)
  have h := L.hasFDerivAt.comp_hasDerivWithinAt t ((hS.differentiableOn (by simp) t ht).hasDerivWithinAt)
  simpa only [tubeJet, iteratedDerivWithin_zero, iteratedDerivWithin_one, L, G, g,
    ContinuousMultilinearMap.apply_apply, Function.comp_def] using h

theorem mixed_jet_time_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    {F : ℝ → ℝ² → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) {i : ℕ} (u : Fin i → ℝ²) (hu : ∀ j, ‖u j‖ ≤ 1) (k : ℕ) {M : ℝ}
    (h₀ : ‖tubeJet T F i k 0 s y t‖ ≤ M) (h₁ : ‖tubeJet T F i k 1 s y t‖ ≤ M) :
    TimeBound (Icc 0 T) t (fun r ↦ tubeJet T F i k 0 s y r u) M :=
  ⟨(gram_jet_eval_le u hu k 0 s y t).trans h₀,_,mixed_jet_time hT hD hy hF ht s i k u,
    (gram_jet_eval_le u hu k 1 s y t).trans h₁⟩

theorem mixed_jet_time_bound_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    {F : ℝ → ℝ² → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) {i : ℕ} (u : Fin i → ℝ²) (k : ℕ) {M : ℝ}
    (h₀ : ‖tubeJet T F i k 0 s y t‖ ≤ M) (h₁ : ‖tubeJet T F i k 1 s y t‖ ≤ M) :
    TimeBound (Icc 0 T) t (fun r ↦ tubeJet T F i k 0 s y r u)
      (M*∏ j, ‖u j‖) := by
  have hb (q : ℕ) (hq : ‖tubeJet T F i k q s y t‖ ≤ M) :=
    ((tubeJet T F i k q s y t).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hq (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)))
  exact ⟨hb 0 h₀,_,mixed_jet_time hT hD hy hF ht s i k u,hb 1 h₁⟩

/-- Pure axial chart jets evaluated as ordinary derivatives. -/
theorem mixed_jet_axial_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {D : Set ℝ²} (hD : IsOpen D) {y : ℝ²} (hy : y ∈ D)
    {F : ℝ → ℝ² → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ F p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T)
    (s : ℝ) (k : ℕ) (u : Fin 0 → ℝ²) :
    tubeJet T F 0 k 0 s y t u = iteratedDeriv k (fun v ↦ F v y t) s := by
  let L : (ℝ² [×(0:ℕ)]→L[ℝ] E) →L[ℝ] E := ContinuousMultilinearMap.apply ℝ _ _ u
  let g (v : ℝ) := iteratedFDeriv ℝ 0 (fun z ↦ F v z t) y
  have hg : ContDiff ℝ ∞ g := contDiffOn_univ.mp <|
    (gram_multilinear_smooth hT hD hy hF 0).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun r _ ↦ ⟨mem_univ r,ht⟩)
  have hEq : L ∘ g = fun v ↦ F v y t := by
    funext v
    simp [L,g]
  change L (iteratedDeriv k g s) = _
  rw [← hEq,iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hg.contDiffAt (by simp)]
  rfl

end GPFilament.LiftRate

end
