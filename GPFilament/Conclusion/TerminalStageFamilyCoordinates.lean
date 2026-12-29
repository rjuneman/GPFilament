/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TransferSymbolTube

/-! # The tube coordinate map with joint time and family parameters -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalStageFamily

open PhaseKernel TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Joint" => (ℝ × Q) × ℝ²

abbrev material (ε : ℝ) (γ e₁ e₂ : ℝ → Q → ℝ³) (p : Joint) : ℝ³ × Q :=
  (tubePoint (γ · p.1.2) (e₁ · p.1.2) (e₂ · p.1.2) p.1.1 (ε • p.2),p.1.2)

set_option maxHeartbeats 1000000 in
theorem material_jet {L m₀ : ℝ} (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 1, ∀ {ε R : ℝ} {K : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³},
      UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1 → ε*R ≤ 1 →
      IsTubeFamily L n M m₀ (K) lam γ e₁ e₂ →
      let S : Set Joint := (univ ×ˢ K) ×ˢ ball 0 R
      ContDiffOn ℝ ∞ (material ε γ e₁ e₂) S ∧
        ∀ k, 1 ≤ k → k ≤ n → ∀ p ∈ S, ‖iteratedFDerivWithin ℝ k (material ε γ e₁ e₂) S p‖ ≤ C := by
  obtain ⟨B,hB,hTube⟩ := tubeMap_jet (P := Q) n M (d := 1) le_rfl
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro ε R K lam γ e₁ e₂ hT he he₁ heR hF S
  let V := tubeDomain 1 ×ˢ K
  have ht := hT
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod ht).prod isOpen_ball.uniqueDiffOn
  have hV : UniqueDiffOn ℝ V := (uniqueDiffOn_univ.prod isOpen_ball.uniqueDiffOn).prod ht
  let A : Joint →L[ℝ] (ℝ × ℝ²) × Q :=
    ((((fst ℝ ℝ Q).comp (fst ℝ (ℝ × Q) ℝ²)).prod (ε • snd ℝ (ℝ × Q) ℝ²))).prod
      ((snd ℝ ℝ Q).comp (fst ℝ (ℝ × Q) ℝ²))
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
  let P := (snd ℝ ℝ Q).comp (fst ℝ (ℝ × Q) ℝ²)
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
  have hPP : ContDiffOn ℝ ∞ (fun x ↦ P x) S := P.contDiff.contDiffOn
  refine ⟨H.smooth.prodMk hPP,fun k hk hkn p hp ↦ ?_⟩
  change ‖iteratedFDerivWithin ℝ k (fun p ↦ ((tubeMap γ e₁ e₂ ∘ ⇑A.toContinuousAffineMap) p,P p)) S p‖ ≤ _
  rw [iteratedFDerivWithin_prodMk (H.smooth p hp) (hPP p hp) hS hp (by simp : (k : ℕ∞ω) ≤ ∞),
    ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (H.bound k hkn p hp) (hP k hk p hp) |>.trans_eq (max_comm _ _)


end GPFilament.TerminalStageFamily

end
