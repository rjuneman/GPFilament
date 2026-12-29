/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualFamilyTubeRates
public import GPFilament.Approximation.StageResidualFamilyTubeScale
public import GPFilament.Approximation.StageResidualLocal

/-! # The compressed joint jets of fields inside the stage tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.StageResidualFamily

open PhaseKernel TransferSymbol

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q F : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem near_family_jet {L m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (M : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ C ≥ 0,
    ∀ {ε R G A : ℝ} {K : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³}
      {u : (ℝ × Q) × ℝ² → F} {f : ℝ³ × Q → F},
      0 < ε → ε ≤ 1 → 0 < R → ε*R ≤ d → 1 ≤ G → Convex ℝ K → UniqueDiffOn ℝ K →
      IsTubeFamily L (n+2) M m₀ K lam γ e₁ e₂ →
      (∀ v : Q, ‖v‖ ≤ 1 →
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v γ) ∧
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v e₁) ∧
        IsBoundedFamily n M K (CurveStep.familyDirectionalRate K (ε*G) v e₂)) →
      JetBound n ((univ ×ˢ K) ×ˢ ball 0 R) u A →
      ContDiffOn ℝ ∞ f (univ ×ˢ K) →
      (∀ s v, v ∈ K → ∀ y ∈ ball (0:ℝ²) R,
        f (ε⁻¹ • tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y),v) = u ((s,v),y)) →
      ∀ x v, v ∈ K → (∃ s, ‖ε • x - γ s v‖ < ε*R) → ∀ k ≤ n,
        ‖iteratedFDerivWithin ℝ k f (univ ×ˢ K) (x,v)‖ ≤ C*A*G^n := by
  obtain ⟨r,hr,hRad⟩ := TubeCutoff.uniform_radius (P := Q) hL hm₀ M
  obtain ⟨d,hd,D,hGeom⟩ := tube_geometry_rates (Q := Q) hL hm₀ M
  refine ⟨min r d,lt_min hr hd,?_⟩
  intro n
  obtain ⟨B,hB,C,hC,H⟩ := hGeom n
  obtain ⟨J,hJ,h⟩ := tube_compressed_transfer_scaled (Q := Q) (F := F) n (D := D) hB hC
  refine ⟨J,hJ,?_⟩
  intro ε R G A K lam γ e₁ e₂ u f he he₁ hR hd' hG hKc hK hTube hRate hu hf hEq x v hv hx k hk
  obtain ⟨hX,hF,hC',hInv⟩ := H (hd'.trans (min_le_right _ _)) he hG hK
    (IsTubeFamily.of_le hTube (by omega)) hRate
  obtain ⟨s,z,hz,hpt⟩ := StageResidual.covered_by_tube hL (hTube.framed v hv) (hTube.periodic v hv).1
    (hRad (by omega) hK hTube v hv _ ⟨mul_pos he hR,hd'.trans (min_le_left _ _)⟩) hx
  have H' := h (a := (s,z)) (v := v) (X := tubeMap γ e₁ e₂)
    he he₁ hG hKc hK hv hz hX hF hC' hInv hu hf (fun q hq ↦ by
      have hy : ε⁻¹ • q.1.2 ∈ ball (0:ℝ²) R := by
        rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr he.le),
          ← div_eq_inv_mul,div_lt_iff₀ he]
        simpa [mul_comm] using mem_ball_zero_iff.mp hq.1.2
      have H' := hEq q.1.1 q.2 hq.2 _ hy
      rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul] at H'
      exact H') k hk
  change ‖iteratedFDerivWithin ℝ k f (univ ×ˢ K)
    (ε⁻¹ • tubePoint (γ · v) (e₁ · v) (e₂ · v) s z,v)‖ ≤ _ at H'
  rwa [hpt,smul_smul,inv_mul_cancel₀ he.ne',one_smul] at H'

end GPFilament.StageResidualFamily

end
