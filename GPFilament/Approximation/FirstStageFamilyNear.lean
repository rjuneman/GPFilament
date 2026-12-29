/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FirstStageFamilyProfile
public import GPFilament.Approximation.StageResidualFamilyProfile
import GPFilament.Approximation.StageResidualExponent
import GPFilament.Conclusion.TerminalFieldCoordinates

/-! # The first approximation on the inner part of the tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstStageFamily

open PhaseKernel TerminalStageFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Multiplication by the ambient factor preserves the bound for the material field. -/
theorem dressed_inner_jet {L m₀ : ℝ} (M : ℕ → ℝ) (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε R A : ℝ} {K : Set Q} {lam : Q → ℝ} {γ e₁ e₂ : ℝ → Q → ℝ³}
      {u : (ℝ × Q) × ℝ² → ℂ} {O : ℝ³ × Q → ℂ},
      UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1 → ε*R ≤ 1 →
      IsTubeFamily L n M m₀ K lam γ e₁ e₂ →
      JetBound n ((univ ×ˢ K) ×ˢ ball 0 R) u A →
      JetBound n (univ ×ˢ K) O 1 →
      JetBound n ((univ ×ˢ K) ×ˢ ball 0 R)
        (fun p ↦ Complex.exp (O (material ε γ e₁ e₂ p)) * u p) (C*A) := by
  obtain ⟨J,hJ,hMat⟩ := material_jet (Q := Q) (L := L) (m₀ := m₀) M n
  obtain ⟨B,hB,hExp⟩ := StageResidual.exponent_jet (E := (ℝ × Q) × ℝ²) n
    (B := 1) zero_le_one
  let D : ℝ := n.factorial * J^n
  have hD : 1 ≤ D :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (Nat.succ_le_of_lt (Nat.factorial_pos n))) (one_le_pow₀ hJ)
  let L₀ := ContinuousLinearMap.mul ℝ ℂ
  refine ⟨‖L₀‖*(2:ℝ)^n*(B*D^n),by positivity,?_⟩
  intro ε R A K lam γ e₁ e₂ u O hK he he₁ heR hTube hu hO
  let S : Set ((ℝ × Q) × ℝ²) := (univ ×ˢ K) ×ˢ ball 0 R
  let X : Set (ℝ³ × Q) := univ ×ˢ K
  let mat := material ε γ e₁ e₂
  have hm : MapsTo mat S X := fun p hp ↦ ⟨mem_univ _,hp.1.2⟩
  have hX : UniqueDiffOn ℝ X := uniqueDiffOn_univ.prod hK
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_univ.prod hK).prod isOpen_ball.uniqueDiffOn
  obtain ⟨hs,hb⟩ := hMat hK he he₁ heR hTube
  have hO₀ (p : ℝ³ × Q) (hp : p ∈ X) : ‖O p‖ ≤ 1 := by simpa using hO.bound 0 (Nat.zero_le _) p hp
  have H := hExp hD hS (hO.smooth.comp hs hm)
    (fun p hp ↦ (Complex.abs_re_le_norm _).trans (hO₀ (mat p) (hm hp)))
    (fun k hk hkn p hp ↦ by
      simpa only [D,mul_one] using TerminalField.positive_comp hS hX hm zero_le_one hJ hs hb
        hO.smooth (fun j _ hj q hq ↦ hO.bound j hj q hq) hk hkn hp)
  have HB := H.bilinear L₀ hu hS
  exact HB

end GPFilament.FirstStageFamily

end
