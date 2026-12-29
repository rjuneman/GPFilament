/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationData
import GPFilament.Approximation.StageResidualFamilyNorm

/-! # Fixed-time residual estimates for the first stage -/

@[expose] public noncomputable section

open Set

namespace GPFilament.FirstStageFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- At time derivative order zero, evaluating the residual at fast time `t/c`
gives the physical residual and preserves its spatial and parameter weights. -/
theorem physical_residual {V : Set P} {T₀ c ε H : ℝ} {m n : ℕ} (hc : 0 < c)
    (hmn : m ≤ n) {W : P → ℝ³ → ℝ → ℂ}
    (h : ∀ q ≤ n, ∀ p ∈ V, ∀ v : Fin q → P, (∀ l, ‖v l‖ ≤ 1) →
      ∀ i j : ℕ, i + j ≤ n → ∀ x, ∀ τ ∈ Icc 0 (T₀ / c),
      ‖iteratedFDeriv ℝ j (fun x' ↦ iteratedDerivWithin i
        (fun τ' ↦ iteratedFDerivWithin ℝ q
          (fun p' ↦ gpResidual ε T₀ (W p') x' (c * τ')) V p v)
        (Icc 0 (T₀ / c)) τ) x‖ ≤ ε ^ 2 * H / ε ^ j) :
    HasPhysicalJets V T₀ m ε (H * ε ^ 2) (fun p ↦ gpResidual ε T₀ (W p)) := by
  intro q hq p hp v hv t ht j hj x
  have ht' : t / c ∈ Icc 0 (T₀ / c) :=
    ⟨div_nonneg ht.1 hc.le, div_le_div_of_nonneg_right ht.2 hc.le⟩
  have hct : c * (t / c) = t := by field_simp
  simpa only [iteratedDerivWithin_zero, hct, mul_comm (ε ^ 2) H] using
    h q (hq.trans hmn) p hp v hv 0 j (by simpa using hj.trans hmn) x (t / c) ht'

end GPFilament.FirstStageFamily

end
