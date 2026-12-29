/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationData
import GPFilament.Approximation.SeedCurveScales
import GPFilament.Linear.TerminalTubeScales

/-! # Common bounds and the residual power reserve for the family assembly -/

@[expose] public noncomputable section

open Set Filter

namespace GPFilament.Variations

theorem small_log_radius :
    ∃ η > 0, ∀ ε ∈ Ioo 0 η, ε ≤ 1 ∧ 1 ≤ |Real.log ε| := by
  obtain ⟨η,hη,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (SeedCurve.log_abs_tendsto.eventually_ge_atTop (1 : ℝ))
  exact ⟨min η 1,lt_min hη one_pos,fun ε he ↦
    ⟨he.2.le.trans (min_le_right _ _),h ⟨he.1,he.2.trans_le (min_le_left _ _)⟩⟩⟩

theorem common_radius {rI rF rT rR rLaw ρ : ℝ}
    (hI : 0 < rI) (hF : 0 < rF) (hT : 0 < rT) (hR : 0 < rR) (hLaw : 0 < rLaw) (hρ : 0 < ρ) :
    ∃ r₀ > 0, r₀ ≤ rI ∧ r₀ ≤ rF ∧ r₀ ≤ rT ∧ r₀ ≤ rR ∧ r₀ ≤ rLaw ∧ r₀ ≤ ρ := by
  let r₀ := min (min rI rF) (min (min rT rR) (min rLaw ρ))
  refine ⟨r₀,lt_min (lt_min hI hF) (lt_min (lt_min hT hR) (lt_min hLaw hρ)),?_⟩
  dsimp only [r₀]
  simp

theorem matching_radius {r dI dF dT dR : ℝ}
    (hr : 0 < r) (hI : 0 < dI) (hF : 0 < dF) (hT : 0 < dT) (hR : 0 < dR) :
    ∃ δ ∈ Ioo 0 r, δ ≤ dI ∧ δ ≤ dF ∧ δ ≤ dT ∧ δ ≤ dR := by
  let δ := min (r/2) (min (min dI dF) (min dT dR))
  refine ⟨δ,⟨lt_min (half_pos hr) (lt_min (lt_min hI hF) (lt_min hT hR)),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩,?_⟩
  dsimp only [δ]
  simp

theorem log_term_le {C D ε : ℝ} {p q : ℕ} (hCD : C ≤ D) (hD : 0 ≤ D)
    (hpq : p ≤ q) (hLog : 1 ≤ |Real.log ε|) :
    C * |Real.log ε| ^ p ≤ D * |Real.log ε| ^ q :=
  mul_le_mul hCD (pow_le_pow_right₀ hLog hpq) (by positivity) hD

theorem residual_power {ε M a D : ℝ} {n : ℕ} (he : 0 < ε) (he₁ : ε ≤ 1)
    (hD : 0 ≤ D) (ha : M + (n : ℝ) + 1 ≤ a) (hsmall : D * ε ≤ 1) :
    D * (ε ^ a / ε ^ n) ≤ ε ^ M := by
  rw [← Real.rpow_natCast,← Real.rpow_sub he]
  calc
    _ ≤ D * ε ^ (M+1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge he he₁ (by linarith)) hD
    _ = ε ^ M * (D * ε) := by rw [Real.rpow_add he,Real.rpow_one]; ring
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg he.le _) hsmall

theorem log_reserve (D : ℝ) (q : ℕ) :
    ∃ η > 0, ∀ ε ∈ Ioo 0 η, D * |Real.log ε| ^ q * ε ≤ 1 := by
  obtain ⟨η,hη,h⟩ := TerminalTube.pow_log_small (a := 1) one_pos D q zero_lt_one
  exact ⟨η,hη,fun ε he ↦ by simpa only [Real.rpow_one] using h ε he⟩

end GPFilament.Variations
