/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.GreenWeights

/-! # Envelopes of the fundamental solutions -/

@[expose] public section

open Set Filter MeasureTheory Asymptotics
open scoped Topology InnerProductSpace Interval

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The origin exponents of the four matched columns. In mode one a deliberately
weaker power bound on the logarithmic column suffices for its Green integral. -/
def modeOriginExponent (k : ℕ) : Fin 4 → ℝ :=
  ![-(k : ℝ), if k = 1 then -2 else (k : ℝ) - 2, k, -(k : ℝ) - 2]

def modePhaseExponent (k : ℕ) : Fin 4 → ℝ :=
  ![-(k : ℝ), k, -(5 / 2), -(5 / 2)]

def modeAmplitudeExponent (k : ℕ) : Fin 4 → ℝ :=
  ![-(k : ℝ) - 2, (k : ℝ) - 2, -(1 / 2), -(1 / 2)]

def modeExponentialRate : Fin 4 → ℝ := ![0, 0, √2, -√2]

/-- Joint envelopes of the columns, with the origin region extended to radius one. -/
def HasModeEnvelopes (k : ℕ) (z : Fin 4 → ℝ → ℝ²) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ i r, r ∈ Ioc (0 : ℝ) 1 → ‖z i r‖ ≤ C * r ^ modeOriginExponent k i) ∧
    ∀ i r, 1 ≤ r →
      |z i r 0| ≤ C * r ^ modePhaseExponent k i * Real.exp (modeExponentialRate i * r) ∧
      |z i r 1| ≤ C * r ^ modeAmplitudeExponent k i * Real.exp (modeExponentialRate i * r)

private theorem extend_mode_envelopes {k : ℕ} {z : Fin 4 → ℝ → ℝ²}
    (hc : ∀ i, ContinuousOn (z i) (Ioi 0)) {C : ℝ} (hC : 0 ≤ C)
    (hsmall : ∀ i r, r ∈ Ioc (0 : ℝ) (1 / 2) → ‖z i r‖ ≤ C * r ^ modeOriginExponent k i)
    (hlarge : ∀ i r, 1 ≤ r →
      |z i r 0| ≤ C * r ^ modePhaseExponent k i * Real.exp (modeExponentialRate i * r) ∧
      |z i r 1| ≤ C * r ^ modeAmplitudeExponent k i * Real.exp (modeExponentialRate i * r)) :
    HasModeEnvelopes k z := by
  have he (i : Fin 4) : ∃ B, ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      ‖z i r‖ / r ^ modeOriginExponent k i ≤ B := by
    have hc' : ContinuousOn (fun r : ℝ => ‖z i r‖ / r ^ modeOriginExponent k i) (Ioi 0) :=
      (hc i).norm.div (continuousOn_id.rpow_const (fun _ hr => Or.inl hr.ne'))
        (fun _ hr => (Real.rpow_pos_of_pos hr _).ne')
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc'.mono fun _ hr => (by norm_num : (0 : ℝ) < 1 / 2).trans_le hr.1)
    exact ⟨B, fun r hr => (le_abs_self _).trans (hB r hr)⟩
  choose B hB using he
  let D := C + ∑ i, max 0 (B i)
  have hcD : C ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hbD i : B i ≤ D :=
    (le_max_right _ _).trans ((Finset.single_le_sum (f := fun i => max 0 (B i))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left hC))
  refine ⟨D, hC.trans hcD, fun i r hr => ?_, fun i r hr => ?_⟩
  · rcases le_or_gt r (1 / 2) with h | h
    · exact (hsmall i r ⟨hr.1, h⟩).trans
        (mul_le_mul_of_nonneg_right hcD (Real.rpow_nonneg hr.1.le _))
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hr.1 _)).mp
        ((hB i r ⟨h.le, hr.2⟩).trans (hbD i))
  · exact ⟨(hlarge i r hr).1.trans (by gcongr), (hlarge i r hr).2.trans (by gcongr)⟩

theorem modeOne_envelopes {w : ℝ → ℝ} {z z' : Fin 4 → ℝ → ℝ²} (hz : IsModeOneBasis w z z') :
    HasModeEnvelopes 1 z := by
  obtain ⟨hz, _, _, _, C, hnear, hfar⟩ := hz
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hnear (1 / 2) ⟨by norm_num, le_rfl⟩).1.1
    linarith
  refine extend_mode_envelopes (fun i r hr => (hz i r hr).1.continuousAt.continuousWithinAt) hC
    (fun i r hr => ?_) (fun i r hr => ?_)
  · have hr0 := hr.1
    obtain ⟨h0, h1, h2, h3⟩ := hnear r hr
    fin_cases i
    · simpa [modeOriginExponent, Real.rpow_neg_one, div_eq_mul_inv] using h0.1
    · simp [modeOriginExponent, Real.rpow_neg hr0.le]
      have hlog : |Real.log r| ≤ r⁻¹ := by
        have h₁ : r ≤ 1 := hr.2.trans (by norm_num)
        rw [abs_of_nonpos (Real.log_nonpos hr0.le h₁)]
        have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hr0)
        rw [Real.log_inv] at hh
        linarith
      exact h1.1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC) hr0.le).trans_eq
        (by field_simp [hr0.ne']))
    · simpa [modeOriginExponent, Real.rpow_one] using h2.1
    · simpa [modeOriginExponent, show -(1 : ℝ) - 2 = -(3 : ℝ) by norm_num,
        Real.rpow_neg hr0.le, Real.rpow_natCast, div_eq_mul_inv] using h3.1
  · have hr0 := zero_lt_one.trans_le hr
    obtain ⟨h0, h1, h2, h3⟩ := hfar r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)
    fin_cases i
    · simpa [modePhaseExponent, modeAmplitudeExponent, modeExponentialRate, show -(1 : ℝ) - 2 = -(3 : ℝ) by norm_num, Real.rpow_neg hr0.le,
        Real.rpow_natCast, div_eq_mul_inv] using And.intro h0.1 h0.2.1
    · simpa [modePhaseExponent, modeAmplitudeExponent, modeExponentialRate, Real.rpow_one, show (1 : ℝ) - 2 = -1 by norm_num,
        Real.rpow_neg_one, div_eq_mul_inv] using And.intro h1.1 h1.2.1
    · simpa [modePhaseExponent, modeAmplitudeExponent, modeExponentialRate, mul_assoc] using And.intro h2.1 h2.2.1
    · simpa [modePhaseExponent, modeAmplitudeExponent, modeExponentialRate, neg_mul, mul_assoc] using And.intro h3.1 h3.2.1

theorem highMode_envelopes {w : ℝ → ℝ} {k : ℕ} (hk : 2 ≤ k) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : IsHighModeBasis w k z z') : HasModeEnvelopes k z := by
  obtain ⟨hz, _, C, hnear, hfar⟩ := hz
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hnear (1 / 2) ⟨by norm_num, le_rfl⟩).1.1
    exact nonneg_of_mul_nonneg_left h (zpow_pos (by norm_num) _)
  have hk1 : k ≠ 1 := by omega
  refine extend_mode_envelopes (fun i r hr => (hz i r hr).1.continuousAt.continuousWithinAt) hC
    (fun i r hr => ?_) (fun i r hr => ?_)
  · obtain ⟨h0, h1, h2, h3⟩ := hnear r hr
    fin_cases i
    · simpa [modeOriginExponent, ← Real.rpow_intCast] using h0.1
    · simpa [modeOriginExponent, hk1, ← Real.rpow_intCast] using h1.1
    · simpa [modeOriginExponent, Real.rpow_natCast] using h2.1
    · simpa [modeOriginExponent, ← Real.rpow_intCast] using h3.1
  · obtain ⟨h0, h1, h2, h3⟩ := hfar r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)
    fin_cases i
    · simpa [modePhaseExponent, modeAmplitudeExponent, modeExponentialRate, ← Real.rpow_intCast] using And.intro h0.1 h0.2.1
    · simpa [modePhaseExponent, modeAmplitudeExponent, modeExponentialRate, ← Real.rpow_intCast] using And.intro h1.1 h1.2.1
    · simpa [modePhaseExponent, modeAmplitudeExponent, modeExponentialRate, mul_assoc] using And.intro h2.1 h2.2.1
    · simpa [modePhaseExponent, modeAmplitudeExponent, modeExponentialRate, mul_assoc, neg_mul] using And.intro h3.1 h3.2.1

end GPFilament
