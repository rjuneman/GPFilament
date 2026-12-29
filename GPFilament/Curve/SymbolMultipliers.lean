/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SymbolData
public import Mathlib.Analysis.Normed.Lp.lpHolder

/-! # The bounded Fourier multipliers used in the normal-field remainder -/

@[expose] public section

open Set MeasureTheory Function
open scoped Topology ContDiff Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

/-- The projection onto the circular component selected by `ε = ±1`. -/
def circularProj (ε : ℂ) : ℂ² →L[ℂ] ℂ² :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.id ℂ ℂ² - (ε * Complex.I) • rotC)

theorem circularProj_components (ε : ℂ) (x : ℂ²) :
    circularProj ε x 0 = (x 0 + ε * Complex.I * x 1) / 2 ∧
    circularProj ε x 1 = (x 1 - ε * Complex.I * x 0) / 2 := by
  have h (j : Fin 2) : circularProj ε x j = (1 / 2 : ℂ) * (x j - (ε * Complex.I) * rotC x j) := rfl
  rw [h 0, h 1, rotC_apply_zero, rotC_apply_one]
  constructor <;> ring

theorem circularProj_sum : circularProj 1 + circularProj (-1) = ContinuousLinearMap.id ℂ ℂ² := by
  ext x j
  fin_cases j
  · have h₁ := (circularProj_components 1 x).1
    have h₂ := (circularProj_components (-1) x).1
    change circularProj 1 x 0 + circularProj (-1) x 0 = x 0
    rw [h₁, h₂]
    ring
  · have h₁ := (circularProj_components 1 x).2
    have h₂ := (circularProj_components (-1) x).2
    change circularProj 1 x 1 + circularProj (-1) x 1 = x 1
    rw [h₁, h₂]
    ring

/-- A bounded multiplier whose two circular components remove the common logarithmic growth. -/
theorem exists_logCorrection :
    ∃ R : ℝ → OpMatrix ℂ², ContDiff ℝ ∞ R ∧
      (∀ a θ L : ℝ, OpMatrix.IsTranslate L a (R θ) (R θ)) ∧
      ∀ θ : ℝ, ∀ w : ℤ → ℂ², ∀ n : ℤ,
        (R θ).apply w n =
          ((cosIntegral (|2 * Real.pi * n + θ| / 2) - Real.log (freqWeight n) : ℝ) : ℂ) • circularProj 1 (w n) +
          ((cosIntegral (|2 * Real.pi * n - θ| / 2) - Real.log (freqWeight n) : ℝ) : ℂ) • circularProj (-1) (w n) := by
  obtain ⟨m, hm, hmv⟩ := cosIntegral_log_smooth
  obtain ⟨D, hd₀, hd, _⟩ := OpMatrix.exists_diagonal (F := ℂ²)
  let T (P : ℂ² →L[ℂ] ℂ²) : ℝ →L[ℝ] (ℂ² →L[ℂ] ℂ²) := (ContinuousLinearMap.id ℝ ℝ).smulRight P
  let J (P : ℂ² →L[ℂ] ℂ²) :
      lp (fun _ : ℤ => ℝ) ⊤ →L[ℝ] lp (fun _ : ℤ => ℂ² →L[ℂ] ℂ²) ⊤ :=
    lp.mapCLM ⊤ (fun _ => T P) (norm_nonneg _) (fun _ => le_rfl)
  let b (θ : ℝ) := J (circularProj 1) (m θ) + J (circularProj (-1)) (m (-θ))
  have hb : ContDiff ℝ ∞ b := ((J _).contDiff.comp hm).add ((J _).contDiff.comp (hm.comp contDiff_id.neg))
  refine ⟨fun θ => D (b θ), (D.restrictScalars ℝ).contDiff.comp hb, ?_, ?_⟩
  · intro a θ L j k
    by_cases hj : j = 0
    · subst j
      simp
    · rw [hd _ _ _ hj, smul_zero]
  · intro θ w n
    unfold OpMatrix.apply
    rw [tsum_eq_single 0]
    · rw [sub_zero, hd₀]
      change (m θ n • circularProj 1 + m (-θ) n • circularProj (-1)) (w n) = _
      simp only [add_apply, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), hmv,
        sub_eq_add_neg]
      rfl
    · intro j hj
      rw [hd _ _ _ hj, zero_apply]

end GPFilament
