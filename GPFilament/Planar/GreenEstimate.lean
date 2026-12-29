/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.GreenPrimitives

/-! # The weighted bound for Green’s formulas -/

@[expose] public section

open MeasureTheory Set Asymptotics Filter
open scoped Topology InnerProductSpace Interval

noncomputable section

namespace GPFilament

open PlanarIntegral GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private def pairedColumn : Fin 4 → Fin 4 := ![1, 0, 3, 2]

private def modeOutputExponent (p q : ℝ) (i : Fin 2) : ℝ := if i = 0 then p else max q (p - 2)

private theorem abs_variation_le (z : Fin 4 → ℝ → ℝ²) (u : Fin 4 → ℝ → ℝ)
    (r : ℝ) (j : Fin 2) {B : ℝ} (h : ∀ i, |u i r * z (pairedColumn i) r j| ≤ B) :
    |variationOfParameters z u r j| ≤ 4 * B := by
  simp only [variationOfParameters, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  simp [pairedColumn] at h₀ h₁ h₂ h₃
  have hu := abs_sub (u 1 r * z 0 r j - u 0 r * z 1 r j + u 3 r * z 2 r j) (u 2 r * z 3 r j)
  have hv := abs_add_le (u 1 r * z 0 r j - u 0 r * z 1 r j) (u 3 r * z 2 r j)
  have hw := abs_sub (u 1 r * z 0 r j) (u 0 r * z 1 r j)
  simp only [abs_mul] at hu hv hw
  linarith

set_option maxHeartbeats 600000 in
/-- Uniform value bounds after pairing the primitives with the homogeneous columns. -/
theorem exists_mode_green_bound {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {k : ℕ} (hk : 1 ≤ k) {z : Fin 4 → ℝ → ℝ²}
    (hzc : ∀ i, ContinuousOn (z i) (Ioi 0)) (hz : HasModeEnvelopes k z)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : ℝ → ℝ²} {A : ℝ}, IsModeSource p q A f →
      let G := fun i => modeIntegrand w f (z i)
      (k = 1 → p < 1 → ∫ s in Ioi (0 : ℝ), G 0 s = 0) →
      ∀ r, 0 < r →
        |variationOfParameters z (modePrimitive k p G) r 0| ≤ B * A * ((1 + r) ^ p * (1 + Real.log (1 + r))) ∧
        |variationOfParameters z (modePrimitive k p G) r 1| ≤
          B * A * ((1 + r) ^ max q (p - 2) * (1 + Real.log (1 + r))) := by
  obtain ⟨B, hB, hprim⟩ := exists_mode_primitive_bounds hw hk hzc hz hp hq
  obtain ⟨C, hC, hsmall, hlarge⟩ := hz
  let S := max ((2 : ℝ) ^ |p|) ((2 : ℝ) ^ |max q (p - 2)|)
  have hS : 0 ≤ S := (Real.rpow_nonneg (by norm_num) _).trans (le_max_left _ _)
  have hek : max q (p - 2) ≤ p := max_le hq (by linarith)
  refine ⟨4 * (B * C) * S, by positivity, fun {f A} hf => ?_⟩
  let G := fun i => modeIntegrand w f (z i)
  change (k = 1 → p < 1 → ∫ s in Ioi (0 : ℝ), G 0 s = 0) → _
  intro hmom r hr
  let U := modePrimitive k p G
  have hA : 0 ≤ A := by simpa using (norm_nonneg (f 1)).trans (hf.inner 1 ⟨one_pos, le_rfl⟩)
  obtain ⟨hU₀, hUInf⟩ := hprim hf hmom
  have hweight j : (2 : ℝ) ^ |modeOutputExponent p q j| ≤ S := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hestimate j : |variationOfParameters z U r j| ≤
      (4 * (B * C) * S) * A * ((1 + r) ^ modeOutputExponent p q j * (1 + Real.log (1 + r))) := by
    have hlog : 1 ≤ 1 + Real.log (1 + r) := by linarith [Real.log_nonneg (show 1 ≤ 1 + r by linarith)]
    have hpow := (rpow_max_one_le_add_one (modeOutputExponent p q j) hr.le).trans
      (mul_le_mul_of_nonneg_right (hweight j) (Real.rpow_nonneg (by positivity) _))
    rcases le_or_gt r 1 with hr₁ | hr₁
    · have hprod (i : Fin 4) : |U i r * z (pairedColumn i) r j| ≤ (B * A) * C := by
        have h₀ := hU₀ i r ⟨hr, hr₁⟩
        have h₁ := (EuclideanSpace.abs_apply_le_norm (z (pairedColumn i) r) j).trans
          (hsmall (pairedColumn i) r ⟨hr, hr₁⟩)
        refine small_power_product ⟨hr, hr₁⟩ ?_ (mul_nonneg hB hA) hC h₀ h₁
        by_cases hk₁ : k = 1
        · subst k
          fin_cases i <;> norm_num [pairedColumn, primitiveOriginExponent, modeOriginExponent]
        · fin_cases i <;> simp [pairedColumn, primitiveOriginExponent, modeOriginExponent, hk₁] <;> linarith
      have h := abs_variation_le z U r j hprod
      rw [max_eq_right hr₁, Real.one_rpow] at hpow
      refine h.trans ?_
      calc
        _ ≤ (4 * (B * A * C)) * (S * (1 + r) ^ modeOutputExponent p q j) :=
          le_mul_of_one_le_right (by positivity) hpow
        _ ≤ _ := by
          calc
            _ ≤ ((4 * (B * A * C)) * (S * (1 + r) ^ modeOutputExponent p q j)) * (1 + Real.log (1 + r)) :=
              le_mul_of_one_le_right (by positivity) hlog
            _ = _ := by ring
    · have hr₂ := hr₁.le
      have hlog₁ : 1 ≤ 1 + Real.log r := by linarith [Real.log_nonneg hr₂]
      have hlog₂ : 1 + Real.log r ≤ 1 + Real.log (1 + r) :=
        add_le_add_right (Real.log_le_log hr (le_add_of_nonneg_left zero_le_one)) _
      have hprod (i : Fin 4) : |U i r * z (pairedColumn i) r j| ≤
          (B * A) * C * (r ^ modeOutputExponent p q j * (1 + Real.log r)) := by
        have h₀ := hUInf i r hr₂
        have h₁ := hlarge (pairedColumn i) r hr₂
        let b := if j = 0 then modePhaseExponent k (pairedColumn i) else modeAmplitudeExponent k (pairedColumn i)
        have h₁' : |z (pairedColumn i) r j| ≤ C * r ^ b *
            Real.exp (modeExponentialRate (pairedColumn i) * r) := by
          fin_cases j <;> first | exact h₁.1 | exact h₁.2
        fin_cases i
        · have hb : primitiveOuterExponent k p q 0 + b ≤ modeOutputExponent p q j := by
            fin_cases j <;>
              simp [b, pairedColumn, primitiveOuterExponent, modePhaseExponent, modeAmplitudeExponent, modeOutputExponent]
          have hx : |U 0 r| ≤ B * A * (r ^ primitiveOuterExponent k p q 0 * (1 + Real.log r)) := by
            simpa [modeExponentialRate, primitiveLogWeight] using h₀
          have hy : |z (pairedColumn 0) r j| ≤ C * r ^ b := by
            simpa [pairedColumn, modeExponentialRate] using h₁'
          exact large_power_product hr₂ hb (mul_nonneg hB hA) hC (zero_le_one.trans hlog₁) hx hy
        · have hb : primitiveOuterExponent k p q 1 + b ≤ modeOutputExponent p q j := by
            fin_cases j <;>
              simp [b, pairedColumn, primitiveOuterExponent, modePhaseExponent, modeAmplitudeExponent, modeOutputExponent]
            exact Or.inr (by linarith)
          have hx : |U 1 r| ≤ B * A * (r ^ primitiveOuterExponent k p q 1 * (1 + Real.log r)) := by
            simpa [modeExponentialRate, primitiveLogWeight] using h₀
          have hy : |z (pairedColumn 1) r j| ≤ C * r ^ b := by
            simpa [pairedColumn, modeExponentialRate] using h₁'
          exact large_power_product hr₂ hb (mul_nonneg hB hA) hC (zero_le_one.trans hlog₁) hx hy
        · have hb : primitiveOuterExponent k p q 2 + b ≤ modeOutputExponent p q j := by
            fin_cases j <;>
              simp [b, pairedColumn, primitiveOuterExponent, modePhaseExponent, modeAmplitudeExponent, modeOutputExponent]
            linarith
          have hx : |U 2 r| ≤ B * A * (r ^ primitiveOuterExponent k p q 2 * Real.exp (√2 * r)) := by
            simpa [modeExponentialRate, primitiveLogWeight] using h₀
          have hy : |z (pairedColumn 2) r j| ≤ C * (r ^ b * Real.exp (-(√2 * r))) := by
            simpa [pairedColumn, modeExponentialRate, neg_mul, mul_assoc] using h₁'
          exact (large_exp_product hr₂ hb (mul_nonneg hB hA) hC hx hy).trans (by
            rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hlog₁)
        · have hb : primitiveOuterExponent k p q 3 + b ≤ modeOutputExponent p q j := by
            fin_cases j <;>
              simp [b, pairedColumn, primitiveOuterExponent, modePhaseExponent, modeAmplitudeExponent, modeOutputExponent]
            linarith
          have hx : |U 3 r| ≤ B * A * (r ^ primitiveOuterExponent k p q 3 * Real.exp (-√2 * r)) := by
            simpa [modeExponentialRate, primitiveLogWeight] using h₀
          have hy : |z (pairedColumn 3) r j| ≤ C * (r ^ b * Real.exp (-(-√2 * r))) := by
            simpa [pairedColumn, modeExponentialRate, neg_mul, mul_assoc] using h₁'
          exact (large_exp_product hr₂ hb (mul_nonneg hB hA) hC hx hy).trans (by
            rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hlog₁)
      rw [max_eq_left hr₂] at hpow
      refine (abs_variation_le z U r j hprod).trans ?_
      calc
        _ ≤ 4 * ((B * A) * C * ((S * (1 + r) ^ modeOutputExponent p q j) * (1 + Real.log (1 + r)))) := by gcongr
        _ = _ := by ring
  exact ⟨hestimate 0, hestimate 1⟩

end GPFilament
