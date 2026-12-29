/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.GreenBasis

/-! # Bounds for the primitives in Green’s formulas -/

@[expose] public section

open MeasureTheory Set Asymptotics Filter
open scoped Topology InnerProductSpace Interval

noncomputable section

namespace GPFilament

open PlanarIntegral
open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The primitives paired with the four columns in the growth-normalised inverse. -/
def modePrimitive (k : ℕ) (p : ℝ) (g : Fin 4 → ℝ → ℝ) (i : Fin 4) (r : ℝ) : ℝ :=
  if i = 0 then
    if k = 1 then ∫ s in (0 : ℝ)..r, g i s
    else if (k : ℝ) ≤ p then ∫ s in (1 : ℝ)..r, g i s
    else -(∫ s in Ioi r, g i s)
  else if i = 3 then -(∫ s in Ioi r, g i s)
  else ∫ s in (0 : ℝ)..r, g i s

/-- Order of a primitive at the core. -/
def primitiveOriginExponent (k : ℕ) : Fin 4 → ℝ :=
  ![if k = 1 then 2 else 2 - (k : ℝ), 3 + modeOriginExponent k 1, (k : ℝ) + 3, -(k : ℝ)]

/-- Power of a primitive at infinity after excluding the exponential factor. -/
def primitiveOuterExponent (k : ℕ) (p q : ℝ) : Fin 4 → ℝ :=
  ![p - (k : ℝ), p + (k : ℝ), max q (p - 2) + 1 / 2, max q (p - 2) + 1 / 2]

def primitiveLogWeight (i : Fin 4) (r : ℝ) : ℝ :=
  if i = 0 ∨ i = 1 then 1 + Real.log r else 1

set_option maxHeartbeats 800000 in
/-- Each primitive has a bound uniform in the size of the support. -/
theorem exists_mode_primitive_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {k : ℕ} (hk : 1 ≤ k) {z : Fin 4 → ℝ → ℝ²}
    (hzc : ∀ i, ContinuousOn (z i) (Ioi 0)) (hz : HasModeEnvelopes k z)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : ℝ → ℝ²} {A : ℝ}, IsModeSource p q A f →
      let G := fun i => modeIntegrand w f (z i)
      (k = 1 → p < 1 → ∫ s in Ioi (0 : ℝ), G 0 s = 0) →
      (∀ i r, r ∈ Ioc (0 : ℝ) 1 →
        |modePrimitive k p G i r| ≤ B * A * r ^ primitiveOriginExponent k i) ∧
      ∀ i r, 1 ≤ r →
        |modePrimitive k p G i r| ≤ B * A *
          (r ^ primitiveOuterExponent k p q i * Real.exp (modeExponentialRate i * r) *
            primitiveLogWeight i r) := by
  obtain ⟨C, hC, hnear, hfar⟩ := hz
  obtain ⟨_, K, _, hwK⟩ := hw.toGL.exists_bound_min
  let e := max q (p - 2) + 1 / 2
  have he : max q (p - 2) ≤ p := max_le hq (by linarith)
  have hd : 0 < √(2 : ℝ) := by positivity
  obtain ⟨P, hP, hPbound⟩ := abs_integral_from_zero_exp hd e
  obtain ⟨Q, hQ, hQbound⟩ := abs_integral_tail_exp hd e
  let D := 1 + K ^ 2 * C + 2 * C
  have hD : 0 ≤ D := by positivity
  let M := 2 * (1 + P + Q + |p - (k : ℝ)|⁻¹)
  have hM : 1 ≤ M := by dsimp [M]; linarith [inv_nonneg.mpr (abs_nonneg (p - (k : ℝ)))]
  have hM₂ : 2 ≤ M := by dsimp [M]; linarith [inv_nonneg.mpr (abs_nonneg (p - (k : ℝ)))]
  have hPM : P ≤ M := by dsimp [M]; linarith [inv_nonneg.mpr (abs_nonneg (p - (k : ℝ)))]
  have hQM : Q ≤ M := by dsimp [M]; linarith [inv_nonneg.mpr (abs_nonneg (p - (k : ℝ)))]
  have hMQ : 2 * max 1 Q ≤ M := by
    rcases le_total 1 Q with h | h
    · rw [max_eq_right h]; dsimp [M]; linarith [inv_nonneg.mpr (abs_nonneg (p - (k : ℝ)))]
    · simpa only [max_eq_left h, mul_one] using hM₂
  have hMI : 2 * max 1 |p - (k : ℝ)|⁻¹ ≤ M := by
    rcases le_total 1 |p - (k : ℝ)|⁻¹ with h | h
    · rw [max_eq_right h]; dsimp [M]; linarith
    · simpa only [max_eq_left h, mul_one] using hM₂
  refine ⟨M * D, by positivity, fun {f A} hf => ?_⟩
  let G := fun i => modeIntegrand w f (z i)
  change (k = 1 → p < 1 → ∫ s in Ioi (0 : ℝ), G 0 s = 0) → _
  intro hmom
  have hA : 0 ≤ A := by simpa using (norm_nonneg (f 1)).trans (hf.inner 1 ⟨one_pos, le_rfl⟩)
  let N := D * A
  have hN : 0 ≤ N := mul_nonneg hD hA
  have hCnear : K ^ 2 * A * C ≤ N := by
    dsimp [N, D]
    nlinarith [mul_nonneg hA (mul_nonneg (sq_nonneg K) hC), mul_nonneg hA hC]
  have hCfar : 2 * A * C ≤ N := by dsimp [N, D]; nlinarith [mul_nonneg hA (mul_nonneg (sq_nonneg K) hC)]
  have hGc i : ContinuousOn (G i) (Ioi 0) := modeIntegrand_continuousOn hw hf.continuousOn (hzc i)
  have hGs i r (hr : r ∈ Ioc (0 : ℝ) 1) :
      |G i r| ≤ N * r ^ (modeOriginExponent k i + 2) := by
    have hwsmall := (hwK r hr.1).2
    rw [min_eq_left hr.2] at hwsmall
    have hw2 := pow_le_pow_left₀ (hw.pos hr.1).le hwsmall 2
    rw [mul_pow] at hw2
    exact (modeIntegrand_inner_bound hf hr (sq_nonneg K) hC hw2 (hnear i r hr)).trans
        (mul_le_mul_of_nonneg_right hCnear (Real.rpow_nonneg hr.1.le _))
  have htail i r (hr : 0 < r) : IntegrableOn (G i) (Ioi r) :=
    integrableOn_tail_of_support (hGc i) (modeIntegrand_support hf) hr
  have hlarge i r (hr : 1 ≤ r) :
      |G i r| ≤ N * r ^ (primitiveOuterExponent k p q i -
        (if i = 0 ∨ i = 1 then 1 else 0)) * Real.exp (modeExponentialRate i * r) := by
    have h := modeIntegrand_outer_bound hw hf hr hC (hfar i r hr).1 (hfar i r hr).2
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul hCfar
      (Real.rpow_le_rpow_of_exponent_le hr ?_) (Real.rpow_nonneg (zero_le_one.trans hr) _) hN)
        (Real.exp_pos _).le)
    fin_cases i <;> simp [modePhaseExponent, modeAmplitudeExponent, primitiveOuterExponent] <;>
      (try constructor) <;> linarith [le_max_left q (p - 2), le_max_right q (p - 2)]
  have hkreal : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have h2_nonneg : 0 ≤ modeOriginExponent k 2 + 2 := by simp [modeOriginExponent]; positivity
  have h1_nonneg : 0 ≤ modeOriginExponent k 1 + 2 := by
    by_cases h : k = 1 <;> simp [modeOriginExponent, h]
  have h0_one (h : k = 1) : modeOriginExponent k 0 + 2 = 1 := by norm_num [modeOriginExponent, h]
  have hG0 (h : k = 1) s (hs : s ∈ Ioc (0 : ℝ) 1) := (h0_one h) ▸ hGs 0 s hs
  have hI0 (h : k = 1) : IntervalIntegrable (G 0) volume 0 1 :=
    intervalIntegrable_from_zero (hGc 0) hN zero_le_one one_pos (hG0 h)
  have hI1 : IntervalIntegrable (G 1) volume 0 1 :=
    intervalIntegrable_from_zero (hGc 1) hN h1_nonneg one_pos (hGs 1)
  have hI2 : IntervalIntegrable (G 2) volume 0 1 :=
    intervalIntegrable_from_zero (hGc 2) hN h2_nonneg one_pos (hGs 2)
  have hbase0 (h : k = 1) : |∫ s in (0 : ℝ)..1, G 0 s| ≤ N := by
    simpa only [Real.one_rpow, mul_one] using abs_integral_from_zero hN zero_le_one ⟨one_pos, le_rfl⟩ (hG0 h)
  have hbase1 : |∫ s in (0 : ℝ)..1, G 1 s| ≤ N := by
    simpa only [Real.one_rpow, mul_one] using abs_integral_from_zero hN h1_nonneg ⟨one_pos, le_rfl⟩ (hGs 1)
  have hbase2 : |∫ s in (0 : ℝ)..1, G 2 s| ≤ N := by
    simpa only [Real.one_rpow, mul_one] using abs_integral_from_zero hN h2_nonneg ⟨one_pos, le_rfl⟩ (hGs 2)
  have hb₀ r (hr : 1 ≤ r) : |G 0 r| ≤ N * r ^ (p - (k : ℝ) - 1) := by
    simpa [primitiveOuterExponent, modeExponentialRate] using hlarge 0 r hr
  have hb₁ r (hr : 1 ≤ r) : |G 1 r| ≤ N * r ^ (p + (k : ℝ) - 1) := by
    simpa [primitiveOuterExponent, modeExponentialRate] using hlarge 1 r hr
  have hb₂ r (hr : 1 ≤ r) : |G 2 r| ≤ N * r ^ e * Real.exp (√2 * r) := by
    simpa [primitiveOuterExponent, modeExponentialRate, e] using hlarge 2 r hr
  have hb₃ r (hr : 1 ≤ r) : |G 3 r| ≤ N * r ^ e * Real.exp (-(√2 * r)) := by
    simpa [primitiveOuterExponent, modeExponentialRate, e, neg_mul] using hlarge 3 r hr
  have hqtail r (hr : 1 ≤ r) : |∫ s in Ioi r, G 3 s| ≤ Q * N * r ^ e * Real.exp (-(√2 * r)) :=
    hQbound (htail 3 r (zero_lt_one.trans_le hr)) hN hr hb₃
  have hq1 : |∫ s in Ioi (1 : ℝ), G 3 s| ≤ Q * N :=
    (hqtail 1 le_rfl).trans (by
      simp only [Real.one_rpow, mul_one]
      exact mul_le_of_le_one_right (mul_nonneg hQ hN)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  have htail0 r (hr : 1 ≤ r) (h : p < (k : ℝ)) :
      |∫ s in Ioi r, G 0 s| ≤ (N * |p - (k : ℝ)|⁻¹) * r ^ (p - (k : ℝ)) := by
    rw [abs_of_neg (sub_neg.mpr h), ← div_eq_mul_inv]
    exact abs_integral_tail_power hN (sub_neg.mpr h) hr (htail _ _ (zero_lt_one.trans_le hr)) hb₀
  have hscale {s T : ℝ} (hs : 0 ≤ s) (hT : T ≤ M) :
      T * N * s ≤ (M * D) * A * s := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hN) hs).trans_eq (by dsimp [N]; ring)
  have hlargeScale {s L T : ℝ} (hs : 0 ≤ s) (hL : 1 ≤ L) (hT : T ≤ M) :
      T * N * s ≤ (M * D) * A * (s * L) := by
    exact (hscale hs hT).trans (by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hL)
  constructor
  · intro i r hr
    fin_cases i
    · by_cases hk₁ : k = 1
      · simp [modePrimitive, hk₁, primitiveOriginExponent]
        exact (abs_integral_from_zero hN zero_le_one hr (hG0 hk₁)).trans (by
          rw [show (1 : ℝ) + 1 = 2 by norm_num]
          simpa using hscale (T := 1) (Real.rpow_nonneg hr.1.le (2 : ℝ)) hM)
      · have hk₂ : 2 ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
        have hK : 2 - (k : ℝ) ≤ 0 := by linarith
        have hG s (hs : s ∈ Ioc (0 : ℝ) 1) : |G 0 s| ≤ N * s ^ (2 - (k : ℝ)) := by
          simpa [modeOriginExponent, sub_eq_add_neg, add_comm] using hGs 0 s hs
        by_cases hpk : (k : ℝ) ≤ p
        · simp [modePrimitive, primitiveOriginExponent, hk₁, hpk]
          rw [← abs_neg (∫ s in (1 : ℝ)..r, G 0 s), intervalIntegral.integral_symm, neg_neg]
          exact (abs_integral_to_one_bound (hGc 0) hK hN hr hG).trans
            (by simpa using hscale (Real.rpow_nonneg hr.1.le (2 - (k : ℝ))) hM)
        · simp [modePrimitive, primitiveOriginExponent, hk₁, hpk]
          let J := max 1 |p - (k : ℝ)|⁻¹ * N
          have hJ : 0 ≤ J := by positivity
          have h1 := htail0 1 le_rfl (lt_of_not_ge hpk)
          have hbase : |∫ s in Ioi (1 : ℝ), G 0 s| ≤ J := by
            rw [Real.one_rpow, mul_one] at h1
            exact h1.trans (by dsimp [J]; rw [mul_comm N]; gcongr; exact le_max_right _ _)
          have hG' s (hs : s ∈ Ioc (0 : ℝ) 1) : |G 0 s| ≤ J * s ^ (2 - (k : ℝ)) :=
            (hG s hs).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hN (le_max_left _ _))
              (Real.rpow_nonneg hs.1.le _))
          exact (abs_integral_tail_small_bound (hGc 0) hK hJ hr (htail 0 r hr.1) hbase hG').trans
            (by simpa only [J, mul_assoc] using hscale (Real.rpow_nonneg hr.1.le (2 - (k : ℝ))) hMI)
    · simp [modePrimitive, primitiveOriginExponent]
      have h := abs_integral_from_zero hN h1_nonneg hr (hGs 1)
      rw [show modeOriginExponent k 1 + 2 + 1 = 3 + modeOriginExponent k 1 by ring] at h
      exact h.trans (by simpa using hscale (Real.rpow_nonneg hr.1.le (3 + modeOriginExponent k 1)) hM)
    · simp [modePrimitive, primitiveOriginExponent]
      have h : |∫ s in (0 : ℝ)..r, G 2 s| ≤ N * r ^ ((k : ℝ) + 3) := by
        simpa [modeOriginExponent, show (k : ℝ) + 2 + 1 = k + 3 by ring] using
          abs_integral_from_zero hN h2_nonneg hr (hGs 2)
      exact h.trans (by simpa using hscale (Real.rpow_nonneg hr.1.le ((k : ℝ) + 3)) hM)
    · simp only [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, modePrimitive, Fin.reduceEq,
        ite_false, ite_true, abs_neg, primitiveOriginExponent, Matrix.cons_val_three]
      change |∫ s in Ioi r, G 3 s| ≤ (M * D) * A * r ^ (-(k : ℝ))
      let J := max 1 Q * N
      have hJ : 0 ≤ J := by positivity
      have hbase := hq1.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Q) hN)
      have hG s (hs : s ∈ Ioc (0 : ℝ) 1) : |G 3 s| ≤ J * s ^ (-(k : ℝ)) := by
        have h := hGs 3 s hs
        have he : modeOriginExponent k 3 + 2 = -(k : ℝ) := by simp [modeOriginExponent]
        rw [he] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left hN (le_max_left _ _)) (Real.rpow_nonneg hs.1.le _))
      exact (abs_integral_tail_small_bound (hGc 3) (by linarith) hJ hr (htail 3 r hr.1) hbase hG).trans
        (by simpa only [J, mul_assoc] using hscale (Real.rpow_nonneg hr.1.le (-(k : ℝ))) hMQ)
  · intro i r hr
    have hr0 := zero_lt_one.trans_le hr
    have hl : 1 ≤ 1 + Real.log r := by linarith [Real.log_nonneg hr]
    fin_cases i
    · change |modePrimitive k p G 0 r| ≤ _
      simp [modePrimitive, primitiveOuterExponent, modeExponentialRate, primitiveLogWeight]
      by_cases hk₁ : k = 1
      · rw [ite_eq_left hk₁]
        by_cases hp₁ : 1 ≤ p
        · exact (abs_integral_from_zero_power_large (hGc 0) hN (by rw [hk₁]; norm_cast; linarith) hr
            (hI0 hk₁) (hbase0 hk₁) hb₀).trans (by
              simpa using hscale (show 0 ≤ r ^ (p - (k : ℝ)) * (1 + Real.log r) by positivity) hM)
        · have hsmall : p < (k : ℝ) := by simpa [hk₁] using lt_of_not_ge hp₁
          have hi : IntegrableOn (G 0) (Ioi 0) := by
            rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
            exact (hI0 hk₁).1.union (htail 0 1 one_pos)
          rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hr0.le, hmom hk₁ (lt_of_not_ge hp₁), zero_sub, abs_neg]
          refine (htail0 r hr hsmall).trans ?_
          rw [mul_comm N]
          exact hlargeScale (Real.rpow_nonneg hr0.le _) hl
            ((le_max_right _ _).trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans hMI))
      · rw [ite_eq_right hk₁]
        by_cases hpk : (k : ℝ) ≤ p
        · rw [ite_eq_left hpk]
          have he : 0 ≤ p - (k : ℝ) := sub_nonneg.mpr hpk
          refine (abs_from_one_power hN hr hb₀).trans ?_
          rw [max_eq_left he]
          have hle : r ^ (p - (k : ℝ)) * Real.log r ≤ r ^ (p - (k : ℝ)) * (1 + Real.log r) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hr0.le _)
          exact (mul_le_mul_of_nonneg_left hle hN).trans (by
            simpa using hscale (show 0 ≤ r ^ (p - (k : ℝ)) * (1 + Real.log r) by positivity) hM)
        · rw [ite_eq_right hpk, abs_neg]
          refine (htail0 r hr (lt_of_not_ge hpk)).trans ?_
          rw [mul_comm N]
          exact hlargeScale (Real.rpow_nonneg hr0.le _) hl
            ((le_max_right _ _).trans ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans hMI))
    · simp [modePrimitive, primitiveOuterExponent, modeExponentialRate, primitiveLogWeight]
      exact (abs_integral_from_zero_power_large (hGc 1) hN (by linarith) hr hI1 hbase1 hb₁).trans
        (by simpa using hscale (show 0 ≤ r ^ (p + (k : ℝ)) * (1 + Real.log r) by positivity) hM)
    · simp [modePrimitive, primitiveOuterExponent, modeExponentialRate, primitiveLogWeight]
      have h := hPbound (hGc 2) hN hr hI2 hbase2 hb₂
      exact h.trans (by
        simpa only [mul_assoc, e, one_div] using hscale (s := r ^ e * Real.exp (√2 * r)) (by positivity) hPM)
    · simp [modePrimitive, primitiveOuterExponent, modeExponentialRate, primitiveLogWeight, neg_mul]
      exact (hqtail r hr).trans (by
        simpa only [mul_assoc, e, one_div] using hscale (s := r ^ e * Real.exp (-(√2 * r))) (by positivity) hQM)

end GPFilament
