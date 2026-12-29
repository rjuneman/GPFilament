/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramCoordinates
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftTube

/-! # Bounds for the normal jets and their parameter derivatives in the Gram density -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The scaled distance of a point in the disc is bounded by the physical tube diameter. -/
theorem gram_scaled_radius {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) {y : ℝ²} (hy : ‖y‖ ≤ B.R) :
    B.ε * ‖y‖ ≤ 4 ∧ ‖y‖ < 8 * B.d / B.ε := by
  have he := H.toIsMovingTube.positive.2.2.1
  have h := (le_div_iff₀ he).1 (show ‖y‖ ≤ 4 * B.d / B.ε from hy)
  refine ⟨by linarith, ?_⟩
  rw [LiftGeometry.radius_eq]
  linarith [LiftGeometry.radius_pos H.toIsMovingTube]

/-- The first transverse phase jet and either of its first parameter derivatives decay as inverse radius. -/
theorem gram_phase_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) {k q : ℕ} (hk : k ≤ 1) (hq : q ≤ 1) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T B.Θ 1 k q s y t‖ ≤ (16 * K) / ‖y‖ := by
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr)
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have h := H.phaseJets 1 k q le_rfl (by omega) (by omega) s y hr hy'
  simp only [hq, ite_true] at h
  calc
    _ ≤ K * B.ε * (1 + |Real.log (B.ε * ‖y‖)|) := h
    _ = K * (B.ε * (1 + |Real.log (B.ε * ‖y‖)|)) := by ring
    _ ≤ K * (16 / ‖y‖) := mul_le_mul_of_nonneg_left
      (phase_log_le H.toIsMovingTube.positive.2.2.1 hr₀ hεr) hK
    _ = _ := by ring

/-- Uniform envelope for the normal modulus jet, including a time derivative. -/
theorem gram_modulus_normal_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) {k q : ℕ} (hk : k ≤ 1) (hq : q ≤ 1)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T μ 1 k q s y t‖ ≤
      (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 21) / ‖y‖ ^ 2 := by
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  let r := ‖y‖
  let A := K * (4 * (P.factorial : ℝ) * Real.exp 1)
  have he := H.toIsMovingTube.positive.2.2.1
  have hr₁ : 1 ≤ r := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp : K * B.ε * (1 + Real.log r) ^ P ≤ A := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (modulus_log_le P he.le hr₁ hεr) hK
  have h₁ : B.ε ^ (15 / 8 : ℝ) * r⁻¹ ≤ 4 / r ^ 2 := by
    have hh := Real.rpow_le_self_of_le_one he.le he₁ (by norm_num : (1:ℝ) ≤ 15/8)
    have hh' : B.ε ^ (15 / 8 : ℝ) ≤ 4 / r := hh.trans ((le_div_iff₀ hr₀).2 hεr)
    calc
      _ ≤ (4 / r) * r⁻¹ := mul_le_mul_of_nonneg_right hh' (inv_nonneg.mpr hr₀.le)
      _ = _ := by field_simp
  have h₂ : B.ε ^ (9 / 8 : ℝ) * (r ^ 3)⁻¹ ≤ 1 / r ^ 2 := by
    have hi : B.ε ^ (9 / 8 : ℝ) ≤ 1 := Real.rpow_le_one he.le he₁ (by norm_num)
    calc
      _ ≤ 1 * (r ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hi (by positivity)
      _ ≤ _ := by
        rw [one_mul, ← one_div]
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        rw [pow_succ]
        exact le_mul_of_one_le_right (sq_nonneg r) hr₁
  have h₃ : B.ε ^ (9 / 8 : ℝ) * B.ε ≤ 16 / r ^ 2 := by
    have hh := Real.rpow_le_self_of_le_one he.le he₁ (by norm_num : (1:ℝ) ≤ 9/8)
    refine (mul_le_mul_of_nonneg_right hh he.le).trans ?_
    apply (le_div_iff₀ (sq_pos_of_pos hr₀)).2
    nlinarith only [pow_le_pow_left₀ (mul_nonneg he.le hr₀.le) hεr 2]
  have h := H.modulusJets 1 k q (by omega) (by omega) s y hr hy'
  change _ ≤ (A + 21) / r ^ 2
  have hp' : K * B.ε * (1 + Real.log r) ^ P * (r ^ 2)⁻¹ ≤ A * (r ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (sq_nonneg r))
  have hn₂ : ‖y‖ ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    change r ^ (-2 : ℝ) = (r ^ 2)⁻¹
    rw [Real.rpow_neg hr₀.le, Real.rpow_two]
  have hn₃ : ‖y‖ ^ (-3 : ℝ) = (r ^ 3)⁻¹ := by
    change r ^ (-3 : ℝ) = (r ^ 3)⁻¹
    rw [Real.rpow_neg hr₀.le]
    norm_cast
  have hn₁ : ‖y‖ ^ (-1 : ℝ) = r⁻¹ := Real.rpow_neg_one _
  rcases Nat.eq_zero_or_pos q with rfl | hq'
  · norm_num only [Nat.cast_one, ite_true, add_zero, show (-1 - 1 : ℝ) = -2 by norm_num] at h
    rw [hn₂,hn₁] at h
    refine h.trans ((add_le_add hp' h₁).trans ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    nlinarith only [inv_nonneg.mpr (sq_nonneg r)]
  · have hq1 : q = 1 := by omega
    subst q
    norm_num only [Nat.cast_one, Nat.one_ne_zero, ite_false, sub_self, Real.rpow_zero, mul_one] at h
    rw [hn₂,hn₁,hn₃,mul_add] at h
    exact h.trans ((add_le_add (add_le_add hp' h₁) (add_le_add h₂ h₃)).trans_eq (by ring))

/-- The factor logarithmic in the profile loses at most a square root of the radius. -/
theorem gram_modulus_log_sqrt (P : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (1 + Real.log r) ^ P ≤
      ((2 : ℝ) ^ P * (P.factorial : ℝ) * Real.exp (1 / 2)) * Real.sqrt r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hP : (0 : ℝ) < P.factorial := by exact_mod_cast Nat.factorial_pos P
  have hh := (div_le_iff₀ hP).1
    (Real.pow_div_factorial_le_exp (x := (1 + Real.log r) / 2)
      (by linarith [Real.log_nonneg hr]) P)
  have he : Real.exp ((1 + Real.log r) / 2) = Real.exp (1 / 2) * Real.sqrt r := by
    rw [add_div, Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr₀]
    congr 2
    ring
  rw [he] at hh
  calc
    _ = (2 : ℝ) ^ P * (((1 + Real.log r) / 2) ^ P) := by rw [← mul_pow]; congr 1; ring
    _ ≤ (2 : ℝ) ^ P * (Real.exp (1 / 2) * Real.sqrt r * (P.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- Uniform smallness of the normal modulus jet after weighting by the radius squared. -/
theorem gram_modulus_normal_small {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T μ 1 0 0 s y t‖ ≤
      ((2 * K * ((2 : ℝ) ^ P * (P.factorial : ℝ) * Real.exp (1 / 2)) + 4) *
        Real.sqrt B.ε) / ‖y‖ ^ 2 := by
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  let r := ‖y‖
  let A := (2 : ℝ) ^ P * (P.factorial : ℝ) * Real.exp (1 / 2)
  have he := H.toIsMovingTube.positive.2.2.1
  have hr₁ : 1 ≤ r := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have hh : Real.sqrt B.ε * Real.sqrt r ≤ 2 := by
    rw [← Real.sqrt_mul he.le]
    exact (Real.sqrt_le_sqrt hεr).trans_eq (by norm_num)
  have hεsqrt : B.ε * Real.sqrt r ≤ 2 * Real.sqrt B.ε := by
    calc
      _ = Real.sqrt B.ε * (Real.sqrt B.ε * Real.sqrt r) := by
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt he.le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  have hp : K * B.ε * (1 + Real.log r) ^ P ≤ 2 * K * A * Real.sqrt B.ε := by
    calc
      _ ≤ K * B.ε * (A * Real.sqrt r) :=
        mul_le_mul_of_nonneg_left (gram_modulus_log_sqrt P hr₁) (mul_nonneg hK he.le)
      _ = K * A * (B.ε * Real.sqrt r) := by ring
      _ ≤ K * A * (2 * Real.sqrt B.ε) := mul_le_mul_of_nonneg_left hεsqrt (by positivity)
      _ = _ := by ring
  have hpow : B.ε ^ (15 / 8 : ℝ) ≤ B.ε * Real.sqrt B.ε := by
    calc
      _ ≤ B.ε ^ (1 + 1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
      _ = _ := by rw [Real.rpow_add he, Real.rpow_one, Real.sqrt_eq_rpow]
  have hq : B.ε ^ (15 / 8 : ℝ) * r⁻¹ ≤ (4 * Real.sqrt B.ε) / r ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hr₀)).2
    calc
      _ = B.ε ^ (15 / 8 : ℝ) * r := by field_simp
      _ ≤ (B.ε * Real.sqrt B.ε) * r := mul_le_mul_of_nonneg_right hpow hr₀.le
      _ = B.ε * r * Real.sqrt B.ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hεr (Real.sqrt_nonneg _)
  have h := H.modulusJets 1 0 0 (by decide) (by decide) s y hr hy'
  simp only [Nat.cast_one, ite_true, add_zero] at h
  rw [show (-1 - 1 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hr₀.le,
      Real.rpow_two, Real.rpow_neg_one] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (sq_nonneg r))) hq).trans_eq
    (by rw [div_eq_mul_inv, div_eq_mul_inv]; ring))


/-- The added phase is uniformly small on the annulus, including at the scale of the cutoff. -/
theorem gram_phase_jet_small {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T B.Θ 1 0 0 s y t‖ ≤ 6 * K * Real.sqrt B.ε := by
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  have he := H.toIsMovingTube.positive.2.2.1
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hx : B.ε ≤ B.ε * ‖y‖ := le_mul_of_one_le_right he.le hr₁
  have hloglo := Real.log_le_log he hx
  have hloghi := Real.log_le_log (mul_pos he hr₀) hεr
  have hlog4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hlog : |Real.log (B.ε * ‖y‖)| ≤ |Real.log B.ε| + 3 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [neg_le_abs (Real.log B.ε)]
    · linarith [abs_nonneg (Real.log B.ε)]
  have hs : Real.sqrt B.ε ≤ 1 := Real.sqrt_le_one.mpr he₁
  have hes : B.ε ≤ Real.sqrt B.ε := by
    calc
      B.ε = Real.sqrt B.ε * Real.sqrt B.ε := (Real.mul_self_sqrt he.le).symm
      _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) hs
  have hlogs := Real.abs_log_mul_self_rpow_lt B.ε (1 / 2) he he₁ (by norm_num)
  rw [← Real.sqrt_eq_rpow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hlogs
  have hεlog : B.ε * |Real.log B.ε| ≤ 2 * Real.sqrt B.ε := by
    calc
      B.ε * |Real.log B.ε| = Real.sqrt B.ε * (|Real.log B.ε| * Real.sqrt B.ε) := by
        rw [mul_left_comm, Real.mul_self_sqrt he.le, mul_comm]
      _ ≤ Real.sqrt B.ε * 2 := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
  have h := H.phaseJets 1 0 0 (by decide) (by decide) (by decide) s y hr hy'
  simp only [Nat.zero_le, ite_true] at h
  calc
    _ ≤ K * B.ε * (1 + |Real.log (B.ε * ‖y‖)|) := h
    _ ≤ K * B.ε * (1 + (|Real.log B.ε| + 3)) := by gcongr
    _ = K * (B.ε * |Real.log B.ε| + 4 * B.ε) := by ring
    _ ≤ K * (2 * Real.sqrt B.ε + 4 * Real.sqrt B.ε) := by gcongr
    _ = _ := by ring


/-- A uniform bound for the modulus correction and its first parameter derivatives. -/
theorem gram_modulus_zero_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) {k q : ℕ} (hk : k ≤ 1) (hq : q ≤ 1)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖tubeJet B.T μ 0 k q s y t‖ ≤ K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3 := by
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  have he := H.toIsMovingTube.positive.2.2.1
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have hi : ‖y‖⁻¹ ≤ 1 := (inv_le_one₀ hr₀).2 hr₁
  have hp := mul_le_mul_of_nonneg_left (modulus_log_le P he.le hr₁ hεr) hK
  have hh : K * B.ε * (1 + Real.log ‖y‖) ^ P * ‖y‖⁻¹ ≤
      K * (4 * (P.factorial : ℝ) * Real.exp 1) :=
    ((mul_le_of_le_one_right (mul_nonneg (mul_nonneg hK he.le) (pow_nonneg (by linarith [Real.log_nonneg hr₁]) _)) hi)).trans (by simpa only [mul_assoc] using hp)
  have he' : B.ε ^ (15/8 : ℝ) ≤ 1 := Real.rpow_le_one he.le he₁ (by norm_num)
  have h := H.modulusJets 0 k q (by omega) (by omega) s y hr hy'
  rcases Nat.eq_zero_or_pos q with rfl | hq'
  · simp only [Nat.cast_zero,sub_zero,neg_zero,Real.rpow_zero,mul_one,ite_true,add_zero,Real.rpow_neg_one] at h
    linarith only [h,hh,he']
  · have hq1 : q = 1 := by omega
    subst q
    norm_num only [Nat.cast_zero,Nat.cast_one,sub_zero,neg_zero,Real.rpow_zero,mul_one,
      Nat.one_ne_zero,ite_false,ite_true,Real.rpow_neg_one] at h
    have hpow : B.ε ^ (9 / 8 : ℝ) ≤ 1 := Real.rpow_le_one he.le he₁ (by norm_num)
    have hri : ‖y‖ ^ (-2 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hr₀.le,Real.rpow_two,← inv_pow]
      exact pow_le_one₀ (inv_nonneg.mpr hr₀.le) hi
    have hex : B.ε ^ (9 / 8 : ℝ) * (‖y‖ ^ (-2 : ℝ) + 1) ≤ 2 :=
      (mul_le_of_le_one_left (by positivity) hpow).trans (by linarith)
    linarith only [h,hh,he',hex]


end GPFilament.LiftSize

end
