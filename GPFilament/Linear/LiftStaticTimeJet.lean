/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.LiftGramParameter
import GPFilament.Linear.LiftEnergyRadial

/-! # The exterior time jet in the rotated material translation -/

@[expose] public noncomputable section

open Set Metric

namespace GPFilament.LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The time derivative of the logarithmic modulus and phase correction has an inverse-radius envelope. -/
theorem modulus_time_le {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) :
    ‖derivWithin (μ s y) (Icc 0 B.T) t‖ ≤
      (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 9) / ‖y‖ := by
  obtain ⟨hεr,hy'⟩ := gram_scaled_radius H hd hy
  let r := ‖y‖
  let ε := B.ε
  have he := H.toIsMovingTube.positive.2.2.1
  have hr₁ : 1 ≤ r := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hK := (H.scales.1.trans_le H.scales.2.1).le
  have h := H.modulusJets 0 0 1 (by decide) (by decide) s y hr hy'
  norm_num only [Nat.cast_zero,Nat.cast_one,sub_zero,neg_zero,Real.rpow_zero,mul_one,
    Nat.one_ne_zero,ite_false,ite_true,Real.rpow_neg_one] at h
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := ⟨by linarith [H.scales.2.2.2.2.2.1],hy'⟩
  let u : Fin 0 → ℝ² := fun _ ↦ 0
  have ht := H.scales.2.2.2.2.2.2.2.2
  have ht' := gram_hasDeriv_jet_t H.toIsMovingTube.positive.2.1 hD hyD H.tubeSmooth.2.2 ht s 0 u
  have heq : derivWithin (μ s y) (Icc 0 B.T) t = tubeJet B.T μ 0 0 1 s y t u := by
    simpa only [gramJetValue_zero] using ht'.derivWithin (uniqueDiffOn_Icc H.toIsMovingTube.positive.2.1 t ht)
  rw [heq]
  refine (gram_jet_eval_le u (fun i ↦ Fin.elim0 i) 0 1 s y t).trans (h.trans ?_)
  have hp := mul_le_mul_of_nonneg_left (modulus_log_le P he.le hr₁ hεr) hK
  have hp' := mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr hr₀.le)
  have heA := Real.rpow_le_self_of_le_one he.le he₁ (by norm_num : (1 : ℝ) ≤ 15 / 8)
  have heB := Real.rpow_le_self_of_le_one he.le he₁ (by norm_num : (1 : ℝ) ≤ 9 / 8)
  have heA' := heA.trans ((le_div_iff₀ hr₀).2 hεr)
  have heB' := heB.trans ((le_div_iff₀ hr₀).2 hεr)
  have hdecay : r ^ (-2 : ℝ) ≤ r⁻¹ := by
    rw [Real.rpow_neg hr₀.le,Real.rpow_two,← one_div,← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hr₀
      (by nlinarith only [mul_le_mul_of_nonneg_right hr₁ hr₀.le])
  have hdecay' : ε ^ (9 / 8 : ℝ) * r ^ (-2 : ℝ) ≤ r⁻¹ :=
    (mul_le_of_le_one_left (Real.rpow_nonneg hr₀.le _) (heB.trans he₁)).trans hdecay
  dsimp only [r,ε] at hp' heA' heB' hdecay'
  rw [add_div]
  simp only [div_eq_mul_inv] at heA' heB' ⊢
  nlinarith only [hp',heA',heB',hdecay']

/-- Only the symmetric part of the velocity gradient enters the divergence. -/
theorem lift_divergence_le {w K P B μ t} (H : IsLiftBackground w K P B μ t) (x : EuclideanSpace ℝ (Fin 3)) :
    |fieldDivergence (B.Y · t) x| ≤ 3 * K := by
  let e (i : Fin 3) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have h (i : Fin 3) : |fderiv ℝ (B.Y · t) x (e i) i| ≤ K := by
    have hh := H.strain x (e i)
    simpa [e,EuclideanSpace.inner_single_right,EuclideanSpace.single,PiLp.norm_single] using hh
  unfold fieldDivergence
  change |∑ i : Fin 3, fderiv ℝ (B.Y · t) x (e i) i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

theorem rotated_time_components {r A B : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {z z' m : ℂ} {b : ℝ}
    (hreal : |z.re| ≤ A / r ^ 2) (himag : |z.im| ≤ A / r)
    (hreal' : |z'.re| ≤ A / r ^ 2) (himag' : |z'.im| ≤ A / r)
    (hm : ‖m‖ ≤ B / r) (hb : |b| ≤ B) :
    let G := Complex.I * (m * z + z' + (b : ℂ) * z)
    |G.re| ≤ (A + 3 * A * B) / r ∧ |G.im| ≤ (A + 3 * A * B) / r ^ 2 := by
  intro G
  have hr₀ := zero_lt_one.trans_le hr
  have hsmall : A / r ^ 2 ≤ A / r :=
    div_le_div_of_nonneg_left hA hr₀ (by nlinarith only [mul_le_mul_of_nonneg_right hr hr₀.le])
  have hmre := (Complex.abs_re_le_norm m).trans hm
  have hmim := (Complex.abs_im_le_norm m).trans hm
  have hab (u v : ℝ) (hu : |u| ≤ B / r) (hv : |v| ≤ A / r) :
      |u * v| ≤ A * B / r ^ 2 := by
    rw [abs_mul]
    exact (mul_le_mul hu hv (abs_nonneg _) (div_nonneg hB hr₀.le)).trans_eq (by ring)
  have he : |(m * z).re| ≤ 2 * A * B / r ^ 2 := by
    rw [Complex.mul_re]
    exact ((abs_sub _ _).trans (add_le_add (hab _ _ hmre (hreal.trans hsmall))
      (hab _ _ hmim himag))).trans_eq (by ring)
  have hi : |(m * z).im| ≤ 2 * A * B / r := by
    rw [Complex.mul_im]
    refine ((abs_add_le _ _).trans (add_le_add (hab _ _ hmre himag)
      (hab _ _ hmim (hreal.trans hsmall)))).trans ?_
    rw [← add_div,show A * B + A * B = 2 * A * B by ring]
    exact div_le_div_of_nonneg_left (by positivity) hr₀
      (by nlinarith only [mul_le_mul_of_nonneg_right hr hr₀.le])
  have hbre : |((b : ℂ) * z).re| ≤ A * B / r ^ 2 := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul]
    exact (mul_le_mul hb hreal (abs_nonneg _) hB).trans_eq (by ring)
  have hbim : |((b : ℂ) * z).im| ≤ A * B / r := by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul]
    exact (mul_le_mul hb himag (abs_nonneg _) hB).trans_eq (by ring)
  unfold G
  have hrot (x : ℂ) : |(Complex.I * x).re| = |x.im| ∧ |(Complex.I * x).im| = |x.re| := by
    simp [Complex.mul_re,Complex.mul_im]
  rw [(hrot _).1,(hrot _).2]
  constructor
  · have h := (abs_add_le ((m * z).im + z'.im) ((b : ℂ) * z).im).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hi himag')) hbim)
    simpa only [Complex.add_im] using h.trans_eq (by ring :
      2 * A * B / r + A / r + A * B / r = (A + 3 * A * B) / r)
  · have h := (abs_add_le ((m * z).re + z'.re) ((b : ℂ) * z).re).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add he hreal')) hbre)
    simpa only [Complex.add_re] using h.trans_eq (by ring :
      2 * A * B / r ^ 2 + A / r ^ 2 + A * B / r ^ 2 = (A + 3 * A * B) / r ^ 2)

end GPFilament.LiftStatic

end
