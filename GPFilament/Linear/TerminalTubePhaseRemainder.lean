/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeDilation
public import GPFilament.Linear.TerminalTubeSeparate
import GPFilament.Inner.LeadingProfileBase

/-! # The cut relative phase in the terminal tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem abs_log_mul_le {a r : ℝ} (ha : 0 < a) (hr : 1 ≤ r) (har : a * r ≤ 1) :
    |Real.log (a * r)| ≤ |Real.log a| := by
  have ha₁ : a ≤ 1 := (le_mul_of_one_le_right ha.le hr).trans har
  rw [abs_of_nonpos (Real.log_nonpos (by positivity) har),
    abs_of_nonpos (Real.log_nonpos ha.le ha₁)]
  exact neg_le_neg (Real.log_le_log ha (le_mul_of_one_le_right ha.le hr))

private theorem log_radius_le {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    r * (1 + |Real.log r|) ≤ 1 := by
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at H
  rw [abs_of_nonpos (Real.log_nonpos hr.le hr₁)]
  have he := mul_le_mul_of_nonneg_left H hr.le
  rw [mul_sub, mul_inv_cancel₀ hr.ne', mul_one] at he
  nlinarith only [he]

private theorem normal_phase_power {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (i : ℕ) :
    a ^ i * (a * r) ^ (1 - i : ℝ) = a * r ^ (1 - i : ℝ) := by
  rw [Real.mul_rpow ha.le hr.le, ← mul_assoc, ← Real.rpow_natCast a i, ← Real.rpow_add ha]
  ring_nf
  rw [Real.rpow_one, mul_comm]

private theorem cut_norm (y : ℝ²) : ‖phaseCutoff y‖ ≤ 1 := by
  unfold phaseCutoff
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

set_option maxHeartbeats 1500000 in
theorem phase_relative_bounds :
    ∃ B ≥ 1, ∀ {T ρ ε M : ℝ} {f : (ℝ × ℝ) → ℝ² → ℝ}, 0 < T → 0 < ρ → ρ ≤ 1 →
      0 < ε → 1 ≤ |Real.log ε| → 0 ≤ M →
      (let D : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}
       ContDiffOn ℝ ∞ (uncurry f) (uSet (Icc 0 T) ×ˢ D)) →
      (∀ i k q, i + k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ z : ℝ²,
        0 < ‖z‖ → ‖z‖ < ρ →
        ‖tubeJet T (fun s y t ↦ f (s,t) y) i k q s z t‖ ≤
          M * ‖z‖ ^ (1 - i : ℝ) * (if i ≤ 1 then 1 + |Real.log ‖z‖| else 1)) →
      let h (s : ℝ) (y : ℝ²) (t : ℝ) := phaseCutoff y * f (s,t) (ε • y)
      (∀ k q, k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², ε * ‖y‖ < ρ →
        ‖tubeJet T h 0 k q s y t‖ ≤ M) ∧
      (∀ i k q, 1 ≤ i → i + k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ²,
        ε * ‖y‖ < ρ → ‖y‖ ≤ 8 → ‖tubeJet T h i k q s y t‖ ≤ B * M * ε * |Real.log ε|) ∧
      ∀ i k q, 1 ≤ i → i + k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ²,
        ε * ‖y‖ < ρ → 4 ≤ ‖y‖ →
        ‖tubeJet T h i k q s y t‖ ≤ M * ε *
          (if i = 1 then 1 + |Real.log (ε * ‖y‖)| else ‖y‖ ^ (1 - i : ℝ)) := by
  obtain ⟨A,hA,hCut⟩ := compact_model_bound (V := (univ : Set ℝ²))
    (T := closedBall 0 8) isOpen_univ (isCompact_closedBall (0 : ℝ²) 8) (subset_univ _)
      LeadingProfile.cutoff_smooth.contDiffOn 3
  let B := max 1 (128*A)
  refine ⟨B,le_max_left _ _,?_⟩
  intro T ρ ε M f hT hρ hρ₁ hε hlog hM hf hF h
  let D : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}
  let V : Set ℝ² := (fun z : ℝ² ↦ ε • z) ⁻¹' D
  let g (p : ℝ × ℝ) (y : ℝ²) := f p (ε • y)
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hV : IsOpen V := hD.preimage (continuous_id.const_smul ε)
  have hg : ContDiffOn ℝ ∞ (uncurry g) (uSet (Icc 0 T) ×ˢ V) :=
    hf.comp (contDiff_fst.prodMk (contDiff_snd.const_smul ε)).contDiffOn
      (fun _ hp ↦ ⟨hp.1,hp.2⟩)
  have hz (y : ℝ²) : ‖ε • y‖ = ε * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
  have hbound (i k q : ℕ) (hik : i+k ≤ 3) (hq : q ≤ 2) (s t : ℝ) (ht : t ∈ Icc 0 T)
      (y : ℝ²) (hy : y ∈ V) :
      ‖tubeJet T (fun s y t ↦ g (s,t) y) i k q s y t‖ ≤ M * ε *
        (‖y‖ ^ (1 - i : ℝ) * (if i ≤ 1 then 1 + |Real.log (ε * ‖y‖)| else 1)) := by
    have hy' : ε • y ∈ D := hy
    have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr (right_ne_zero_of_smul (norm_pos_iff.mp hy'.1))
    change ‖tubeJet T (fun s y t ↦ f (s,t) (ε • y)) i k q s y t‖ ≤ _
    rw [tubeJet_normal_dilate hT ht hD hf ε hy', norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le _)]
    calc
      _ ≤ ε^i * (M * ‖ε • y‖ ^ (1 - i : ℝ) *
          (if i ≤ 1 then 1 + |Real.log ‖ε • y‖| else 1)) :=
        mul_le_mul_of_nonneg_left (hF i k q hik hq s t ht _ hy'.1 hy'.2) (by positivity)
      _ = _ := by rw [hz]; rw [show ε ^ i * (M * (ε * ‖y‖) ^ (1 - ↑i : ℝ) *
          (if i ≤ 1 then 1 + |Real.log (ε * ‖y‖)| else 1)) =
          M * (ε ^ i * (ε * ‖y‖) ^ (1 - ↑i : ℝ)) *
          (if i ≤ 1 then 1 + |Real.log (ε * ‖y‖)| else 1) by ring, normal_phase_power hε hy₀]; ring
  have hzero (i k q : ℕ) (s t : ℝ) (ht : t ∈ Icc 0 T) (y : ℝ²) (hy : ‖y‖ < 1) :
      tubeJet T h i k q s y t = 0 := by
    have he : EqOn (uncurry (fun p y ↦ phaseCutoff y * g p y)) (uncurry (fun _ _ ↦ (0:ℝ)))
        (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) 1) := by
      intro p hp
      dsimp only [uncurry]
      rw [LeadingProfile.cutoff_zero (mem_ball_zero_iff.mp hp.2).le, zero_mul]
    rw [tubeJet_eqOn ht isOpen_ball (mem_ball_zero_iff.mpr hy) he i k q]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [tubeJet]
    · simp [tubeJet, iteratedFDeriv_const_of_ne hi.ne']
  refine ⟨?_,?_,?_⟩
  · intro k q hk hq s t ht y hy
    by_cases hr : ‖y‖ < 1
    · simpa only [hzero 0 k q s t ht y hr, norm_zero] using hM
    have hy₀ : 0 < ε * ‖y‖ := mul_pos hε (zero_lt_one.trans_le (le_of_not_gt hr))
    have hyV : y ∈ V := ⟨by rwa [hz], by rwa [hz]⟩
    have hcut (j : ℕ) (hj : j ≤ 0) : ‖iteratedFDeriv ℝ j phaseCutoff y‖ ≤ 1 := by
      have h : j = 0 := by omega
      subst j
      simpa only [norm_iteratedFDeriv_zero] using cut_norm y
    refine (tubeJet_cutoff hT hV hg LeadingProfile.cutoff_smooth.contDiffOn ht hyV 0 k q
      hcut (B := M) ?_).trans_eq (by ring)
    intro j hj
    have h : j = 0 := by omega
    subst j
    refine (hbound 0 k q (by omega) hq s t ht y hyV).trans ?_
    simp only [Nat.cast_zero,sub_zero, Real.rpow_one, ite_eq_left (by decide : (0 : ℕ) ≤ 1)]
    rw [show M * ε * (‖y‖ * (1 + |Real.log (ε * ‖y‖)|)) =
      M * ((ε * ‖y‖) * (1 + |Real.log (ε * ‖y‖)|)) by ring]
    exact mul_le_of_le_one_right hM (log_radius_le hy₀ (hy.le.trans hρ₁))
  · intro i k q hi hik hq s t ht y hy hy₈
    by_cases hr : ‖y‖ < 1
    · rw [hzero i k q s t ht y hr, norm_zero]
      exact mul_nonneg (by positivity [show 0 ≤ B from zero_le_one.trans (le_max_left _ _)])
        (abs_nonneg _)
    have hr₁ : 1 ≤ ‖y‖ := le_of_not_gt hr
    have hyV : y ∈ V := ⟨by rw [hz]; positivity, by rwa [hz]⟩
    have hB (j : ℕ) (hj : j ≤ i) :
        ‖tubeJet T (fun s y t ↦ g (s,t) y) j k q s y t‖ ≤ 16 * M * ε * |Real.log ε| := by
      refine (hbound j k q (by omega) hq s t ht y hyV).trans ?_
      have hL : |Real.log (ε * ‖y‖)| ≤ |Real.log ε| :=
        abs_log_mul_le hε hr₁ (hy.le.trans hρ₁)
      have hrj : ‖y‖ ^ (1 - j : ℝ) ≤ 8 := by
        have hx : (1 - (j : ℝ)) ≤ 1 := sub_le_self _ (Nat.cast_nonneg _)
        exact (Real.rpow_le_rpow_of_exponent_le hr₁ hx).trans (by simpa only [Real.rpow_one] using hy₈)
      have hj' : (if j ≤ 1 then 1 + |Real.log (ε * ‖y‖)| else 1) ≤ 2 * |Real.log ε| := by
        split <;> linarith
      calc
        _ ≤ M * ε * (8 * (2 * |Real.log ε|)) := by gcongr
        _ = _ := by ring
    have hCut' (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j phaseCutoff y‖ ≤ A := by
      simpa only [iteratedFDerivWithin_univ] using
        hCut j (by omega) y (mem_closedBall_zero_iff.mpr hy₈)
    refine (tubeJet_cutoff hT hV hg LeadingProfile.cutoff_smooth.contDiffOn ht hyV i k q hCut' hB).trans ?_
    have hi₀ : (2 : ℝ)^i ≤ 8 := by
      simpa only [show (2 : ℝ)^3 = 8 by norm_num] using
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show i ≤ 3 by omega)
    have hsmall : (2 : ℝ)^i * A ≤ 8 * A := by gcongr
    have hb' : (2 : ℝ)^i * A * (16 * M * ε * |Real.log ε|) ≤
        128 * A * M * ε * |Real.log ε| := by
      exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq (by ring)
    exact hb'.trans (by unfold B; gcongr; exact le_max_right _ _)
  · intro i k q hi hik hq s t ht y hy hy₄
    have hyV : y ∈ V := ⟨by rw [hz]; positivity, by rwa [hz]⟩
    let V' := V ∩ {y : ℝ² | 2 < ‖y‖}
    have hV' : IsOpen V' := hV.inter (isOpen_lt continuous_const continuous_norm)
    have he : EqOn (uncurry (fun p y ↦ phaseCutoff y * g p y)) (uncurry g)
        (uSet (Icc 0 T) ×ˢ V') := by
      intro p hp
      dsimp only [uncurry]
      rw [LeadingProfile.cutoff_one hp.2.2.le, one_mul]
    change ‖tubeJet T (fun s y t ↦ phaseCutoff y * g (s,t) y) i k q s y t‖ ≤ _
    rw [tubeJet_eqOn ht hV' ⟨hyV,show 2 < ‖y‖ by linarith⟩ he i k q]
    refine (hbound i k q hik hq s t ht y hyV).trans_eq ?_
    rcases Nat.eq_or_lt_of_le hi with rfl | hi'
    · simp
    · simp only [ite_eq_right hi'.not_ge, ite_eq_right hi'.ne', mul_one]

end GPFilament.TerminalTube
