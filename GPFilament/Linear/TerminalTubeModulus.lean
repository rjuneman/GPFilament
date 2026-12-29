/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeBatchRatios
public import GPFilament.Linear.TerminalTubePieces
import GPFilament.Approximation.InnerFieldModulus
import GPFilament.Linear.TerminalTubePhaseBounds

/-! # The radial weights of the terminal logarithmic amplitude -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open PhaseKernel ProfileUpdate InnerField SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem radial_modulus_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∀ {T R a ε : ℝ}, 0 < T → 0 < a → 0 < ε → 24 ≤ R → a/ε ≤ R →
      ∀ i k q, i+k ≤ 3 → q ≤ 2 → ∀ s t, t ∈ Icc 0 T → ∀ y : ℝ², 4 ≤ ‖y‖ → ‖y‖ < R →
        ‖tubeJet T (fun _ z _ ↦ -(1-matchingCutoff (R/2) z)*Real.log (w ‖z‖))
          i k q s y t‖ ≤ B*(ε/a)^2 * ‖y‖^(-(i:ℝ)) := by
  obtain ⟨B,hB,h⟩ := modulus_envelope (Q := ℝ × ℝ) hw 5
  refine ⟨(16/7)^2*B,by positivity,?_⟩
  intro T R a ε hT ha hε hR hRa i k q hik hq s t ht y hy₄ hyR
  let m (_ : ℝ × ℝ) (y : ℝ²) := -(1-matchingCutoff (R/2) y)*Real.log (w ‖y‖)
  have hr : 0 < ‖y‖ := by linarith
  by_cases hz : ‖y‖ < 7/16*R
  · have he : EqOn (uncurry m) (uncurry (fun (_ : ℝ × ℝ) (_ : ℝ²) ↦ (0:ℝ)))
        (uSet (Icc 0 T) ×ˢ ball (0 : ℝ²) (7/16*R)) := by
      intro p hp
      have h := mem_ball_zero_iff.mp hp.2
      change -(1-matchingCutoff (R/2) p.2)*Real.log (w ‖p.2‖) = 0
      rw [Matching.cutoff_one (by linarith : 0 < R/2) (by linarith : ‖p.2‖ ≤ 7/8*(R/2)),
        sub_self,neg_zero,zero_mul]
    change ‖tubeJet T (fun s y t ↦ m (s,t) y) i k q s y t‖ ≤ _
    rw [tubeJet_eqOn ht isOpen_ball (mem_ball_zero_iff.mpr hz) he]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [tubeJet]
      positivity
    · simp [tubeJet,iteratedFDeriv_const_of_ne hi.ne']
      positivity
  have H := symbol_mixed_bound hT isOpen_ball
    (h (show 20 ≤ R by linarith) (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))).1 ht
    (mem_ball_zero_iff.mpr hyR) (show i+k+q ≤ 5 by omega) (s := s)
  refine H.trans ?_
  have hScale : ‖y‖ ≤ 1+‖y‖ := le_add_of_nonneg_left zero_le_one
  have hPow (p : ℝ) (hp : p ≤ 0) : (1+‖y‖)^p ≤ ‖y‖^p :=
    Real.rpow_le_rpow_of_nonpos hr hScale hp
  have he : (‖y‖)⁻¹ ≤ (16/7)*(ε/a) := by
    refine (inv_anti₀ (show 0 < (7/16)*(a/ε) by positivity) ?_).trans_eq ?_
    · exact (mul_le_mul_of_nonneg_left hRa (by norm_num)).trans (le_of_not_gt hz)
    · field_simp [ha.ne',hε.ne']
  have hep := pow_le_pow_left₀ (inv_nonneg.mpr hr.le) he 2
  calc
    _ ≤ B*‖y‖^(-2-i:ℝ) := mul_le_mul_of_nonneg_left (hPow _ (by linarith [Nat.cast_nonneg (α := ℝ) i])) hB
    _ = B*(‖y‖⁻¹)^2*‖y‖^(-(i:ℝ)) := by
      rw [sub_eq_add_neg,Real.rpow_add hr,Real.rpow_neg hr.le,inv_pow]
      have e : ‖y‖^(2:ℝ) = ‖y‖^(2:ℕ) := by norm_cast
      rw [e]
      ring
    _ ≤ _ := by
      rw [mul_pow] at hep
      have hh := mul_le_mul_of_nonneg_left hep hB
      exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)

theorem modulus_scale_le {ε r : ℝ} (hε : 0 < ε) (hr : 1 ≤ r) (her : ε*r ≤ 1)
    (i : ℕ) : ε^i ≤ r^(-(i:ℝ)) := by
  have hr' := zero_lt_one.trans_le hr
  have hh : ε ≤ r⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hr').mpr her
  rw [Real.rpow_neg hr'.le,Real.rpow_natCast,← inv_pow]
  exact pow_le_pow_left₀ hε.le hh i

theorem modulus_scale_le_rate {ε r : ℝ} (hε : 0 < ε) (hr : 1 ≤ r) (her : ε*r ≤ 1)
    (i : ℕ) : ε^i ≤ if i = 0 then 1 else ε*r^(1-i:ℝ) := by
  by_cases hi : i = 0
  · subst i
    simp
  · rw [ite_eq_right hi]
    have h := modulus_scale_le hε hr her (i-1)
    have h₁ : i = (i-1)+1 := by omega
    rw [h₁, pow_succ]
    have hc : (1-((i-1+1:ℕ):ℝ)) = -((i-1:ℕ):ℝ) := by
      push_cast
      ring
    rw [hc,mul_comm ε]
    exact mul_le_mul_of_nonneg_right h hε.le

theorem log_matching_radius {δ ε : ℝ} (hδ : δ ≤ 1) (hε : 0 < ε) (hlog : 1 ≤ |Real.log ε|)
    (hR : 1 ≤ δ/ε) (P : ℕ) :
    (δ/ε)⁻¹*(1+Real.log (δ/ε))^P ≤ (2:ℝ)^P/δ * ε * |Real.log ε|^P := by
  have hδ₀ : 0 < δ := hε.trans_le (by simpa only [one_mul] using (le_div_iff₀ hε).mp hR)
  have h : Real.log (δ/ε) ≤ |Real.log ε| := by
    rw [Real.log_div hδ₀.ne' hε.ne']
    linarith only [Real.log_nonpos hδ₀.le hδ, neg_le_abs (Real.log ε)]
  have he := pow_le_pow_left₀ (by positivity [Real.log_nonneg hR] : 0 ≤ 1+Real.log (δ/ε))
    (show 1+Real.log (δ/ε) ≤ 2*|Real.log ε| by linarith) P
  rw [inv_div]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by rw [mul_pow]; ring)

theorem modulus_budget {ε r A D₀ D₁ : ℝ} {i q P : ℕ}
    (hε : 0 < ε) (hr : 1 ≤ r) (h₀ : D₀ * ε^(1/8:ℝ) ≤ 1)
    (h₁ : D₁ * ε^(1/8:ℝ) ≤ 1) :
    A*ε*(1+Real.log r)^P*r^(-1-i:ℝ) +
      (D₀*ε^2*r^(-(i:ℝ)) +
        if q=0 then 0 else D₁*ε^(9/4-q:ℝ) *
          (r^(-2-i:ℝ)+(if i=0 then 1 else ε*r^(1-i:ℝ)))) ≤
    A*ε*(1+Real.log r)^P*r^(-1-i:ℝ) +
      ε^(15/8:ℝ)*r^(-(i:ℝ)) +
        if q=0 then 0 else ε^(17/8-q:ℝ) *
          (r^(-2-i:ℝ)+(if i=0 then 1 else ε*r^(1-i:ℝ))) := by
  have hh : D₀*ε^2 ≤ ε^(15/8:ℝ) := by
    have H := mul_le_mul_of_nonneg_right h₀ (Real.rpow_nonneg hε.le (15/8:ℝ))
    rw [mul_assoc, ← Real.rpow_add hε,show (1/8:ℝ)+15/8 = 2 by norm_num,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,one_mul] at H
    exact H
  have hh' : D₁*ε^(9/4-q:ℝ) ≤ ε^(17/8-q:ℝ) := by
    have H := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hε.le (17/8-q:ℝ))
    rw [mul_assoc, ← Real.rpow_add hε,show (1/8:ℝ)+(17/8-q) = 9/4-q by ring,one_mul] at H
    exact H
  have ht := mul_le_mul_of_nonneg_right hh
    (Real.rpow_nonneg (zero_le_one.trans hr) (-(i:ℝ)))
  have hi : 0 ≤ (if i=0 then 1 else ε*r^(1-i:ℝ)) := by split <;> positivity
  by_cases hq : q=0
  · simp only [hq,ite_true,add_zero]
    exact add_le_add le_rfl ht
  · simp only [ite_eq_right hq]
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add ht (mul_le_mul_of_nonneg_right hh' (by positivity)))

end GPFilament.TerminalTube
