/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.MatchingOrders
import GPFilament.Planar.InverseCorrection
import all GPFilament.Planar.InverseKernelWeights
import all GPFilament.Planar.RadialDerivatives
import all GPFilament.Planar.CoreEstimate

/-! # The polynomial bound for the normalized inverse on the matching disc -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped ContDiff InnerProductSpace Real Topology

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Matching

theorem order_lowGrowth {w : ℝ → ℝ} {u : ℝ² → ℂ} {A : ℝ}
    (hu : HasOrder w 0 A 0 (-1) 2 u) : HasLowGrowth w u := by
  have hA := (norm_nonneg _).trans (hu.core 0 le_rfl 0 (by simp))
  refine ⟨4*A,fun x hx ↦ ?_⟩
  let r := ‖x‖
  have hr : 1 ≤ r := hx
  have hr₀ := zero_lt_one.trans_le hr
  have H := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr₀)
  rw [Real.log_sqrt hr₀.le] at H
  have hsq : (1 + Real.log r) ^ 2 ≤ 4 * r := by
    calc
      _ ≤ (2 * Real.sqrt r) ^ 2 := by
        have := Real.log_nonneg hr
        gcongr
        linarith
      _ = _ := by rw [mul_pow,Real.sq_sqrt hr₀.le]; norm_num
  have h₁ := hu.phase 0 le_rfl x hx
  have h₂ := hu.amplitude 0 le_rfl x hx
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,Nat.cast_zero,sub_zero,Real.rpow_zero,mul_one] at h₁ h₂
  refine ⟨h₁.trans ((mul_le_mul_of_nonneg_left hsq hA).trans_eq (by ring)),?_⟩
  calc
    _ ≤ A * r ^ (-1 : ℝ) * (1 + Real.log r)^2 := h₂
    _ ≤ A * r ^ (-1 : ℝ) * (4*r) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by rw [Real.rpow_neg_one]; field_simp

theorem exists_lowInverse_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : planarSource} {A : ℝ},
      HasOrder w (4*m+20) A (-2) (-1) 0 g → SatisfiesOrthogonality w g →
      HasOrder w m (C*A) 0 (-1) 2 (normalizedLowInverse hw g) := by
  obtain ⟨K,hK,ho,_,_⟩ := exists_corrected_inverse hw 0
  obtain ⟨C,hC⟩ := ho (-1) (by norm_num) m
  obtain ⟨D,hD⟩ := ho (-1) (by norm_num) 0
  refine ⟨max C 0,le_max_right ..,fun {g A} hg horth ↦ ?_⟩
  have hA := (norm_nonneg _).trans (hg.core 0 (Nat.zero_le _) 0 (by simp))
  have hg₀ : HasOrder w 20 A (-2) (-1) 0 g := hg.mono (by omega) le_rfl
  have hs : HasOrder w 0 (D*A) 0 (-1) 2 (K g) := by
    simpa using hD g A (by simpa using hg₀) (Or.inr horth)
  have he : K g = normalizedLowInverse hw g :=
    IsNormalizedLowSolution.unique hw ⟨(hK g).1,(hK g).2.1,order_lowGrowth hs,(hK g).2.2⟩
      (normalizedLowInverse_spec hw g)
  have H : HasOrder w m (C*A) 0 (-1) 2 (K g) := by
    simpa using hC g A (by simpa using hg) (Or.inr horth)
  rw [← he]
  exact H.mono le_rfl (mul_le_mul_of_nonneg_right (le_max_left ..) hA)

theorem vortex_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ m, ∀ x : ℝ², 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ j (GLSolvability.vortex w) x‖ ≤ D * ‖x‖ ^ (-(j:ℝ)) * (1 + Real.log ‖x‖)^2 := by
  obtain ⟨B,hB,hp⟩ := exists_profile_radialOrder hw m
  obtain ⟨E,hE,he⟩ := exists_separable_polar_order m 0
  have hv := hw.toGL.contDiff_vortex
  have hc : ContDiffOn ℝ ∞ (fun x ↦ (GLSolvability.vortex w x).re) ({0}ᶜ : Set ℝ²) :=
    (Complex.reCLM.contDiff.comp hv).contDiffOn
  have hs : ContDiffOn ℝ ∞ (fun x ↦ (GLSolvability.vortex w x).im) ({0}ᶜ : Set ℝ²) :=
    (Complex.imCLM.contDiff.comp hv).contDiffOn
  have hce (r : ℝ) (hr : 0 < r) (θ : ℝ) :
      (GLSolvability.vortex w (EuclideanSpace.polar r θ)).re = w r * Real.cos θ := by
    rw [vortex_polar w hr θ,Complex.exp_mul_I]
    simp [Complex.mul_re,Complex.cos_ofReal_re]
  have hse (r : ℝ) (hr : 0 < r) (θ : ℝ) :
      (GLSolvability.vortex w (EuclideanSpace.polar r θ)).im = w r * Real.sin θ := by
    rw [vortex_polar w hr θ,Complex.exp_mul_I]
    simp [Complex.mul_im,Complex.sin_ofReal_re]
  obtain Hc := he hB hc hce hp Real.abs_iteratedDeriv_cos_le_one
  obtain Hs := he hB hs hse hp Real.abs_iteratedDeriv_sin_le_one
  refine ⟨2*E*B,by positivity,fun j hj x hx ↦ ?_⟩
  exact (norm_iteratedFDeriv_complex_le (hv.contDiffAt.of_le (by simp : (j:ℕ∞ω) ≤ ∞))).trans
    ((add_le_add (Hc j hj x hx) (Hs j hj x hx)).trans_eq (by rw [zero_sub]; ring))

theorem exists_cartesian_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ {u : ℝ² → ℂ} {A : ℝ},
      ContDiff ℝ ∞ u → HasOrder w m A 0 (-1) 2 u →
      ∀ j ≤ m, ∀ x : ℝ², ‖iteratedFDeriv ℝ j u x‖ ≤
        E*A * (1+‖x‖)^(-(j:ℝ)) * (1+Real.log (1+‖x‖))^4 := by
  obtain ⟨D,hD,hW⟩ := vortex_jets hw m
  let E := max (2^m * (2^m * D * 2)) ((2:ℝ)^m)
  have hE : 1 ≤ E := (show (1:ℝ) ≤ 2^m by exact one_le_pow₀ (by norm_num)).trans (le_max_right ..)
  refine ⟨E,hE,fun {u A} hu ho j hj x ↦ ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by simp))
  let r := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hxlog : 1 ≤ 1 + Real.log (1+r) := by
    have := Real.log_nonneg (show 1 ≤ 1+r by linarith)
    linarith
  by_cases hx : r < 1
  · have hh := ho.core j hj x (by change r ≤ 5; linarith)
    have hpow : 1 ≤ E * (1+r)^(-(j:ℝ)) := by
      rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul]
      exact (pow_le_pow_left₀ (by positivity) (show 1+r ≤ 2 by linarith) j).trans
        ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj).trans (le_max_right ..))
    exact hh.trans (by
      calc
        A ≤ (E * (1+r)^(-(j:ℝ))) * A := le_mul_of_one_le_left hA hpow
        _ ≤ _ := by
          rw [show (E * (1+r)^(-(j:ℝ))) * A = E*A*(1+r)^(-(j:ℝ)) by ring]
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hxlog))
  · have hx₁ := le_of_not_gt hx
    have hr₀ := zero_lt_one.trans_le hx₁
    let U : Set ℝ² := {0}ᶜ
    have hU : IsOpen U := isClosed_singleton.isOpen_compl
    have hxU : x ∈ U := mem_compl_singleton_iff.mpr (norm_pos_iff.mp hr₀)
    let W := fun y : ℝ² ↦ Complex.I * GLSolvability.vortex w y
    let g := psi w u
    have hw' : ContDiff ℝ ∞ W := contDiff_const.mul hw.toGL.contDiff_vortex
    have hg : ContDiffOn ℝ ∞ g U := contDiffOn_psi_smooth hw hu
    have he : u =ᶠ[𝓝 x] fun y ↦ W y * g y := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      change u y = W y * (u y / W y)
      have hn : W y ≠ 0 := mul_ne_zero Complex.I_ne_zero
        (hw.toGL.vortex_ne_zero (mem_compl_singleton_iff.mp hy))
      exact (mul_div_cancel₀ (u y) hn).symm
    have hW' i (hi : i ≤ j) : ‖iteratedFDeriv ℝ i W x‖ ≤ (D * (1 + Real.log r)^2) * r^(0-i:ℝ) := by
      change ‖iteratedFDeriv ℝ i (Complex.I • GLSolvability.vortex w) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply ((hw.toGL.contDiff_vortex).contDiffAt.of_le (by simp)),
        norm_smul,Complex.norm_I,one_mul,zero_sub]
      exact (hW i (hi.trans hj) x hx₁).trans_eq (by ring)
    have hG i (hi : i ≤ j) : ‖iteratedFDeriv ℝ i g x‖ ≤ (2*A*(1 + Real.log r)^2) * r^(0-i:ℝ) := by
      have h₁ := ho.phase i (hi.trans hj) x hx₁
      have h₂ := ho.amplitude i (hi.trans hj) x hx₁
      refine (norm_iteratedFDeriv_complex_le ((hg.contDiffAt (hU.mem_nhds hxU)).of_le
        (by simp : (i:ℕ∞ω) ≤ ∞))).trans ?_
      have h₂' := h₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx₁
          (by linarith : (-1:ℝ)-i ≤ 0-i)) hA) (sq_nonneg _))
      exact (add_le_add h₁ h₂').trans_eq (by ring)
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (product_jet hU hw'.contDiffOn hg hxU hr₀ (by positivity) (by positivity) hW' hG).trans ?_
    have hp : r ^ (-(j:ℝ)) ≤ 2^j * (1+r)^(-(j:ℝ)) := by
      rw [Real.rpow_neg hr,Real.rpow_neg (by positivity),Real.rpow_natCast,Real.rpow_natCast,
        ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0 < (1+r)^j)).mpr
      rw [← div_eq_inv_mul]
      apply (div_le_iff₀ (by positivity : 0 < r^j)).mpr
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hl : (1 + Real.log r)^4 ≤ (1 + Real.log (1+r))^4 := by
      have hh := Real.log_nonneg hx₁
      exact pow_le_pow_left₀ (by linarith) (by linarith [Real.log_le_log hr₀ (by linarith : r ≤ 1+r)]) _
    calc
      _ = 2^j * D * 2 * A * r ^ (-(j:ℝ)) * (1+Real.log r)^4 := by rw [zero_add,zero_sub]; ring
      _ ≤ 2^j * D * 2 * A * (2^j * (1+r)^(-(j:ℝ))) * (1+Real.log (1+r))^4 := by gcongr
      _ = (2^j * (2^j * D * 2)) * A * (1+r)^(-(j:ℝ)) * (1+Real.log (1+r))^4 := by ring
      _ ≤ _ := by
        have hpp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
        have H : (2:ℝ)^j * (2^j * D * 2) ≤ E :=
          (by gcongr : (2:ℝ)^j * (2^j * D * 2) ≤ 2^m * (2^m * D * 2)).trans (le_max_left ..)
        gcongr

end Matching

/-- Lemma 5.3 with a smooth cutoff of the source. -/
theorem matching_inverse {w : ℝ → ℝ} (hw : IsVortexProfile w) (m : ℕ) : ∃ (C : ℝ) (L : ℕ),
    ∀ {R A : ℝ} {h : ℝ² → ℂ} {g : planarSource}, 8 ≤ R →
      IsMatchingSource w R (4 * m + 20) A h →
      (∀ y, (g : ℝ² → ℂ) y = -(matchingCutoff R y : ℂ) * h y) → SatisfiesOrthogonality w g →
      (∀ y, ‖y‖ ≤ 7 / 8 * R → linearizedOp w (normalizedLowInverse hw g) y = -h y) ∧
      HasOrder w m (C * A * (1 + Real.log R) ^ 2) 0 (-1) L (normalizedLowInverse hw g) ∧
      ∀ j ≤ m, ∀ y, ‖iteratedFDeriv ℝ j (normalizedLowInverse hw g) y‖ ≤
        C * A * (1 + Real.log R) ^ 2 * (1 + ‖y‖) ^ (-j : ℝ) * (1 + Real.log (1 + ‖y‖)) ^ L := by
  obtain ⟨B,hB,hcut⟩ := Matching.cutoff_source_order hw (4*m+20)
  obtain ⟨D,hD,hsol⟩ := Matching.exists_lowInverse_order hw m
  obtain ⟨E,hE,hcart⟩ := Matching.exists_cartesian_order hw m
  refine ⟨E * D * B,4,fun {R A h g} hR hh hg ho ↦ ?_⟩
  have hA := Matching.source_nonneg hh
  have hu := normalizedLowInverse_spec hw g
  have horder := hsol (hcut hR hh hg) ho
  have H : E * D * B * A * (1 + Real.log R)^2 =
      E * (D * (B * A * (1 + Real.log R)^2)) := by ring
  refine ⟨fun y hy ↦ ?_, ?_,fun j hj y ↦ ?_⟩
  · rw [hu.2.1 y,hg y,Matching.cutoff_one (by linarith) hy,Complex.ofReal_one,neg_mul,one_mul]
  · rw [H]
    exact (horder.mono le_rfl (le_mul_of_one_le_left (by positivity) hE)).mono_weights le_rfl le_rfl (by decide)
  · rw [H]
    exact hcart hu.1 horder j hj y

end GPFilament

end
