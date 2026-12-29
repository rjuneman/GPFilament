/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PlanarDensities

/-! # The higher angular modes with a vanishing boundary trace -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GPFilament.PlanarCoercivity

def higher (k : ℕ) (α β : ℝ → ℝ) (r : ℝ) : ℝ :=
  (((k : ℝ) ^ 2 - 1) * mass α β r - 4 * (k - 1) * (α r * β r)) / r

theorem squares_nonneg {w : ℝ → ℝ} (hw : IsVortexProfile w) (α β : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    0 ≤ blockSquares w α β r := by
  have hw₀ := hw.pos hr
  have hwd := QuadraticGround.profileDeriv_pos hw hr
  unfold blockSquares
  positivity

theorem origin_bound {R : ℝ} {k : ℕ} {α β : ℝ → ℝ}
    (h₁ : ∃ D, ∀ r ∈ Ioc 0 R, |α r - β r| ≤ D * r)
    (h₂ : k ≠ 1 → ∃ D, ∀ r ∈ Ioc 0 R, |α r| ≤ D * r) :
    ∃ C, (∀ r ∈ Ioc 0 R, |α r - β r| ≤ C * r) ∧
      (k ≠ 1 → ∀ r ∈ Ioc 0 R, |α r| ≤ C * r) := by
  obtain ⟨D,hD⟩ := h₁
  by_cases hk : k = 1
  · exact ⟨D,hD,fun h ↦ False.elim (h hk)⟩
  · obtain ⟨B,hB⟩ := h₂ hk
    exact ⟨max D B,fun r hr ↦ (hD r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.1.le),
      fun _ r hr ↦ (hB r hr).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.1.le)⟩

theorem sq_div_integrable {R C : ℝ} {f : ℝ → ℝ} (hR : 0 ≤ R) (hf : Continuous f)
    (h : ∀ r ∈ Ioc 0 R, |f r| ≤ C * r) : IntervalIntegrable (fun r ↦ f r ^ 2 / r) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have hi : IntegrableOn (fun r : ℝ ↦ C ^ 2 * r) (Ioc 0 R) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp ((continuous_const.mul continuous_id).intervalIntegrable 0 R)
  have hc : ContinuousOn (fun r ↦ f r ^ 2 / r) (Ioc 0 R) :=
    (hf.pow 2).continuousOn.div continuousOn_id (fun _ hr ↦ hr.1.ne')
  refine hi.mono' (hc.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hr.1.le),div_le_iff₀ hr.1]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (h r hr) 2
  rw [sq_abs,mul_pow] at hs
  nlinarith

theorem higher_dirichlet {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B > 0, ∀ {R : ℝ}, 0 < R → ∀ {k : ℕ}, 2 ≤ k → ∀ {α β : ℝ → ℝ},
      ContDiff ℝ 1 α → ContDiff ℝ 1 β → α R = 0 → β R = 0 →
      ∀ {D : ℝ}, (∀ r ∈ Ioc 0 R, |α r - β r| ≤ D * r) →
      (∀ r ∈ Ioc 0 R, |α r| ≤ D * r) →
      (∫ r in (0 : ℝ)..R, blockEnergy w k α β r) ≤ (B + 2) * discBlock w k α β R := by
  obtain ⟨_,K,_,hK⟩ := hw.toGL.exists_one_sub_sq_bound
  let B := max K 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro R hR k hk α β hα hβ ha hb D h₁ h₂
  obtain ⟨hD,hS,heq⟩ := planar_kernel hw (show 1 ≤ k by omega) hR hα hβ h₁ (fun _ ↦ h₂)
  have hE := energy_integrable hw hR.le hD hα.continuous hβ.continuous
  have hβr (r : ℝ) (hr : r ∈ Ioc 0 R) : |β r| ≤ (2 * D) * r := by
    have h := abs_sub (α r) (α r - β r)
    rw [show α r - (α r - β r) = β r by ring] at h
    linarith [h₁ r hr,h₂ r hr]
  have hMr : IntervalIntegrable (fun r ↦ mass α β r / r) volume 0 R := by
    simpa only [mass,add_div] using (sq_div_integrable hR.le hα.continuous h₂).add
      (sq_div_integrable hR.le hβ.continuous hβr)
  have hH : IntervalIntegrable (higher k α β) volume 0 R := by
    refine ((hMr.const_mul (((k : ℝ) - 1) ^ 2)).add
      ((sq_div_integrable hR.le (hα.continuous.sub hβ.continuous) h₁).const_mul (2 * ((k : ℝ) - 1)))).congr ?_
    intro r _
    dsimp [higher,mass]
    ring
  have hMS : (∫ r in (0 : ℝ)..R, mass α β r / r) ≤ ∫ r in (0 : ℝ)..R, higher k α β r := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR.le hMr hH fun r hr ↦ ?_
    have hp := higher_block_pos (show 1 ≤ k by omega) (α r) (β r)
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hm : 0 ≤ mass α β r := by unfold mass; positivity
    apply div_le_div_of_nonneg_right _ hr.1.le
    change mass α β r ≤ _
    exact (by nlinarith [mul_nonneg (show 0 ≤ ((k : ℝ) - 1) ^ 2 - 1 by nlinarith) hm] :
      mass α β r ≤ ((k : ℝ) - 1) ^ 2 * mass α β r).trans hp
  have hS₀ : 0 ≤ ∫ r in (0 : ℝ)..R, blockSquares w α β r := by
    refine intervalIntegral.integral_nonneg hR.le fun r hr ↦ ?_
    rcases hr.1.eq_or_lt with h | h
    · subst r
      simp [blockSquares,hw.apply_zero]
    · exact squares_nonneg hw α β h
  have hform : discBlock w k α β R = (∫ r in (0 : ℝ)..R, blockDensity w k α β r) := by
    simp [discBlock,ha,hb]
  have hD₁ : (∫ r in (0 : ℝ)..R, mass α β r / r) ≤ discBlock w k α β R := by
    rw [hform]
    simp only [ha,hb,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at heq
    change (∫ r in (0 : ℝ)..R, blockDensity w k α β r) = _ + (∫ r in (0 : ℝ)..R, higher k α β r) at heq
    linarith
  have hED : (∫ r in (0 : ℝ)..R, blockEnergy w k α β r) ≤
      (∫ r in (0 : ℝ)..R, blockDensity w k α β r) + (B + 1) * (∫ r in (0 : ℝ)..R, mass α β r / r) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add hD (hMr.const_mul _)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hR.le hE (hD.add (hMr.const_mul _)) fun r hr ↦ ?_
    have hw₁ : 0 ≤ 1 - w r ^ 2 := by nlinarith [hw.pos hr.1,hw.lt_one hr.1]
    have hr₀ : 0 < r := hr.1
    have hK₀ : 0 ≤ K := nonneg_of_mul_nonneg_left (hw₁.trans (hK r hr.1).2) (lt_min zero_lt_one (by positivity))
    have hKr : (1 - w r ^ 2) ≤ B / r ^ 2 := by
      refine (hK r hr.1).2.trans ?_
      have hp := mul_le_mul_of_nonneg_left (min_le_right 1 (r ^ 2)⁻¹) hK₀
      exact hp.trans (by rw [div_eq_mul_inv]; gcongr; exact le_max_left _ _)
    have hm : 0 ≤ mass α β r := by unfold mass; positivity
    have hA := mul_le_mul_of_nonneg_right hKr (mul_nonneg hm hr.1.le)
    have hM : mass α β r / (1 + r ^ 2) * r ≤ mass α β r / r := by
      calc
        _ ≤ mass α β r / r ^ 2 * r :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hm (sq_pos_of_pos hr₀) (by linarith)) hr₀.le
        _ = _ := by field_simp
    have he : B / r ^ 2 * (mass α β r * r) = B * (mass α β r / r) := by field_simp
    rw [he] at hA
    simp only [blockEnergy,blockDensity,mass] at hA hM ⊢
    nlinarith [show 0 ≤ w r ^ 2 * β r ^ 2 * r by positivity]
  rw [hform] at hD₁ ⊢
  nlinarith [mul_le_mul_of_nonneg_left hD₁ (show 0 ≤ B + 1 by linarith)]

end GPFilament.PlanarCoercivity
