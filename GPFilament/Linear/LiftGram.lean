/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramAlgebra
public import GPFilament.Linear.LiftGramVortex
public import GPFilament.Linear.LiftGramBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform bounds for the translation Gram matrix -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace GPFilament

open LiftSize

/-- L8 (`linear-eq-Gramest`): the Gram matrix is antisymmetric and invertible, uniformly, and changes slowly. -/
theorem lift_gram {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ C ≥ 1, ∀ d ∈ Ioc (0 : ℝ) 1, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
    IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ s, (∀ i j, B.liftGram t s i j = -B.liftGram t s j i) ∧ B.liftGram t s 0 1 ∈ Icc C⁻¹ C ∧
      ∀ i j, |deriv (fun s ↦ B.liftGram t s i j) s| ≤ C ∧ |derivWithin (fun t ↦ B.liftGram t s i j) (Icc 0 B.T) t| ≤ C := by
  by_cases hK : 1 ≤ K
  · have hK₀ := zero_lt_one.trans_le hK
    obtain ⟨A,hA,hval⟩ := gram_integrated_value hw K P
    obtain ⟨D,hD,hder⟩ := gram_integrated_derivative hw K P
    let η := Real.pi / (2 * K)
    have hη : 0 < η := by dsimp [η]; positivity
    let C := max 1 (max D (max (2 * K / Real.pi) (Real.pi * K + η)))
    have hC : 1 ≤ C := le_max_left _ _
    have hCD : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC₁ : 2 * K / Real.pi ≤ C :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hC₂ : Real.pi * K + η ≤ C :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hinv : C⁻¹ ≤ η := by
      dsimp [η]
      have h := (inv_le_inv₀ (zero_lt_one.trans_le hC)
        (by positivity : 0 < 2 * K / Real.pi)).mpr hC₁
      simpa only [inv_div] using h
    refine ⟨C,hC,?_⟩
    intro d hd
    let R (ε : ℝ) := 4 * d / ε
    have hR : Tendsto R (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [R,div_eq_mul_inv] using
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 4) hd.1)
    have hRi : Tendsto (fun ε ↦ (R ε)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hR
    have hsq : Tendsto (fun ε : ℝ ↦ Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hwR : Tendsto (fun ε : ℝ ↦ |w (R ε) ^ 2 - 1|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [one_pow,sub_self,abs_zero,Function.comp_def] using (((hw.tendsto_atTop.comp hR).pow 2).sub_const 1).abs
    have htot : Tendsto (fun ε : ℝ ↦ A * (Real.sqrt ε + (R ε)⁻¹) +
        Real.pi * K * |w (R ε) ^ 2 - 1|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [add_zero,mul_zero] using ((hsq.add hRi).const_mul A).add (hwR.const_mul (Real.pi * K))
    have hsmall : Tendsto (fun ε : ℝ ↦ K * ε * |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
      have hh : Tendsto (fun ε : ℝ ↦ K * |Real.log ε * ε|) (𝓝[>] 0) (𝓝 0) := by
        simpa only [Real.rpow_one,abs_zero,mul_zero] using
          (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).abs.const_mul K
      refine hh.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [abs_mul,abs_of_pos (show 0 < ε from hε)]
      ring
    have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    have hsmallEvent : ∀ᶠ ε : ℝ in 𝓝[>] 0, K * ε * |Real.log ε| < 1 :=
      hsmall (gt_mem_nhds zero_lt_one)
    have htotEvent : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        A * (Real.sqrt ε + (R ε)⁻¹) + Real.pi * K * |w (R ε) ^ 2 - 1| < η :=
      htot (gt_mem_nhds hη)
    have hev := hevent.and (hsmallEvent.and htotEvent)
    obtain ⟨ε₀,hε₀,hε⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
    refine ⟨ε₀,hε₀,?_⟩
    intro B μ t H hBd he s
    have hepos := H.toIsMovingTube.positive.2.2.1
    have hRB : B.R = R B.ε := by simp [FilamentData.R,R,hBd]
    have he' := hε ⟨hepos,he⟩
    change B.ε < 1 ∧ K * B.ε * |Real.log B.ε| < 1 ∧
      A * (Real.sqrt B.ε + (R B.ε)⁻¹) + Real.pi * K * |w (R B.ε) ^ 2 - 1| < η at he'
    have hBd₁ : B.d ≤ 1 := by rw [hBd]; exact hd.2
    have hval' := hval H hBd₁ he'.1.le s
    have hsp := H.speed_mem
    have herr : |B.liftGram t s 0 1 - Real.pi * speed B.γ t| ≤ η := by
      calc
        _ = |(B.liftGram t s 0 1 - Real.pi * speed B.γ t * w B.R ^ 2) +
              Real.pi * speed B.γ t * (w B.R ^ 2 - 1)| := by congr 1; ring
        _ ≤ A * (Real.sqrt B.ε + B.R⁻¹) + Real.pi * K * |w B.R ^ 2 - 1| := by
          refine (abs_add_le _ _).trans (add_le_add hval' ?_)
          rw [abs_mul,abs_of_nonneg (mul_nonneg Real.pi_pos.le (gram_speed_pos H).le)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp.2 Real.pi_pos.le) (abs_nonneg _)
        _ ≤ η := by simpa only [hRB] using he'.2.2.le
    have hLower : η ≤ B.liftGram t s 0 1 := by
      have hs := mul_le_mul_of_nonneg_left hsp.1 Real.pi_pos.le
      have hh : Real.pi * K⁻¹ = 2 * η := by dsimp [η]; field_simp
      rw [hh] at hs
      linarith [(abs_le.mp herr).1]
    have hUpper : B.liftGram t s 0 1 ≤ Real.pi * K + η := by
      linarith [(abs_le.mp herr).2, mul_le_mul_of_nonneg_left hsp.2 Real.pi_pos.le]
    refine ⟨lift_gram_skew B t s,⟨hinv.trans hLower,hUpper.trans hC₂⟩,?_⟩
    intro i j
    have hh := hder H hBd₁ he'.1.le he'.2.1.le s i j
    exact ⟨hh.1.trans hCD,hh.2.trans hCD⟩
  · refine ⟨1,le_rfl,fun _ _ ↦ ⟨1,zero_lt_one,?_⟩⟩
    intro B μ t H
    exact (hK (gram_background_K H)).elim

end GPFilament

end
