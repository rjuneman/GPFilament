/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyMass
public import GPFilament.Linear.LiftEnergyTransverse
public import GPFilament.Linear.LiftEnergyLongitudinal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The uniform mass and energy bounds for the lifts of translations -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

namespace GPFilament

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- L8 (`linear-eq-liftbounds`): the size of the lifts. The mass and the derivative along the filament cost a logarithm. -/
theorem lift_energy {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ C, ∀ d ∈ Ioc (0 : ℝ) 1, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
    IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      ∫ x, ‖B.lift t a x‖ ^ 2 ≤ C * |Real.log B.ε| * B.coeffSq a ∧ B.transverseEnergy t w (B.lift t a) ≤ C * B.coeffSq a ∧
        B.longForm t (B.lift t a) ≤ C * |Real.log B.ε| * (B.coeffSq (fun s ↦ B.ε • deriv a s) + B.ε ^ 2 * B.coeffSq a) := by
  obtain ⟨A,hA⟩ := lift_mass hw K P
  obtain ⟨D,hD,R₀,hR₀,htrans⟩ := lift_transverse_bound hw K P
  obtain ⟨L,hL,hlong⟩ := lift_long_bound hw K P
  let C := max A (max D L)
  refine ⟨C,?_⟩
  intro d hd
  obtain ⟨εm,hεm,hm⟩ := hA d hd
  have hsmall : Tendsto (fun ε : ℝ ↦ K * ε * |Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun ε : ℝ ↦ K * |Real.log ε * ε|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one,abs_zero,mul_zero] using
        (tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).abs.const_mul K
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [abs_mul,abs_of_pos (show 0 < ε from hε)]
    ring
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, K * ε * |Real.log ε| < 1 :=
    hsmall (gt_mem_nhds zero_lt_one)
  obtain ⟨εs,hεs,hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hp
  let ε₀ := min εm (min εs (min (1 / 4) (min (Real.exp (-1)) (4 * d / R₀))))
  have hε₀ : 0 < ε₀ := lt_min hεm (lt_min hεs (lt_min (by norm_num)
    (lt_min (Real.exp_pos _) (div_pos (mul_pos (by norm_num) hd.1) hR₀))))
  refine ⟨ε₀,hε₀,?_⟩
  intro B μ t H hBd he a ha hper
  have he₀ := H.toIsMovingTube.positive.2.2.1
  have hm' : B.ε ≤ εm := he.trans (min_le_left _ _)
  have he' : B.ε ≤ min εs (min (1 / 4) (min (Real.exp (-1)) (4 * d / R₀))) :=
    he.trans (min_le_right _ _)
  have hs' : K * B.ε * |Real.log B.ε| ≤ 1 := (hs ⟨he₀,he'.trans (min_le_left _ _)⟩).le
  have he'' := he'.trans (min_le_right _ _)
  have hquarter : B.ε ≤ 1 / 4 := he''.trans (min_le_left _ _)
  have hexp : B.ε ≤ Real.exp (-1) := (he''.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hrad : B.ε ≤ 4 * d / R₀ := (he''.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hR : R₀ ≤ B.R := by
    unfold FilamentData.R
    rw [hBd]
    exact (le_div_iff₀ he₀).2 ((mul_comm R₀ B.ε).le.trans ((le_div_iff₀ hR₀).1 hrad))
  have he₁ : B.ε ≤ 1 := hquarter.trans (by norm_num)
  have hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ B.ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge he₀ he₁ (by norm_num)
      _ = Real.sqrt B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hquarter
      _ = _ := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hd₁ : B.d ≤ 1 := by rw [hBd]; exact hd.2
  have hcoeff (f : ℝ → ℝ²) : 0 ≤ B.coeffSq f := by
    unfold FilamentData.coeffSq
    exact mul_nonneg (inv_nonneg.mpr he₀.le)
      (intervalIntegral.integral_nonneg H.scales.1.le fun _ _ ↦ sq_nonneg _)
  have hCA : A ≤ C := le_max_left _ _
  have hCD : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCL : L ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨(hm H hBd hm' ha hper).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA (abs_nonneg _)) (hcoeff a)),
    (htrans H hd₁ he₁ hs' hmod hR ha hper).trans (mul_le_mul_of_nonneg_right hCD (hcoeff a)),
    (hlong H hd₁ hquarter hexp hs' hmod ha hper).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCL (abs_nonneg _))
        (add_nonneg (hcoeff _) (mul_nonneg (sq_nonneg _) (hcoeff a))))⟩

end GPFilament

end
