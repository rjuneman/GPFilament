/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateSlab
public import GPFilament.Linear.LiftStaticMaterial
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.RegionalAdmissible

/-! # The common length derivative in a material lift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Half the logarithmic time derivative of the speed of the curve. -/
def lengthRate (B : FilamentData) (t : ℝ) : ℝ :=
  derivWithin (speed B.γ) (Icc 0 B.T) t / (2 * speed B.γ t)

/-- The material derivative with the common change of length removed. -/
def materialRemainder (B : FilamentData) (a : ℝ → ℝ²) (t : ℝ) (x : ℝ³) : ℂ :=
  timeLift B a x t - lengthRate B t • B.lift t a x

theorem lengthRate_le {w K P B μ t} (H : IsLiftBackground w K P B μ t) :
    |lengthRate B t| ≤ K^2 / 2 := by
  obtain ⟨v,hv,hvB⟩ := gram_speed_section H .time 0
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hS := gram_speed_pos H
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he := hv.derivWithin (uniqueDiffOn_Icc hT t ht)
  change derivWithin (speed B.γ) (Icc 0 B.T) t = v at he
  unfold lengthRate
  rw [he,abs_div,abs_of_pos (by positivity : 0 < 2*speed B.γ t)]
  have hi := inv_anti₀ (inv_pos.mpr hK) H.speed_mem.1
  rw [inv_inv] at hi
  have hb := mul_le_mul hvB hi (inv_nonneg.mpr hS.le) hK.le
  rw [div_eq_mul_inv,mul_inv]
  calc
    _ = (|v| * (speed B.γ t)⁻¹) * 2⁻¹ := by ring
    _ ≤ (K*K) * 2⁻¹ := mul_le_mul_of_nonneg_right hb (by norm_num)
    _ = _ := by ring

theorem materialRemainder_sobolev {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    IsSobolevSmooth (materialRemainder B a t) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hZ := Moving.slab_smooth_slice hT (timeLift_slab H ha hp) ht
  have hh := Moving.slab_smooth_slice hT (lift_slab H ha hp) ht
  exact Regional.sobolevSmooth_sub hZ (Regional.sobolevSmooth_smul (lengthRate B t) hh)

theorem timeLift_split (B : FilamentData) (a : ℝ → ℝ²) (t : ℝ) :
    (fun x ↦ timeLift B a x t) =
      fun x ↦ lengthRate B t • B.lift t a x + materialRemainder B a t x := by
  funext x
  unfold materialRemainder
  abel

theorem materialRemainder_tube {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R)
    {v : ℂ} (hv : HasDerivWithinAt
      (fun r ↦ ∑ i : Fin 2, (a s i : ℂ) * translationCore B r s i y) v (Icc 0 B.T) t) :
    let F := ∑ i : Fin 2, (a s i : ℂ) * translationCore B t s i y
    let x := B.point t s y
    materialRemainder B a t x = Complex.exp (Complex.I * B.Θ s y t) *
      (v + ((fieldDivergence (B.Y · t) x / 2 - lengthRate B t : ℝ) : ℂ) * F) := by
  intro F x
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hl : B.lift t a x = Complex.exp (Complex.I * B.Θ s y t) * F := by
    rw [((lift_tube H.toIsMovingTube ht hp).1 s y hy).2,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [translation_eq_core_at H ht s i hy]
    ring
  unfold materialRemainder timeLift
  rw [LiftStatic.movingDeriv_lift_eq H ha hp s hy hv.differentiableWithinAt,
    hv.derivWithin (uniqueDiffOn_Icc hT t ht),hl,Complex.real_smul,Complex.ofReal_sub]
  dsimp only [F,x]
  ring

end GPFilament.LiftRate

end
