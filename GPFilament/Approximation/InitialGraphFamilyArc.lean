/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.VariationData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The normalized arclength coordinate on a periodic curve -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff

namespace GPFilament.InitialGraphFamily

/-- Arclength divided by the mean speed keeps the period of the parameter. -/
def arc (L : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, v t) / circleMean L v

theorem arc_zero (L : ℝ) (v : ℝ → ℝ) : arc L v 0 = 0 := by simp [arc]

theorem arc_period {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} (hv : Continuous v)
    (hp : Periodic v L) (hm : circleMean L v ≠ 0) (s : ℝ) :
    arc L v (s+L) = arc L v s + L := by
  unfold arc
  rw [hp.intervalIntegral_add_eq_add 0 s (fun a b ↦ hv.intervalIntegrable a b),zero_add,add_div]
  congr 1
  apply (div_eq_iff hm).mpr
  rw [circleMean]
  field_simp [hL.ne']

theorem arc_hasDeriv {L : ℝ} {v : ℝ → ℝ} (hv : Continuous v) (s : ℝ) :
    HasDerivAt (arc L v) (v s / circleMean L v) s := by
  exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 s)
    hv.stronglyMeasurable.stronglyMeasurableAtFilter (hv.continuousAt)).div_const _

/-- The normalized arclength coordinate is bijective when the speed is positive. -/
theorem arc_bijective {L : ℝ} (hL : 0 < L) {v : ℝ → ℝ} (hv : Continuous v)
    (hp : Periodic v L) (hpos : ∀ s, 0 < v s) (hm : 0 < circleMean L v) :
    StrictMono (arc L v) ∧ Surjective (arc L v) := by
  have hd (s : ℝ) := arc_hasDeriv (L := L) hv s
  have hmono : StrictMono (arc L v) :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hd s).deriv]; exact div_pos (hpos s) hm
  let d : ℝ → ℝ := fun s ↦ arc L v s - s
  have hper : Periodic d L := fun s ↦ by
    change arc L v (s+L) - (s+L) = arc L v s - s
    rw [arc_period hL hv hp hm.ne']; ring
  have hzero := arc_zero L v
  have hlast : arc L v L = L := by simpa only [zero_add,hzero] using arc_period hL hv hp hm.ne' 0
  have hsurj := intermediate_value_Icc hL.le (show ContinuousOn (arc L v) (Icc 0 L) from
    (continuous_iff_continuousAt.mpr fun s ↦ (hd s).continuousAt).continuousOn)
  refine ⟨hmono,fun y ↦ ?_⟩
  let z := toIcoMod hL 0 y
  let k := toIcoDiv hL 0 y
  have hz : z ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL y)
  rw [hzero,hlast] at hsurj
  obtain ⟨s,_,hs⟩ := hsurj hz
  refine ⟨s+k • L,?_⟩
  have h := hper.zsmul k s
  change arc L v (s+k • L) - (s+k • L) = arc L v s - s at h
  have hy : z+k • L = y := toIcoMod_add_toIcoDiv_zsmul hL 0 y
  linarith

end GPFilament.InitialGraphFamily

end
