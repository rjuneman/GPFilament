/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceDerivatives
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Cutoff estimates for gluing the next wave source -/

@[expose] public noncomputable section

open Set MeasureTheory Metric Function
open scoped ContDiff

namespace GPFilament.NextWave

open FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem jet_off_support {T : ℝ} {χ f g : Field}
    (he : ∀ x t, t ∈ Icc 0 T → (x,t) ∉ tsupport (uncurry χ) → f x t = g x t)
    (k : ℕ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) (hx : (x,t) ∉ tsupport (uncurry χ)) :
    jet T f k x t = jet T g k x t := by
  let U := (tsupport (uncurry χ))ᶜ
  have ho : IsOpen U := (isClosed_closure (s := Function.support (uncurry χ))).isOpen_compl
  have hp : (x,t) ∈ slab T ∩ U := ⟨⟨mem_univ _, ht⟩, hx⟩
  have hfg : EqOn (uncurry f) (uncurry g) (slab T ∩ U) := fun p hp ↦ he p.1 p.2 hp.1.2 hp.2
  change ‖iteratedFDerivWithin ℝ k (uncurry f) (slab T) (x,t)‖ = _
  rw [← iteratedFDerivWithin_inter_open ho hp.2, iteratedFDerivWithin_congr hfg hp,
    iteratedFDerivWithin_inter_open ho hp.2]

private theorem zero_jet {T : ℝ} (k : ℕ) (x : ℝ³) (t : ℝ) : jet T 0 k x t = 0 := by
  change ‖iteratedFDerivWithin ℝ k (fun _ : ℝ³ × ℝ ↦ (0 : ℝ)) (slab T) (x,t)‖ = 0
  simp

theorem bounded_one {T : ℝ} (n : ℕ) : Bounded T n 1 1 := by
  refine ⟨contDiffOn_const, zero_le_one, ?_⟩
  intro k hk x t ht
  change ‖iteratedFDerivWithin ℝ k (fun _ : ℝ³ × ℝ ↦ (1 : ℝ)) (slab T) (x,t)‖ ≤ 1 * 1
  cases k with
  | zero => simp [norm_iteratedFDerivWithin_zero]
  | succ k => simp [iteratedFDerivWithin_succ_const]

theorem bounded_sub {T A B : ℝ} (hT : 0 < T) {n : ℕ} {f g : Field}
    (hf : Bounded T n A f) (hg : Bounded T n B g) : Bounded T n (A+B) (f-g) := by
  simpa only [abs_neg, abs_one, one_mul, neg_one_smul, sub_eq_add_neg] using
    weighted_add hT hf (weighted_scale hT (-1) hg)

def cubicFactor (r : ℝ) : ℝ := √(1 + (max r 0)^2)^3

theorem cubicFactor_nonneg (r : ℝ) : 0 ≤ cubicFactor r := by
  unfold cubicFactor
  positivity

private theorem ball_weight (r : ℝ) (x : ℝ³) (hx : ‖x‖ ≤ r) :
    1 ≤ cubicFactor r * Wave.weight x := by
  change 1 ≤ cubicFactor r * (√(1 + ‖x‖^2)^3)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [one_mul, cubicFactor] using
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by
      nlinarith [mul_nonneg (norm_nonneg x) (show 0 ≤ max r 0 - ‖x‖ by linarith [hx, le_max_left r 0]),
        mul_nonneg (le_max_right r 0) (show 0 ≤ max r 0 - ‖x‖ by linarith [hx, le_max_left r 0])])) 3)

theorem cutoff_product {χ f : Field} {T G B r : ℝ} {n : ℕ} (hT : 0 < T)
    (hχ : Bounded T n G χ) (hf : Smooth T f) (hB : 0 ≤ B)
    (hr : ∀ x t, t ∈ Icc 0 T → (x,t) ∈ tsupport (uncurry χ) → ‖x‖ ≤ r)
    (hb : ∀ k ≤ n, ∀ x t, t ∈ Icc 0 T → (x,t) ∈ tsupport (uncurry χ) → jet T f k x t ≤ B) :
    Cubic T n (cubicFactor r * (2:ℝ)^n * G * B) (χ * f) := by
  refine ⟨hχ.1.mul hf, by positivity [cubicFactor_nonneg r, hχ.2.1], ?_⟩
  intro k hk x t ht
  by_cases hx : (x,t) ∈ tsupport (uncurry χ)
  · have hj := jet_mul_bound hT hχ.1 hf hk ht hχ.2.1 hB
      (fun j hj ↦ by simpa only [Pi.one_apply,mul_one] using hχ.2.2 j hj x t ht)
      (fun j hj ↦ hb j hj x t ht hx)
    exact hj.trans ((le_mul_of_one_le_right (by positivity [hχ.2.1]) (ball_weight r x (hr x t ht hx))).trans_eq
      (by ring))
  · rw [jet_off_support (χ := χ) (g := 0) (fun y s _ hs ↦ by
      change χ y s * f y s = 0
      rw [show χ y s = 0 from image_eq_zero_of_notMem_tsupport (f := uncurry χ) hs, zero_mul]) k x ht hx, zero_jet]
    positivity [cubicFactor_nonneg r, hχ.2.1, Wave.weight_nonneg x]

private def ballEnvelope (r : ℝ) : ℝ³ → ℝ :=
  (closedBall (0 : ℝ³) r).indicator 1

def ballSize (r : ℝ) : ℝ :=
  1 + (volume (closedBall (0 : ℝ³) r)).toReal

private theorem ball_envelope (r : ℝ) :
    Integrable (fun x ↦ ballEnvelope r x ^ 2) ∧ (∫ x, ballEnvelope r x ^ 2) ≤ (ballSize r)^2 := by
  let S := closedBall (0 : ℝ³) r
  have hm : MeasurableSet S := isClosed_closedBall.measurableSet
  have hv : volume S ≠ ⊤ := (isCompact_closedBall (0 : ℝ³) r : IsCompact S).measure_lt_top.ne
  have he : (fun x ↦ ballEnvelope r x ^ 2) = S.indicator (fun _ ↦ (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [ballEnvelope, S, hx]
  rw [he]
  refine ⟨(integrable_indicator_iff hm).mpr (integrable_const_iff.mpr (Or.inr (isFiniteMeasure_restrict.mpr hv))), ?_⟩
  rw [integral_indicator_const 1 hm]
  simp only [smul_eq_mul, mul_one]
  change (volume S).toReal ≤ (1 + (volume S).toReal)^2
  nlinarith [ENNReal.toReal_nonneg (a := volume S), sq_nonneg (volume S).toReal]

theorem glue_amplitude {T B r : ℝ} {n : ℕ} {χ f g : Field} (hT : 0 < T)
    (hf : Smooth T f) (hg : Bounded T n B g) (hgs : HasSobolevBound T n B g)
    (hr : ∀ x t, t ∈ Icc 0 T → (x,t) ∈ tsupport (uncurry χ) → ‖x‖ ≤ r)
    (hb : ∀ k ≤ n, ∀ x t, t ∈ Icc 0 T → (x,t) ∈ tsupport (uncurry χ) → jet T f k x t ≤ B)
    (he : ∀ x t, t ∈ Icc 0 T → (x,t) ∉ tsupport (uncurry χ) → f x t = g x t) :
    Bounded T n B f ∧ Square T n (2 * (2 * ballSize r + ((n:ℝ)+1)) * B) f := by
  have h0 : Bounded T n B f := ⟨hf, hg.2.1, fun k hk x t ht ↦ by
    rw [Pi.one_apply,mul_one]
    by_cases hx : (x,t) ∈ tsupport (uncurry χ)
    · exact hb k hk x t ht hx
    · rw [jet_off_support he k x ht hx]
      simpa only [Pi.one_apply,mul_one] using hg.2.2 k hk x t ht⟩
  have hd := bounded_sub hT h0 hg
  have hd' : Weighted T n (B+B) (ballEnvelope r) (f-g) := by
    refine ⟨hd.1, hd.2.1, fun k hk x t ht ↦ ?_⟩
    by_cases hx : (x,t) ∈ tsupport (uncurry χ)
    · simpa only [ballEnvelope, indicator_of_mem (mem_closedBall_zero_iff.mpr (hr x t ht hx)),
        Pi.one_apply,mul_one] using hd.2.2 k hk x t ht
    · rw [jet_off_support (g := 0) (fun y s hs hy ↦ by
        change f y s - g y s = 0
        rw [he y s hs hy, sub_self]) k x ht hx, zero_jet]
      exact mul_nonneg hd.2.1 (by unfold ballEnvelope; exact indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have heB := ball_envelope r
  have hdS := square_of_weighted heB.1 (show 0 ≤ ballSize r by unfold ballSize; positivity) heB.2 hd'
  have hgS := square_of_sobolev hT hg.1 hgs
  refine ⟨h0,?_⟩
  have hsum := (square_add hT hdS hgS).congr (g := f) (fun x t _ ↦ by
    change f x t = f x t - g x t + g x t
    ring)
  convert hsum using 1
  ring

end GPFilament.NextWave
