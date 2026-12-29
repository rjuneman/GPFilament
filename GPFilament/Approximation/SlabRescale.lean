/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceData
import GPFilament.Approximation.SlowSourceTime
import GPFilament.Approximation.FarSourceDerivatives

/-! # Rescaling time on a slab -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament

open SlowExterior FarSource PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The change of the time variable: bounds in a slow time `t` give bounds in the fast time `τ = t / c`, `c ≤ 1`, and the derivative in `τ` gains the factor `c`. -/
theorem slab_rescale {T c B : ℝ} {m : ℕ} {f : ℝ³ → ℝ → ℝ} (hT : 0 < T) (hc : 0 < c) (hc₁ : c ≤ 1) (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hB : ∀ k ≤ m + 1, ‖iteratedFDerivWithin ℝ k (uncurry f) (univ ×ˢ Icc 0 T) (x, t)‖ ≤ B) :
    let g : ℝ³ → ℝ → ℝ := fun x τ ↦ f x (c * τ)
    ∀ k ≤ m, ‖iteratedFDerivWithin ℝ k (uncurry g) (univ ×ˢ Icc 0 (T / c)) (x, t / c)‖ ≤ B ∧
      ‖iteratedFDerivWithin ℝ k (uncurry (slabRate (T / c) g)) (univ ×ˢ Icc 0 (T / c)) (x, t / c)‖ ≤ c * B := by
  intro g k hk
  let A := (timeLinear c).toContinuousAffineMap
  have hm : MapsTo A (slab (T/c)) (slab T) :=
    fun _ hz ↦ ⟨mem_univ _,physical_mem hc hz.2⟩
  have hz : (x,t/c) ∈ slab (T/c) :=
    ⟨mem_univ _,div_nonneg ht.1 hc.le,div_le_div_of_nonneg_right ht.2 hc.le⟩
  have he : c * (t/c) = t := by field_simp
  have hA : A (x,t/c) = (x,t) := by
    change (x,c*(t/c)) = (x,t)
    rw [he]
  have pull {u : Field} (hu : Smooth T u) :
      jet (T/c) (fastTime c u) k x (t/c) ≤ jet T u k x t := by
    have H := affine_iterated_bound (n := k) A (Wave.slab_uniqueDiff hT)
      (Wave.slab_uniqueDiff (div_pos hT hc)) hm hz (hu.of_le (by simp))
    exact H.trans (by
      rw [hA]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (timeLinear_le hc.le hc₁)))
  refine ⟨(pull hf).trans (hB k (by omega)),?_⟩
  calc
    _ = jet (T/c) (c • fastTime c (rate T f)) k x (t/c) :=
      jet_congr (fun y τ hτ ↦ rate_fastTime hT hc hf y hτ) k x hz.2
    _ ≤ c * jet (T/c) (fastTime c (rate T f)) k x (t/c) := by
      change ‖iteratedFDerivWithin ℝ k (c • uncurry (fastTime c (rate T f)))
        (slab (T/c)) (x,t/c)‖ ≤ _
      rw [iteratedFDerivWithin_const_smul_apply, norm_smul, Real.norm_of_nonneg hc.le]
      · exact ((smooth_rate hT hf).comp A.contDiff.contDiffOn hm _ hz).of_le (by simp)
      · exact Wave.slab_uniqueDiff (div_pos hT hc)
      · exact hz
    _ ≤ c * B := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply (pull (smooth_rate hT hf)).trans
      rw [jet_congr (f := direction T Wave.temporal f) (g := rate T f)
        (fun y τ hτ ↦ rate_direction hT hf y hτ) k x ht]
      exact (dir_jet hT Wave.norm_temporal.le hf k x ht).trans (hB (k+1) (by omega))

end GPFilament

end
