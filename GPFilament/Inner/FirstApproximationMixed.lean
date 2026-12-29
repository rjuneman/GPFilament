/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.StageResidualNorm

/-! # Mixed derivatives in the fast time of the first approximation -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel StageRegular

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem iterated_time_smooth {T : ℝ} (hT : 0 < T) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (domain univ T)) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × ℝ ↦ iteratedDerivWithin i (F p.1) (Icc 0 T) p.2)
      (domain univ T) := by
  induction i with
  | zero =>
    simpa only [iteratedDerivWithin_zero, uncurry_def] using hF
  | succ i ih =>
    let f (p : ℝ³ × ℝ) := iteratedDerivWithin i (F p.1) (Icc 0 T) p.2
    have hs : ContDiffOn ℝ ∞ (direction univ T timeDir f) (domain univ T) :=
      (ContinuousLinearMap.apply ℝ ℂ timeDir).contDiff.comp_contDiffOn
        (ih.fderivWithin (unique isOpen_univ hT) (by simp))
    exact hs.congr (fun p hp ↦ by
      rw [time_direction hT hp ih, iteratedDerivWithin_succ])

theorem time_jet_scale {c T τ : ℝ} (hc : 0 < c) (hT : 0 < T)
    (hτ : τ ∈ Icc 0 (T / c)) {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T)) (i : ℕ) :
    iteratedDerivWithin i (fun q ↦ f (c * q)) (Icc 0 (T / c)) τ =
      c ^ i • iteratedDerivWithin i f (Icc 0 T) (c * τ) := by
  let A := (c • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  have hm : MapsTo A (Icc 0 (T / c)) (Icc 0 T) := by
    intro q hq
    change c * q ∈ Icc 0 T
    exact ⟨mul_nonneg hc.le hq.1, by rw [mul_comm]; exact (le_div_iff₀ hc).mp hq.2⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin]
  change iteratedFDerivWithin ℝ i (f ∘ A) (Icc 0 (T / c)) τ (fun _ ↦ 1) = _
  rw [affine_iterated A (uniqueDiffOn_Icc hT) (uniqueDiffOn_Icc (div_pos hT hc)) hm hτ
    (hf.of_le (by simp)), ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDerivWithin ℝ i f (Icc 0 T) (c * τ) (fun _ ↦ c * 1) = _
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    (iteratedFDerivWithin ℝ i f (Icc 0 T) (c * τ)).map_smul_univ (fun _ ↦ c) (fun _ ↦ 1)

/-- An isotropic slow jet bound loses one core scale per spatial derivative in fast time. -/
theorem fast_mixed_of_slow_jet {c T τ ε B : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (hT : 0 < T) (hτ : τ ∈ Icc 0 (T / c)) {F : ℝ³ → ℝ → ℂ}
    (hF : ContDiffOn ℝ ∞ (uncurry F) (domain univ T)) (i j : ℕ) (x : ℝ³)
    (hB : ‖iteratedFDerivWithin ℝ (j + i) (uncurry F) (domain univ T) (x,c * τ)‖ ≤
      B / ε ^ (j + i)) :
    ‖iteratedFDeriv ℝ j (fun y ↦ iteratedDerivWithin i (fun q ↦ F y (c * q))
        (Icc 0 (T / c)) τ) x‖ ≤ (c / ε) ^ i * B / ε ^ j := by
  have ht : c * τ ∈ Icc 0 T :=
    ⟨mul_nonneg hc.le hτ.1, by rw [mul_comm]; exact (le_div_iff₀ hc).mp hτ.2⟩
  let D (y : ℝ³) := iteratedDerivWithin i (F y) (Icc 0 T) (c * τ)
  have he : (fun y ↦ iteratedDerivWithin i (fun q ↦ F y (c * q)) (Icc 0 (T / c)) τ) =
      fun y ↦ c ^ i • D y := by
    funext y
    apply time_jet_scale hc hT hτ
    exact hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun q hq ↦ ⟨mem_univ _,hq⟩)
  have hD : ContDiff ℝ ∞ D :=
    contDiffOn_univ.mp ((iterated_time_smooth hT hF i).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun y _ ↦ ⟨mem_univ y,ht⟩))
  rw [he, iteratedFDeriv_const_smul_apply' ((hD.of_le (by simp)).contDiffAt),
    norm_smul, Real.norm_of_nonneg (pow_nonneg hc.le _)]
  calc
    _ ≤ c ^ i * (B / ε ^ (j + i)) := mul_le_mul_of_nonneg_left
      ((StageResidual.mixed_jet_le hT ht hF i j x).trans hB) (by positivity)
    _ = _ := by
      rw [div_pow,pow_add]
      field_simp

end GPFilament.FirstApproximation
