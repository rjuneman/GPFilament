/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldSymbol

/-! # Rescaling the punctured-tube estimates to the inner variables -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff

namespace GPFilament.InnerField

open PhaseKernel SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set P} {D : Set ℝ²}

abbrev puncturedDisc (ρ : ℝ) : Set ℝ² := {z | 0 < ‖z‖ ∧ ‖z‖ < ρ}

theorem scaled_tube_envelope {n : ℕ} {a : ℤ} {b : ℕ} {ε C ρ : ℝ}
    {f : ℝ → P → ℝ² → E} (hK : UniqueDiffOn ℝ K) (hD : IsOpen D) (hε : 0 < ε)
    (hD₀ : ∀ y ∈ D, 1/2 ≤ ‖y‖) (hρ : ∀ y ∈ D, ε * ‖y‖ < ρ)
    (hf : IsTubeSymbol n C ρ a b K f) :
    Envelope n (univ ×ˢ K) D (fun v y ↦ f v.1 v.2 (ε • y))
      (fun y ↦ (6:ℝ)^n * (C * ‖ε • y‖ ^ a * (1+|Real.log ‖ε • y‖|)^b)) := by
  let S : Set (ℝ × P) := univ ×ˢ K
  let V := puncturedDisc ρ
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hnorm (y : ℝ²) : ‖ε • y‖ = ε * ‖y‖ := by rw [norm_smul,Real.norm_of_nonneg hε.le]
  have hV (y : ℝ²) (hy : y ∈ D) : ε • y ∈ V := by
    constructor
    · rw [hnorm]
      exact mul_pos hε ((by norm_num : (0:ℝ) < 1/2).trans_le (hD₀ y hy))
    · rw [hnorm]
      exact hρ y hy
  have hsm : ContDiff ℝ ∞ (fun z : (ℝ × P) × ℝ² ↦ (z.1,ε • z.2)) :=
    contDiff_fst.prodMk (contDiff_snd.const_smul ε)
  refine ⟨hf.smooth.comp hsm.contDiffOn (fun z hz ↦ ⟨hz.1,hV z.2 hz.2⟩),?_⟩
  intro v hv y hy i hi
  let r := ‖ε • y‖
  let c := ε * scale y
  let Y := dilateAt c (ε • y)
  let U := (dilateAt (scale y) y) ⁻¹' D
  let g (v : ℝ × P) (z : ℝ²) := f v.1 v.2 (Y z)
  have hc : 0 ≤ c := mul_nonneg hε.le (scale_pos y).le
  have he (z : ℝ²) : Y z = ε • (y + scale y • z) := by
    change ε • y + c • z = ε • (y + scale y • z)
    rw [smul_add,smul_smul]
  have hU : IsOpen U := hD.preimage (dilateAt (scale y) y).continuous
  have hU₀ : (0:ℝ²) ∈ U := (center_mem (K := S) hv hy).2
  have hfs : ContDiffOn ℝ ∞ (uncurry fun v z ↦ f v.1 v.2 z) (S ×ˢ V) := hf.smooth
  have hg : ContDiffOn ℝ ∞ (uncurry g) (S ×ˢ U) :=
    hfs.comp (contDiff_fst.prodMk (Y.contDiff.comp contDiff_snd)).contDiffOn
      (fun z hz ↦ ⟨hz.1,show Y z.2 ∈ V from by rw [he]; exact hV _ hz.2⟩)
  have hVopen : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hr : 0 < r := (hV y hy).1
  have hq : 0 ≤ c / r := div_nonneg hc hr.le
  have hq' : c / r ≤ 3 := by
    unfold c r
    rw [hnorm, mul_div_mul_left _ _ hε.ne',div_le_iff₀ ((by norm_num : (0:ℝ)<1/2).trans_le (hD₀ y hy))]
    unfold scale
    linarith [hD₀ y hy]
  let B := C * r^a * (1+|Real.log r|)^b
  have hB : 0 ≤ B := by
    have H := hf.bound 0 0 (Nat.zero_le n) v.1 v.2 hv.2 (ε • y) (hV y hy).1 (hV y hy).2
    exact (norm_nonneg _).trans (by simpa only [Nat.cast_zero,sub_zero] using H)
  have hm (j k : ℕ) (hj : j+k ≤ i) :
      ‖iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (g z) 0) S v‖ ≤ (3:ℝ)^n * B := by
    let F (z : ℝ × P) := iteratedFDeriv ℝ k (f z.1 z.2) (ε • y)
    have hF : ContDiffOn ℝ ∞ F S := partial_iterated_smooth hS hVopen (hV y hy) hfs k
    have he' : EqOn (fun z ↦ iteratedFDeriv ℝ k (g z) 0) (c ^ k • F) S := by
      intro z hz
      have h := smooth_section_left hfs hz
      exact iterated_dilateAt hVopen (hV y hy) k (h.of_le (by simp : (k : ℕ∞ω) ≤ ∞)) c
    rw [he'.iteratedFDerivWithin j hv,
      iteratedFDerivWithin_const_smul_apply ((hF v hv).of_le (by simp : (j:ℕ∞ω) ≤ ∞)) hS hv,
      norm_smul,Real.norm_of_nonneg (pow_nonneg hc _)]
    have hb := hf.bound j k (hj.trans hi) v.1 v.2 hv.2 (ε • y) (hV y hy).1 (hV y hy).2
    have hpow : r^(a-(k:ℤ)) = r^a * (r^k)⁻¹ := by rw [zpow_sub₀ hr.ne',zpow_natCast,div_eq_mul_inv]
    refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hc _)).trans ?_
    change c^k * (C * r^(a-(k:ℤ)) * (1+|Real.log r|)^b) ≤ (3:ℝ)^n * B
    rw [hpow,show c^k * (C * (r^a * (r^k)⁻¹) * (1+|Real.log r|)^b) =
      (c/r)^k * B by unfold B; rw [div_pow,div_eq_mul_inv]; ring]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ hq hq' k).trans (pow_le_pow_right₀ (by norm_num) (by omega))) hB
  have H := joint_jet_bound hS hU hg hv hU₀ i (B := (3:ℝ)^n*B) (mul_nonneg (by positivity) hB)
    (fun j k hj a b ↦ by
      rw [mixed_eval hS hU hg hv hU₀ a b]
      exact ContinuousMultilinearMap.le_of_opNorm_le
        (ContinuousMultilinearMap.le_of_opNorm_le (hm j k hj) a) b)
  have hEq : uncurry g = (uncurry (fun v y ↦ f v.1 v.2 (ε • y)) ∘ rescale y) := by
    funext z
    change f z.1.1 z.1.2 (Y z.2) = f z.1.1 z.1.2 (ε • (y + scale y • z.2))
    rw [he]
  change ‖iteratedFDerivWithin ℝ i _ (S ×ˢ U) (v,0)‖ ≤ _
  rw [← hEq]
  exact H.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi)
    (mul_nonneg (by positivity) hB)).trans_eq (by rw [show (6:ℝ) = 2*3 by norm_num,mul_pow]; ring))

end GPFilament.InnerField
