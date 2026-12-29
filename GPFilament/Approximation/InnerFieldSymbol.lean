/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerField
public import GPFilament.Approximation.WaveResidualEnvelope
public import GPFilament.Inner.MatchingOrders

/-! # Symbol bounds for the cutoffs and separated profile coefficients -/

@[expose] public noncomputable section

open Set Function Metric Filter
open scoped ContDiff Topology

namespace GPFilament.InnerField

open PhaseKernel SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q E : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set Q} {D : Set ℝ²}

theorem parameter_envelope {n : ℕ} {B : ℝ} {f : Q → E}
    (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (hf : JetBound n S f B) :
    Envelope n S D (fun v _ ↦ f v) (fun _ ↦ B) := by
  let A : Q × ℝ² →ᴬ[ℝ] Q := (ContinuousLinearMap.fst ℝ Q ℝ²).toContinuousAffineMap
  refine ⟨hf.smooth.comp contDiff_fst.contDiffOn (fun _ hx ↦ hx.1),?_⟩
  intro v hv y hy i hi
  have H := hf.affine (V := domain S D y) A hS (domain_uniqueDiff hS hD y)
    (fun z hz ↦ show z.1 ∈ S from hz.1) (ContinuousLinearMap.norm_fst_le ..)
  exact H.bound i hi (v,0) (center_mem hv hy)

theorem normal_envelope {n : ℕ} {f : ℝ² → E} {B : ℝ² → ℝ}
    (hS : UniqueDiffOn ℝ S) (hD : IsOpen D) (hf : ContDiffOn ℝ ∞ f D)
    (hb : ∀ i ≤ n, ∀ y ∈ D, ‖iteratedFDeriv ℝ i f y‖ * scale y ^ i ≤ B y) :
    Envelope n S D (fun _ y ↦ f y) B := by
  refine ⟨hf.comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2),?_⟩
  intro v hv y hy i hi
  let A : Q × ℝ² →ᴬ[ℝ] ℝ² := (dilateAt (scale y) y).comp
    ((ContinuousLinearMap.snd ℝ Q ℝ²).toContinuousAffineMap)
  have he : A (v,0) = y := by change y + scale y • (0 : ℝ²) = y; simp
  have hA : ‖A.contLinear‖ ≤ scale y := by
    change ‖(scale y • ContinuousLinearMap.id ℝ ℝ²).comp (ContinuousLinearMap.snd ℝ Q ℝ²)‖ ≤ _
    rw [ContinuousLinearMap.smul_comp,norm_smul,Real.norm_of_nonneg (scale_pos y).le]
    exact mul_le_of_le_one_right (scale_pos y).le (ContinuousLinearMap.norm_snd_le ..)
  have hm : MapsTo A (domain S D y) D := fun z hz ↦ hz.2
  have H := affine_iterated_bound A hD.uniqueDiffOn (domain_uniqueDiff hS hD y) hm
    (center_mem hv hy) (hf.of_le (show (i:ℕ∞ω) ≤ ∞ by simp))
  have hEq : D =ᶠ[𝓝 y] (univ : Set ℝ²) := by
    filter_upwards [hD.mem_nhds hy] with z hz
    simp [hz]
  rw [he,iteratedFDerivWithin_congr_set hEq,iteratedFDerivWithin_univ] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA i) (norm_nonneg _)).trans (hb i hi y hy))

theorem matching_envelope (n : ℕ) :
    ∃ B ≥ 0, ∀ {R : ℝ}, 20 ≤ R → ∀ {S : Set Q} {D : Set ℝ²},
      UniqueDiffOn ℝ S → IsOpen D → D ⊆ ball 0 R →
      Envelope n S D (fun _ y ↦ matchingCutoff (R/2) y) (fun _ ↦ B) := by
  obtain ⟨C,hC,h⟩ := Matching.cutoff_jets n
  refine ⟨C*(3:ℝ)^n,by positivity,?_⟩
  intro R hR S D hS hD hDR
  have hR₀ : 0 < R/2 := by linarith
  apply normal_envelope hS hD (Matching.cutoff_smooth _).contDiffOn
  intro i hi y hy
  have hy' := mem_ball_zero_iff.mp (hDR hy)
  have hr : (R/2)⁻¹ * scale y ≤ 3 := by
    rw [inv_mul_eq_div,div_le_iff₀ hR₀]
    unfold scale
    linarith
  calc
    _ ≤ (C * ((R/2)⁻¹)^i) * scale y^i :=
      mul_le_mul_of_nonneg_right (h hR₀ i hi y) (pow_nonneg (scale_pos y).le _)
    _ = C * ((R/2)⁻¹ * scale y)^i := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity [scale_pos y]) hr i).trans (pow_le_pow_right₀ (by norm_num) hi)) hC

theorem compact_normal_envelope (n : ℕ) (p : ℝ) {f : ℝ² → E}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 ≤ r) (hz : ∀ y, r ≤ ‖y‖ → f y = 0) :
    ∃ B ≥ 0, ∀ {S : Set Q} {D : Set ℝ²}, UniqueDiffOn ℝ S → IsOpen D →
      Envelope n S D (fun _ y ↦ f y) (fun y ↦ B * scale y ^ p) := by
  obtain ⟨C,hC,h⟩ := compact_model_bound (V := univ) (T := closedBall (0:ℝ²) r)
    isOpen_univ (isCompact_closedBall _ _) (subset_univ _) hf.contDiffOn n
  let W := (1+r) ^ (n + max (-p) 0 : ℝ)
  refine ⟨C*W,by unfold W; positivity,fun hS hD ↦ normal_envelope hS hD hf.contDiffOn ?_⟩
  intro i hi y hy
  by_cases hyr : ‖y‖ ≤ r
  · have H := h i hi y (mem_closedBall_zero_iff.mpr hyr)
    rw [iteratedFDerivWithin_univ] at H
    have hs : 1 ≤ scale y := one_le_scale y
    have hpow : scale y ^ ((i:ℝ)-p) ≤ W := by
      unfold W
      refine (Real.rpow_le_rpow_of_exponent_le hs ?_).trans
        (Real.rpow_le_rpow (by positivity) (by unfold scale; linarith) (by positivity))
      have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
      linarith [le_max_left (-p) (0:ℝ)]
    calc
      _ ≤ C * scale y ^ i := mul_le_mul_of_nonneg_right H (pow_nonneg (scale_pos y).le _)
      _ = C * scale y ^ ((i:ℝ)-p) * scale y ^ p := by
        rw [mul_assoc, ← Real.rpow_add (scale_pos y)]
        congr 1
        rw [sub_add_cancel,Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (by positivity)
  · have he : f =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge hyr)] with z hz'
      exact hz z hz'.le
    simp only [(he.iteratedFDeriv ℝ i).eq_of_nhds,iteratedFDeriv_fun_zero,norm_zero,zero_mul]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (scale_pos y).le _)

end GPFilament.InnerField
