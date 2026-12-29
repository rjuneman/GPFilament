/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Integrals
public import GLSolvability.Proof.ModeOne.Estimates
public import GLSolvability.Proof.HigherModes.Estimates
public import GLSolvability.Proof.ModeOne.Symplectic
public import GLSolvability.Proof.HigherModes.Symplectic

/-! # Green’s formulas give regular modes -/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology InnerProductSpace Interval

noncomputable section

namespace GPFilament

open GLSolvability
open PlanarIntegral

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- A support-dependent bound lets us use the existing Green representation
theorem. The quantitative estimates will use the original source size. -/
theorem IsModeSource.exists_compact_bound {p q A : ℝ} {f : ℝ → ℝ²} (hf : IsModeSource p q A f) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ r ∈ Ioc (0 : ℝ) 2, ‖f r‖ ≤ B / r) ∧
      (∀ r, 2 ≤ r → ‖f r‖ ≤ B / r ^ 2) := by
  obtain ⟨R, hR⟩ := hf.support
  let R₀ := max 2 R
  let F := fun r => r ^ 2 • f r
  have hc : ContinuousOn F (Icc 1 R₀) :=
    ((continuous_id.pow 2).continuousOn.smul hf.continuousOn).mono
      (fun r hr => zero_lt_one.trans_le hr.1)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let B := max A D
  have hA : 0 ≤ A := by simpa using (norm_nonneg (f 1)).trans (hf.inner 1 ⟨one_pos, le_rfl⟩)
  have hB : 0 ≤ B := hA.trans (le_max_left _ _)
  have hfR (r : ℝ) (hr : 1 ≤ r) : ‖f r‖ ≤ B / r ^ 2 := by
    have hr0 := zero_lt_one.trans_le hr
    rcases le_or_gt r R₀ with h | h
    · have h₀ := hD r ⟨hr, h⟩
      change ‖r ^ 2 • f r‖ ≤ D at h₀
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at h₀
      exact (le_div_iff₀ (sq_pos_of_pos hr0)).mpr (by nlinarith [le_max_right A D])
    · rw [hR r ((le_max_right _ _).trans h.le), norm_zero]
      positivity
  refine ⟨B, hB, fun r hr => ?_, fun r hr => hfR r (by linarith)⟩
  rcases le_total r 1 with h | h
  · exact (hf.inner r ⟨hr.1, h⟩).trans (div_le_div_of_nonneg_right (le_max_left _ _) hr.1.le)
  · exact (hfR r h).trans (div_le_div_of_nonneg_left hB hr.1
      (le_self_pow₀ h (by decide : 2 ≠ 0)))

private theorem small_rlog {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) : r * |Real.log r| ≤ 1 := by
  have h₁ : r ≤ 1 := hr.2.trans (by norm_num)
  rw [abs_of_nonpos (Real.log_nonpos hr.1.le h₁)]
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hr.1)
  rw [Real.log_inv] at he
  have hh := mul_le_mul_of_nonneg_left he hr.1.le
  rw [mul_sub, mul_inv_cancel₀ hr.1.ne', mul_one] at hh
  linarith [hr.1.le]

theorem modeOneGreen_isRegular {w : ℝ → ℝ} (hw : IsVortexProfile w) {z z' : Fin 4 → ℝ → ℝ²}
    (hz : IsModeOneBasis w z z') (hs : IsSymplecticBasis w z z' 1)
    {p q A : ℝ} {f : ℝ → ℝ²} (hf : IsModeSource p q A f) :
    IsRegularMode w 1 1 f (variationOfParameters z (modeOneCoeff w z f))
      (variationOfParameters z' (modeOneCoeff w z f)) := by
  obtain ⟨B, hB, hin, hout⟩ := hf.exists_compact_bound
  have hn (r : ℝ) (hr : 2 ≤ r) : B / r ^ 2 ≤ B := div_le_self hB (by nlinarith)
  have hcoord (r : ℝ) (hr : 2 ≤ r) :
      |f r 0| ≤ B / r ^ 2 ∧ |f r 1| ≤ B :=
    ⟨(EuclideanSpace.abs_apply_le_norm _ _).trans (hout r hr),
      (EuclideanSpace.abs_apply_le_norm _ _).trans ((hout r hr).trans (hn r hr))⟩
  obtain ⟨C, hC, hest⟩ := hz.exists_modeOne_estimates hw.toGL
  have hsol := hw.toGL.mode_one_representation hz hs hf.continuousOn hin
    (fun r hr => (hout r hr).trans (hn r hr))
  obtain ⟨hnear, hfar, _⟩ := hest f B hf.continuousOn hin hcoord
  let M := C * B
  have hM : 0 ≤ M := mul_nonneg hC hB
  refine ⟨hsol, IsBigO.of_bound M ?_, IsBigO.of_bound (2 * M) ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
    exact (hnear r hr).trans (mul_le_mul_of_nonneg_left ((small_rlog hr).trans
      ((one_le_inv₀ hr.1).mpr (hr.2.trans (by norm_num)))) hM)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have he := hfar r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)
    rw [Real.norm_of_nonneg (zero_le_one.trans hr)]
    exact (EuclideanSpace.norm_le_abs_add_abs _).trans ((add_le_add he.1 he.2).trans (by
      dsimp [M] at *
      nlinarith [mul_nonneg hM (sub_nonneg.mpr hr)]))

theorem highModeGreen_isRegular {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') (hs : IsSymplecticBasis w z z' 1)
    {p q A : ℝ} {f : ℝ → ℝ²} (hf : IsModeSource p q A f) :
    IsRegularMode w k 1 f (variationOfParameters z (highModeCoeff w z f))
      (variationOfParameters z' (highModeCoeff w z f)) := by
  obtain ⟨B, hB, hin, hout⟩ := hf.exists_compact_bound
  have hcoord (r : ℝ) (hr : 2 ≤ r) : |f r 0| ≤ B / r ^ 2 ∧ |f r 1| ≤ B :=
    ⟨(EuclideanSpace.abs_apply_le_norm _ _).trans (hout r hr),
      (EuclideanSpace.abs_apply_le_norm _ _).trans ((hout r hr).trans (div_le_self hB (by nlinarith)))⟩
  obtain ⟨C, hC, hest⟩ := hz.exists_highMode_estimates hw.toGL hk
  obtain ⟨hnear, hfar⟩ := hest f B hf.continuousOn hin hcoord
  have hM := mul_nonneg hC hB
  refine ⟨hw.toGL.higher_mode_representation hk hz hs hf.continuousOn hin hcoord,
    IsBigO.of_bound (C * B) ?_, IsBigO.of_bound (C * B) ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r hr
    have h₁ : r ≤ 1 := hr.2.trans (by norm_num)
    have hθ : (if k = 2 then 1 else if k = 3 then r * |Real.log r| else r) ≤ 1 := by
      split_ifs <;> first | exact le_rfl | exact small_rlog hr | exact h₁
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
    exact (hnear r hr).trans (mul_le_mul_of_nonneg_left (hθ.trans ((one_le_inv₀ hr.1).mpr h₁)) hM)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    rw [Real.norm_of_nonneg (zero_le_one.trans hr)]
    exact (hfar r ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hr)).trans (le_mul_of_one_le_right hM hr)

end GPFilament
