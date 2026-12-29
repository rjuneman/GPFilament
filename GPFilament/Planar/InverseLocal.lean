/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.InverseLow
import GPFilament.Planar.InverseKernelWeights
import GLSolvability.MainTheorems.TheoremB
import GLSolvability.Proof.Setup.Norms

/-! # Local continuity estimates for the normalized inverse -/

@[expose] public section

open MeasureTheory Set Filter Function Metric
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem normStarStar_le_of_support (h : planarSource) {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {R B : ℝ} (hB₀ : 0 ≤ B) (hzero : ∀ x : ℝ², R ≤ ‖x‖ → (h : ℝ² → ℂ) x = 0)
    (hB : ∀ x, ‖(h : ℝ² → ℂ) x‖ ≤ B) :
    (normStarStar w h).toReal ≤ (1 + R ^ 2 / w 1 + (w 1)⁻¹) * B := by
  let D := B / w 1
  have hw₁ := hw.pos zero_lt_one
  have hD : 0 ≤ D := div_nonneg hB₀ hw₁.le
  have hψ x (hx : 2 ≤ ‖x‖) : ‖psi w h x‖ ≤ D := by
    have hx₀ : 0 < ‖x‖ := by linarith
    have hwx := hw.pos hx₀
    have hl := hw.toGL.strictMonoOn.monotoneOn (show 1 ∈ Ici (0 : ℝ) from zero_le_one)
      (show ‖x‖ ∈ Ici (0 : ℝ) from hx₀.le) (show 1 ≤ ‖x‖ by linarith)
    rw [psi, norm_div, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq (norm_pos_iff.mp hx₀)]
    exact (div_le_div_of_nonneg_right (hB x) hwx.le).trans (div_le_div_of_nonneg_left hB₀ hw₁ hl)
  have hbound := normStarStar_le_of_bounds (w := w) (fun x _ => hB x)
    (B := D * R ^ 2) (fun x hx => ?_) (fun x hx => (Complex.abs_im_le_norm _).trans (hψ x hx))
  · rw [← ENNReal.ofReal_add hB₀ (by positivity), ← ENNReal.ofReal_add (by positivity) hD] at hbound
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (by positivity)] at hb
    exact hb.trans_eq (by unfold D; ring)
  · by_cases hr : ‖x‖ ≤ R
    · refine ((Complex.abs_re_le_norm _).trans (hψ x hx)).trans
        ((le_div_iff₀ (pow_pos (show 0 < ‖x‖ by linarith) 2)).mpr ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr _) hD
    · rw [psi, hzero x (le_of_not_ge hr), zero_div, Complex.zero_re, abs_zero]
      positivity

private theorem absBound_near_at_origin {w : ℝ → ℝ} (hw : IsVortexProfile w) {u : ℝ² → ℂ}
    {M : ℝ} (hu : Continuous u) (hb : ∀ x, 0 < ‖x‖ → ‖x‖ ≤ 2 → ‖psi w u x‖ ≤ M) :
    u 0 = 0 := by
  have h (x : ℝ²) (hx : 0 < ‖x‖) (hx₂ : ‖x‖ ≤ 2) : ‖u x‖ ≤ M * ‖GLSolvability.vortex w x‖ := by
    have he : u x = psi w u x * (Complex.I * GLSolvability.vortex w x) :=
      (div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (norm_pos_iff.mp hx)))).symm
    rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul]
    exact mul_le_mul_of_nonneg_right (hb x hx hx₂) (norm_nonneg _)
  have hc : IsClosed {x | ‖u x‖ ≤ M * ‖GLSolvability.vortex w x‖} :=
    isClosed_le hu.norm (continuous_const.mul hw.toGL.contDiff_vortex.continuous.norm)
  have hd : Dense ({0}ᶜ : Set ℝ²) := dense_compl_singleton 0
  have hcl : (0 : ℝ²) ∈ closure (ball 0 2 ∩ {0}ᶜ : Set ℝ²) := by
    exact hd.open_subset_closure_inter isOpen_ball (mem_ball_self (by norm_num : (0 : ℝ) < 2))
  have hz := (closure_minimal (s := ball (0 : ℝ²) 2 ∩ {0}ᶜ)
    (fun x hx => h x (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hx.2)) (mem_ball_zero_iff.mp hx.1).le) hc) hcl
  simpa [GLSolvability.vortex] using hz

private theorem exists_low_solution_order_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : planarSource, ∃ u : ℝ² → ℂ, ContDiff ℝ ∞ u ∧
      (∀ x, linearizedOp w u x = (h : ℝ² → ℂ) x) ∧ HasLowGrowth w u ∧
      HasOrder w 0 (C * (normStarStar w h).toReal) 1 0 2 u := by
  obtain ⟨C, _, hB⟩ := theoremB w hw.toGL
  refine ⟨6 * C, by positivity, fun h => ?_⟩
  obtain ⟨u, hu, he, hnear, hfar⟩ := hB h (PlanarSource.locallyHolder h) (PlanarSource.normStarStar_lt_top h hw)
  have hn := (PlanarSource.normStarStar_lt_top h hw).ne
  have hC : (C : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  let M := (C : ℝ) * (normStarStar w h).toReal
  have hM : 0 ≤ M := by unfold M; positivity
  have hψ (y : ℝ²) (hy : 0 < ‖y‖) (h₂ : ‖y‖ ≤ 2) : ‖psi w u y‖ ≤ M := by
    have h := (le_iSup₂ (f := fun x (_ : 0 < ‖x‖ ∧ ‖x‖ ≤ 2) => ‖psi w u x‖ₑ)
      y ⟨hy, h₂⟩).trans hnear
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top hC hn) h
  have hlo : ∀ y, 1 ≤ ‖y‖ → |(psi w u y).re| ≤ M * ‖y‖ ∧ |(psi w u y).im| ≤ M := by
    intro y hy
    rcases le_total ‖y‖ 2 with h₂ | h₂
    · have hψ' := hψ y (zero_lt_one.trans_le hy) h₂
      exact ⟨(Complex.abs_re_le_norm _).trans (hψ'.trans (le_mul_of_one_le_right hM hy)),
        (Complex.abs_im_le_norm _).trans hψ'⟩
    · obtain ⟨h₁, h₂'⟩ := hfar y h₂
      have h₁' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC eNorm_ne_top) hn) h₁
      have h₂' := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hn) h₂'
      simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm, Real.norm_eq_abs] at h₁' h₂'
      exact ⟨h₁'.trans_eq (by unfold M; ring), h₂'⟩
  have hu' := contDiff_of_linearizedOp hw hu (PlanarSource.smooth h) he
  refine ⟨u, hu', he, ⟨M, hlo⟩, ?_⟩
  rw [mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro j hj x hx
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [norm_iteratedFDeriv_zero]
    by_cases h : x = 0
    · rw [h, absBound_near_at_origin hw hu'.continuous hψ, norm_zero]
      positivity
    · have hx₀ := norm_pos_iff.mpr h
      have he : u x = psi w u x * (Complex.I * GLSolvability.vortex w x) :=
        (div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero h))).symm
      rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq h]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hw.toGL.lt_one hx₀).le).trans ?_
      by_cases h₂ : ‖x‖ ≤ 2
      · exact (hψ x hx₀ h₂).trans (by linarith)
      · obtain ⟨h₁, h₂'⟩ := hlo x (by linarith)
        exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h₁ h₂').trans (by nlinarith))
  · intro j hj x hx
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, Real.rpow_one]
    exact (hlo x hx).1.trans (le_mul_of_one_le_right (by positivity) (by
      have := Real.log_nonneg hx
      nlinarith) |>.trans' (by nlinarith))
  · intro j hj x hx
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, Real.rpow_zero, mul_one]
    exact (hlo x hx).2.trans (le_mul_of_one_le_right (by positivity) (by
      have := Real.log_nonneg hx
      nlinarith) |>.trans' (by linarith))

private theorem norm_le_of_order_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) (S : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {u : ℝ² → ℂ} {A : ℝ}, HasOrder w 0 A 1 0 2 u →
      ∀ x, ‖x‖ ≤ S → ‖u x‖ ≤ B * A := by
  let T := max S 1
  let B := max 1 ((T + 1) * (1 + Real.log T) ^ 2)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left ..)
  refine ⟨B, hB, fun {u A} ho x hx => ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 le_rfl 0 (by norm_num))
  by_cases hx₅ : ‖x‖ ≤ 5
  · have h := ho.core 0 le_rfl x hx₅
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (le_mul_of_one_le_left hA (le_max_left ..))
  · have hx₁ : 1 ≤ ‖x‖ := by linarith
    have hx₀ := zero_lt_one.trans_le hx₁
    have hxT : ‖x‖ ≤ T := hx.trans (le_max_left ..)
    have hlog := Real.log_le_log hx₀ hxT
    have hl := Real.log_nonneg hx₁
    have h1 := ho.phase 0 le_rfl x hx₁
    have h2 := ho.amplitude 0 le_rfl x hx₁
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero, Real.rpow_zero,
      Real.rpow_one, mul_one] at h1 h2
    have he : u x = psi w u x * (Complex.I * GLSolvability.vortex w x) :=
      (div_mul_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero (norm_pos_iff.mp hx₀)))).symm
    rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq (norm_pos_iff.mp hx₀)]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hw.toGL.lt_one hx₀).le).trans
      ((Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h1 h2).trans ?_))
    calc
      _ = ((‖x‖ + 1) * (1 + Real.log ‖x‖) ^ 2) * A := by ring
      _ ≤ ((T + 1) * (1 + Real.log T) ^ 2) * A := by gcongr
      _ ≤ B * A := mul_le_mul_of_nonneg_right (le_max_right ..) hA

/-- On a fixed output disk the low-growth inverse is bounded by the supremum of a fixed-support source. -/
theorem exists_normalizedLowInverse_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (R S : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : planarSource) (A : ℝ), 0 ≤ A →
      (∀ x : ℝ², R ≤ ‖x‖ → (h : ℝ² → ℂ) x = 0) →
      (∀ x, ‖(h : ℝ² → ℂ) x‖ ≤ A) →
      ∀ x, ‖x‖ ≤ S → ‖normalizedLowInverse hw h x‖ ≤ B * A := by
  obtain ⟨C, hC, hlow⟩ := exists_low_solution_order_zero hw
  obtain ⟨D, hD, hnorm⟩ := exists_normalization_order_bound hw 0 zero_le_one (by norm_num : (-3 : ℝ) ≤ 0)
  obtain ⟨E, hE, hpoint⟩ := norm_le_of_order_zero hw S
  let J := 1 + R ^ 2 / w 1 + (w 1)⁻¹
  have hJ : 0 ≤ J := by unfold J; have := hw.pos zero_lt_one; positivity
  refine ⟨E * (D * C) * J, by positivity, fun h A hA hR hh x hx => ?_⟩
  obtain ⟨u, hu, he, hl, ho⟩ := hlow h
  obtain ⟨a, b, hab⟩ := exists_normalizing_kernel hw hu.continuous
  let v := u - kernelField w a b
  have hk := contDiff_kernelField hw a b
  have hv : IsNormalizedLowSolution w h v := by
    refine ⟨hu.sub hk, fun x => ?_, hl.sub (hasLowGrowth_kernelField hw a b), hab⟩
    change linearizedOp w (u - kernelField w a b) x = _
    rw [linearizedOp_sub_of_smooth hu hk, linearizedOp_kernelField hw, sub_zero, he]
  rw [(normalizedLowInverse_spec hw h).unique hw hv]
  calc
    ‖v x‖ ≤ E * (D * (C * (normStarStar w h).toReal)) := hpoint (hnorm hu ho hab) x hx
    _ ≤ E * (D * (C * (J * A))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (normStarStar_le_of_support h hw hA hR hh) hC) hD) hE
    _ = _ := by ring

end GPFilament
