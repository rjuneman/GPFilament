/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticAxialPhase
public import GPFilament.Linear.LiftStaticResidual

/-! # Controlling the pure axial phase derivative from the residual -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology

namespace GPFilament.LiftStatic

theorem exp_section_second {f : ℝ → ℂ} {s : ℝ}
    (hf : ContDiffAt ℝ ∞ f s) :
    iteratedDeriv 2 (fun u ↦ Complex.exp (f u)) s =
      Complex.exp (f s) * (iteratedDeriv 2 f s + deriv f s ^ 2) := by
  have he : deriv (fun u ↦ Complex.exp (f u)) =ᶠ[𝓝 s]
      fun u ↦ Complex.exp (f u) * deriv f u := by
    filter_upwards [(hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by norm_num)] with u hu
    have hu' := (hu.differentiableAt (by norm_num)).hasDerivAt
    have hd := ((Complex.hasDerivAt_exp (f u)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt u hu'
    change HasDerivAt (fun a ↦ Complex.exp (f a)) (deriv f u * Complex.exp (f u)) u at hd
    simpa only [mul_comm] using hd.deriv
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  rw [he.deriv_eq]
  have hdf := (hf.differentiableAt (by simp)).hasDerivAt
  have hD : DifferentiableAt ℝ (deriv f) s :=
    ((hf.fderiv_right (m := 1) (by simp)).clm_apply (g := fun _ ↦ (1 : ℝ))
      contDiffAt_const).differentiableAt (by norm_num)
  have he' : HasDerivAt (fun u ↦ Complex.exp (f u)) (Complex.exp (f s) * deriv f s) s := by
    have hd := ((Complex.hasDerivAt_exp (f s)).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivAt s hdf
    change HasDerivAt (fun a ↦ Complex.exp (f a)) (deriv f s * Complex.exp (f s)) s at hd
    simpa only [mul_comm] using hd
  have h := (he'.mul hD.hasDerivAt).deriv
  change deriv (fun u ↦ Complex.exp (f u) * deriv f u) s = _ at h
  rw [h]
  ring

theorem axialPhase_anchor_from_laplacian {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {x : EuclideanSpace ℝ (Fin 3)} (hV : B.V x t ≠ 0)
    {g a b C M N : ℝ} (hg : 0 < g)
    (hgε : B.ε ≤ C * g)
    (he : ((Δ (B.V · t)) x / B.V x t).im = g ^ 2 * a + b)
    (hb : |b| ≤ M * B.ε ^ 2)
    (hR : B.ε ^ 10 / ‖B.V x t‖ + B.c *
      |(derivWithin (B.V x) (Icc 0 B.T) t / B.V x t).re| ≤ N * B.ε ^ 2) :
    |a| ≤ C ^ 2 * (M + N) := by
  have hε₀ := H.scales.2.2.2.1
  have hE := (laplacian_log_imag_le H hV).trans hR
  rw [he] at hE
  have ha : g ^ 2 * |a| ≤ (M + N) * B.ε ^ 2 := by
    rw [← abs_of_nonneg (sq_nonneg g),← abs_mul]
    have heq : g ^ 2 * a = (g ^ 2 * a + b) - b := by ring
    exact (congrArg abs heq).le.trans ((abs_sub _ _).trans
      ((add_le_add hE hb).trans_eq (by ring)))
  have hMN : 0 ≤ M + N :=
    nonneg_of_mul_nonneg_left ((show 0 ≤ g ^ 2 * |a| by positivity).trans ha) (sq_pos_of_pos hε₀)
  have he' := pow_le_pow_left₀ hε₀.le hgε 2
  have h := ha.trans (mul_le_mul_of_nonneg_left he' hMN)
  rw [mul_pow,show (M + N) * (C ^ 2 * g ^ 2) = g ^ 2 * (C ^ 2 * (M + N)) by ring] at h
  exact le_of_mul_le_mul_left h (sq_pos_of_pos hg)

end GPFilament.LiftStatic

end
