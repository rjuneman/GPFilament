/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Projection
import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The amplitude of the planar vortex in polar coordinates. -/
def residualAmplitude (w : ℝ → ℝ) (y : ℝ²) : ℂ := w ‖y‖

theorem residualAmplitude_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²}
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (residualAmplitude w) y := by
  have H := (hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds (norm_pos_iff.mpr hy))).comp y
    ((show ContDiffAt ℝ ∞ (id : ℝ² → ℝ²) y from contDiff_id.contDiffAt).norm ℝ hy)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp y H

theorem residualAmplitude_fderiv {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²}
    (hy : y ≠ 0) (v : ℝ²) :
    fderiv ℝ (residualAmplitude w) y v = (deriv w ‖y‖ * ⟪y,v⟫_ℝ / ‖y‖ : ℝ) := by
  have hy' := norm_pos_iff.mpr hy
  have H := (hasFDerivAt_id y).norm_sq
  have Hn := H.sqrt (pow_ne_zero 2 hy'.ne')
  have He : (fun y : ℝ² ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
    funext (fun z ↦ Real.sqrt_sq (norm_nonneg z))
  simp only [id_eq, He] at Hn
  have hd := (hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hy')).differentiableAt (by simp)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp y (hd.hasDerivAt.comp_hasFDerivAt y Hn)
  rw [show fderiv ℝ (residualAmplitude w) y = _ from hc.fderiv]
  simp [smul_apply, Real.sqrt_sq (norm_nonneg y)]
  field_simp

theorem residualAmplitude_laplacian {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²}
    (hy : y ≠ 0) :
    (Δ (residualAmplitude w)) y =
      ((deriv (deriv w) ‖y‖ + deriv w ‖y‖ / ‖y‖ : ℝ) : ℂ) := by
  obtain ⟨r, θ, hr, rfl⟩ := EuclideanSpace.exists_polar_of_ne_zero hy
  rw [laplacian_eq_polar hr.ne' ((residualAmplitude_smooth hw hy).of_le (by simp)),
    EuclideanSpace.norm_polar_of_pos hr]
  have hrad : (fun s ↦ residualAmplitude w (EuclideanSpace.polar s θ)) =ᶠ[𝓝 r] fun s ↦ (w s : ℂ) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [residualAmplitude, EuclideanSpace.norm_polar_of_pos hs]
  have hrad' : (deriv fun s ↦ residualAmplitude w (EuclideanSpace.polar s θ)) =ᶠ[𝓝 r]
      fun s ↦ ((deriv w s : ℝ) : ℂ) := by
    filter_upwards [hrad.deriv, Ioi_mem_nhds hr] with s hs hs'
    rw [hs]
    exact (((hw.contDiffOn_infty.contDiffAt (Ioi_mem_nhds hs')).differentiableAt
      (by simp)).hasDerivAt.ofReal_comp).deriv
  have hrr := ((hw.contDiffOn_infty.deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).contDiffAt
    (Ioi_mem_nhds hr)).differentiableAt (by simp)
  have hang : (fun φ ↦ residualAmplitude w (EuclideanSpace.polar r φ)) = fun _ ↦ (w r : ℂ) := by
    funext φ
    rw [residualAmplitude, EuclideanSpace.norm_polar_of_pos hr]
  rw [hrad'.deriv_eq, hrr.hasDerivAt.ofReal_comp.deriv, hrad'.self_of_nhds, hang]
  simp [div_eq_mul_inv, mul_comm, Complex.real_smul]

theorem residual_inner_plane (y v : ℝ²) : ⟪y,v⟫_ℝ = y 0 * v 0 + y 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

theorem residual_norm_plane (y : ℝ²) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, residual_inner_plane]
  ring

theorem residual_inner_rot (y : ℝ²) : ⟪y, rotPlane y⟫_ℝ = 0 := by
  rw [residual_inner_plane]
  simp [rotPlane]
  ring

theorem residual_norm_rot (y : ℝ²) : ‖rotPlane y‖ ^ 2 = ‖y‖ ^ 2 := by
  simp [residual_norm_plane, rotPlane, add_comm]

theorem residualAmplitude_horizontal {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) (y : ℝ²) :
    horizontalDeriv e₁ e₂ (fun _ ↦ residualAmplitude w) s y = 0 := by
  have ha : angularDeriv (residualAmplitude w) y = 0 := by
    by_cases hy : y = 0
    · subst y
      have H : (!₂[0,0] : ℝ²) = 0 := by ext j; fin_cases j <;> simp
      simp only [angularDeriv, PiLp.zero_apply, neg_zero, H, map_zero]
    · change fderiv ℝ (residualAmplitude w) y (rotPlane y) = 0
      rw [residualAmplitude_fderiv hw hy, residual_inner_rot]
      simp
  simp [horizontalDeriv, ha]

/-- The polar multiplier of the degree-one vortex. -/
def residualUnit (y : ℝ²) : ℂ := ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) / (‖y‖ : ℂ)

theorem residual_vortex_value (w : ℝ → ℝ) {y : ℝ²} (hy : y ≠ 0) :
    vortex w y = residualAmplitude w y * residualUnit y := by
  simp [vortex,hy,residualAmplitude,residualUnit, mul_div_assoc]

theorem residual_unit_ne {y : ℝ²} (hy : y ≠ 0) : residualUnit y ≠ 0 := by
  have hr : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hy).ne'
  apply div_ne_zero _ hr
  intro H
  apply hy
  ext j
  fin_cases j
  · simpa using congrArg Complex.re H
  · simpa using congrArg Complex.im H

theorem residual_vortex_fderiv {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²}
    (hy : y ≠ 0) (v : ℝ²) :
    fderiv ℝ (vortex w) y v =
      (fderiv ℝ (residualAmplitude w) y v +
        Complex.I * ((w ‖y‖ * ⟪rotPlane y,v⟫_ℝ / ‖y‖^2 : ℝ) : ℂ)) * residualUnit y := by
  let Q : ℝ² →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj 0) +
    Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj 1)
  have hQ (v : ℝ²) : Q v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
    simp [Q, mul_comm Complex.I]
  have hN := ((hasFDerivAt_id y).norm_sq.sqrt (pow_ne_zero 2 (norm_pos_iff.mpr hy).ne'))
  have He : (fun y : ℝ² ↦ Real.sqrt (‖y‖ ^ 2)) = fun y ↦ ‖y‖ :=
    funext (fun z ↦ Real.sqrt_sq (norm_nonneg z))
  simp only [id_eq, He] at hN
  have hr : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hy).ne'
  have hinv := ((hasFDerivAt_inv hr).restrictScalars ℝ).comp y (Complex.ofRealCLM.hasFDerivAt.comp y hN)
  have hdiv := (Q.hasFDerivAt (x := y)).mul hinv
  have hp := (((residualAmplitude_smooth hw hy).differentiableAt (by simp)).hasFDerivAt.mul hdiv)
  have he : (fun z ↦ residualAmplitude w z * (Q z * (‖z‖ : ℂ)⁻¹)) =ᶠ[𝓝 y] vortex w := by
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    rw [residual_vortex_value w hz, residualUnit, hQ, div_eq_mul_inv]
  have hh := congrArg (fun D : ℝ² →L[ℝ] ℂ ↦ D v) (hp.congr_of_eventuallyEq he.symm).fderiv
  rw [hh]
  simp [hQ, residualUnit, residualAmplitude, residual_inner_plane, rotPlane,
    Real.sqrt_sq (norm_nonneg y), smul_eq_mul]
  have hs : (‖y‖ : ℂ)^2 = (y 0 : ℂ)^2 + (y 1 : ℂ)^2 := by exact_mod_cast residual_norm_plane y
  field_simp [hr]
  linear_combination (w ‖y‖ : ℂ) * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) * hs -
    (w ‖y‖ : ℂ) * (y 1 : ℂ) * (-(y 1 : ℂ) * (v 0 : ℂ) + (y 0 : ℂ) * (v 1 : ℂ)) * Complex.I_sq

end GPFilament
