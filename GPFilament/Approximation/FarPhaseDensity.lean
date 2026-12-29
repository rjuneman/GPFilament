/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Newton
public import GPFilament.Approximation.FarPhaseKernel
import all GPFilament.Wave.Newton
import all GPFilament.Wave.NewtonDecay
import all GPFilament.Wave.KirchhoffFormula
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def bump (x : ℝ³) : ℝ := Real.smoothTransition ((4-‖x‖^2)/3)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem bump_zero {x : ℝ³} (hx : 2 ≤ ‖x‖) : bump x = 0 := by
  unfold bump
  apply Real.smoothTransition.zero_of_nonpos
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx 2
  linarith

theorem bump_support : tsupport bump ⊆ closedBall (0:ℝ³) 2 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  exact hx (bump_zero (le_of_lt (not_le.mp (fun h ↦ hn (mem_closedBall_zero_iff.mpr h)))))

theorem bump_compact : HasCompactSupport bump :=
  (isCompact_closedBall (0:ℝ³) 2).of_isClosed_subset isClosed_closure bump_support

theorem bump_mass_pos : 0 < ∫ y : ℝ³, bump y := by
  apply bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := (0:ℝ³)) bump_compact (fun x ↦ show 0 ≤ Real.smoothTransition ((4-‖x‖^2)/3) from Real.smoothTransition.nonneg _)
  have H : bump 0 = 1 := by unfold bump; apply Real.smoothTransition.one_of_one_le; norm_num
  rw [H]
  norm_num

def density (x : ℝ³) : ℝ := ((4*Real.pi)/(∫ y : ℝ³, bump y))*bump x

theorem density_smooth : ContDiff ℝ ∞ density := contDiff_const.mul bump_smooth

theorem density_nonneg (x : ℝ³) : 0 ≤ density x :=
  mul_nonneg (div_nonneg (by positivity) bump_mass_pos.le) (show 0 ≤ Real.smoothTransition ((4-‖x‖^2)/3) from Real.smoothTransition.nonneg _)

theorem density_support : tsupport density ⊆ closedBall (0:ℝ³) 2 := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hn
  have H : 2 ≤ ‖x‖ := le_of_lt (not_le.mp (fun h ↦ hn (mem_closedBall_zero_iff.mpr h)))
  exact hx (by simp [density,bump_zero H])

theorem density_compact : HasCompactSupport density :=
  (isCompact_closedBall (0:ℝ³) 2).of_isClosed_subset isClosed_closure density_support

theorem density_mass : ∫ y, density y = 4*Real.pi := by
  unfold density
  rw [integral_const_mul,div_mul_cancel₀ _ bump_mass_pos.ne']

theorem density_zero {x : ℝ³} (hx : 2 ≤ ‖x‖) : density x = 0 := by simp [density,bump_zero hx]

theorem potential_radial : (newtonPotential density).IsRadial := by
  rw [Function.isRadial_iff_comp_linearIsometryEquiv]
  intro A
  funext x
  have H := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
    (fun y : ℝ³ ↦ density y / ‖A x-y‖)
  change newtonPotential density (A x) = newtonPotential density x
  unfold newtonPotential
  rw [← H]
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  simp only [← map_sub,A.norm_map,density,bump]

theorem potential_pos {x : ℝ³} (hx : 2 < ‖x‖) : 0 < newtonPotential density x := by
  unfold newtonPotential
  apply mul_pos (inv_pos.mpr (by positivity))
  have hI := Wave.potential_integrable density_smooth.continuous density_compact x
  have hd := density_smooth.continuous.integrable_of_hasCompactSupport (μ := volume) density_compact
  have hl : ∀ y, density y/(‖x‖+2) ≤ density y/‖x-y‖ := by
    intro y
    by_cases hy : 2 ≤ ‖y‖
    · simp [density_zero hy]
    · have hxy : x-y ≠ 0 := by
        intro e
        exact hy (by rw [← sub_eq_zero.mp e]; exact hx.le)
      exact div_le_div_of_nonneg_left (density_nonneg y) (norm_pos_iff.mpr hxy)
        ((norm_sub_le x y).trans (by linarith [le_of_not_ge hy]))
  have h := integral_mono (hd.div_const (‖x‖+2)) hI hl
  rw [integral_div,density_mass] at h
  exact (div_pos (by positivity) (by positivity)).trans_le h

/-- A fixed radial density produces a positive multiple of the Coulomb
potential outside a fixed ball. -/
theorem potential_exterior : ∃ C > 0, ∀ x : ℝ³, 4 < ‖x‖ → newtonPotential density x = C/‖x‖ := by
  let e : ℝ³ := EuclideanSpace.single (0:Fin 3) 1
  have he : ‖e‖ = 1 := EuclideanSpace.orthonormal_single.1 _
  let F (r : ℝ) := Wave.radialPotential density (0,r)
  have hf : ContDiff ℝ ∞ F := (Wave.radialPotential_smooth density_smooth density_compact).comp
    (contDiff_const.prodMk contDiff_id)
  have hd : EqOn (deriv F) 0 (Ioi 4) := by
    intro r hr
    exact Wave.radialPotential_exterior density_smooth density_compact (by norm_num : 1 ≤ (2:ℝ))
      density_support (by norm_num : ‖(0:ℝ³)‖ ≤ 2) r (by change 4 < r at hr; linarith)
  obtain ⟨Q,hQ⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (4:ℝ)).isPreconnected
    (hf.differentiable (by simp)).differentiableOn hd
  have H (r : ℝ) (hr : 0 < r) : F r = r*(4*Real.pi*newtonPotential density (r • e)) := by
    unfold F Wave.radialPotential GPFilament.sphericalMean
    simp only [zero_add]
    have h (z : sphere (0:ℝ³) 1) : newtonPotential density (r • (z:ℝ³)) = newtonPotential density (r • e) := by
      apply potential_radial
      change ‖r • (z:ℝ³)‖ = ‖r • e‖
      rw [norm_smul,norm_smul,he,mem_sphere_zero_iff_norm.mp z.property]
    simp_rw [h]
    rw [integral_const,GPFilament.sphere_area,smul_eq_mul]
  have h5 : (5:ℝ) ∈ Ioi 4 := by norm_num
  have hP := potential_pos (x := (5:ℝ) • e) (by rw [norm_smul,he]; norm_num)
  have hQpos : 0 < Q := by
    rw [← hQ 5 h5,H 5 (by norm_num)]
    positivity
  refine ⟨Q/(4*Real.pi),by positivity,fun x hx ↦ ?_⟩
  have hx' : 0 < ‖x‖ := by linarith
  have E := hQ ‖x‖ hx
  rw [H _ hx'] at E
  have Hx : newtonPotential density (‖x‖ • e) = newtonPotential density x :=
    potential_radial (by
      change ‖‖x‖ • e‖ = ‖x‖
      rw [norm_smul,Real.norm_of_nonneg hx'.le,he,mul_one])
  rw [Hx] at E
  field_simp [Real.pi_ne_zero,hx'.ne']
  linarith only [E]

theorem potential_gradient_smooth (v : ℝ³) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ (newtonPotential density) x v) :=
  ((Wave.potential_smooth_deriv density_smooth density_compact).1.fderiv_right
    (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)).clm_apply contDiff_const

theorem potential_gradient_exterior :
    ∃ C > 0, ∀ (x : ℝ³), 4 < ‖x‖ → ∀ j : Fin 3,
      fderiv ℝ (newtonPotential density) x (EuclideanSpace.single j 1) =
        -C * (inverseSquare x) j := by
  obtain ⟨C,hC,h⟩ := potential_exterior
  refine ⟨C,hC,fun x hx j ↦ ?_⟩
  have hn : ‖x‖ ≠ 0 := by linarith
  have hs : HasFDerivAt (fun y : ℝ³ ↦ ‖y‖) ((1/‖x‖) • innerSL ℝ x) x := by
    have H := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq_eq_abs,abs_norm] at H
    have htwo : (2:ℕ) • innerSL ℝ x = (2:ℝ) • innerSL ℝ x := by
      ext v
      simp [two_nsmul,two_mul]
    rw [htwo,smul_smul] at H
    convert H using 1
    field_simp
  have he : newtonPotential density =ᶠ[𝓝 x] fun y ↦ C/‖y‖ := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using h y hy
  have hD := (((hasDerivAt_inv hn).comp_hasFDerivAt x hs).const_mul C).fderiv
  simp only [Function.comp_def,← div_eq_mul_inv] at hD
  rw [he.fderiv_eq,hD]
  change C * (-(‖x‖^2)⁻¹ * ((1/‖x‖) * ⟪x,EuclideanSpace.single j 1⟫_ℝ)) =
    -C * ((‖x‖^3)⁻¹ * x j)
  simp only [EuclideanSpace.inner_single_right,RCLike.conj_to_real]
  field_simp

end GPFilament.FarPhase
