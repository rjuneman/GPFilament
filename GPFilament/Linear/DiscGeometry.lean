/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Planar
public import GPFilament.Planar.InverseNormal
public import GPFilament.Planar.PolarJets
public import GLSolvability.Preliminaries.Analysis.InnerProductSpace.LaplacianPolar
public import GLSolvability.Preliminaries.MeasureTheory.Integral.EuclideanPolar
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # The planar form and its polar coordinate representation -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace Topology Real

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The square of the gradient of a planar field. -/
def planarGradSq (z : ℝ² → ℂ) (y : ℝ²) : ℝ := ∑ i : Fin 2, ‖fderiv ℝ z y (EuclideanSpace.single i 1)‖ ^ 2

/-- The density of the form `B_W` (paper, `linear-eq-planarform`). -/
def planarFormDensity (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : ℝ :=
  planarGradSq z y - (1 - w ‖y‖ ^ 2) * ‖z y‖ ^ 2 + 2 * ⟪vortex w y, z y⟫_ℝ ^ 2

/-- The density of the squared norm of `𝓗_W`. -/
def planarEnergyDensity (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : ℝ :=
  planarGradSq z y + ‖z y‖ ^ 2 / (1 + ‖y‖ ^ 2) + ⟪vortex w y, z y⟫_ℝ ^ 2

/-- The form `p_R` on the disc of radius `R`, with the boundary term of the modulus removed (paper, `linear-eq-diskform`). -/
def discForm (w : ℝ → ℝ) (R : ℝ) (z : ℝ² → ℂ) : ℝ :=
  (∫ y in ball (0 : ℝ²) R, planarFormDensity w z y) - logDeriv w R * (R * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖z (EuclideanSpace.polar R θ)‖ ^ 2)

/-- The measurement of `z` against the translation field `∂_j W`, with the radial weight `χ`. -/
def cutoffMoment (w χ : ℝ → ℝ) (R : ℝ) (z : ℝ² → ℂ) (j : Fin 2) : ℝ :=
  ∫ y in ball (0 : ℝ²) R, χ ‖y‖ * ⟪fderiv ℝ (vortex w) y (EuclideanSpace.single j 1), z y⟫_ℝ

/-- The angular mean of the phase of `z`: the function `f` in `z = i W (f + i g) + z¹ + z^{≥2}`. -/
def zeroPhase (w : ℝ → ℝ) (z : ℝ² → ℂ) (r : ℝ) : ℝ :=
  (2 * Real.pi * w r ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ⟪phaseField w (EuclideanSpace.polar r θ), z (EuclideanSpace.polar r θ)⟫_ℝ

/-- The field without its zero phase. -/
def withoutZeroPhase (w : ℝ → ℝ) (z : ℝ² → ℂ) (y : ℝ²) : ℂ := z y - zeroPhase w z ‖y‖ • phaseField w y

namespace DiscCoercivity

open EuclideanSpace

/-- Extend across the edge of the disc using a bump supported in the given open set. -/
theorem exists_extension {R : ℝ} (hR : 0 < R) {U : Set ℝ²} {z : ℝ² → ℂ}
    (hU : IsOpen U) (hball : closedBall 0 R ⊆ U) (hz : ContDiffOn ℝ 1 z U) :
    ∃ Z : ℝ² → ℂ, ContDiff ℝ 1 Z ∧ EqOn Z z (closedBall 0 R) := by
  obtain ⟨ε,hε,hεU⟩ := (isCompact_closedBall (0 : ℝ²) R).exists_cthickening_subset_open hU hball
  rw [cthickening_closedBall hε.le hR.le] at hεU
  let χ : ContDiffBump (0 : ℝ²) := ⟨R,R + ε,hR,by linarith⟩
  refine ⟨fun y ↦ χ y • z y,contDiff_iff_contDiffAt.2 (fun y ↦ ?_),?_⟩
  · by_cases hy : y ∈ U
    · exact χ.contDiff.contDiffAt.smul (hz.contDiffAt (hU.mem_nhds hy))
    · have hnot : y ∉ tsupport χ := fun h ↦ hy (hεU (by simpa [χ.tsupport_eq,χ,add_comm] using h))
      have hn := (isClosed_tsupport (χ : ℝ² → ℝ)).isOpen_compl.mem_nhds hnot
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hn] with x hx
      have hx' : χ x = 0 := by simpa only [Function.mem_support, not_not] using (show x ∉ Function.support χ from fun h ↦ hx (subset_closure h))
      simp [hx']
  · intro y hy
    change χ y • z y = _
    rw [χ.one_of_mem_closedBall hy,one_smul]

theorem period_pos : 0 < 2 * Real.pi := Real.two_pi_pos

/-- The polar area formula on a disc, using a full period starting at zero. -/
theorem integral_ball {R : ℝ} (hR : 0 ≤ R) {f : ℝ² → ℝ} (hf : IntegrableOn f (ball 0 R)) :
    (∫ y in ball 0 R, f y) = ∫ r in (0 : ℝ)..R, r * ∫ t in (0 : ℝ)..2 * Real.pi, f (polar r t) := by
  let F (r : ℝ) := ∫ t in -Real.pi..Real.pi, r * f (polar r t)
  rw [← integral_indicator isOpen_ball.measurableSet,
    integral_eq_integral_polar_iterated (hf.integrable_indicator isOpen_ball.measurableSet)]
  have he : (∫ r in Ioi (0 : ℝ), ∫ t in Ioo (-Real.pi) Real.pi,
      r • (ball (0 : ℝ²) R).indicator f !₂[r * Real.cos t,r * Real.sin t]) =
        ∫ r in Ioi (0 : ℝ), (Iio R).indicator F r := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ ?_)
    have hr₀ : 0 < r := hr
    have H (t : ℝ) : polar r t ∈ ball (0 : ℝ²) R ↔ r < R := by
      rw [mem_ball,dist_zero_right,norm_polar,abs_of_pos hr₀]
    by_cases h : r < R
    · rw [indicator_of_mem h]
      unfold F
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t _
      change r * (ball (0 : ℝ²) R).indicator f (polar r t) = _
      rw [indicator_of_mem ((H t).2 h)]
    · rw [indicator_of_notMem h]
      calc
        _ = ∫ _t in Ioo (-Real.pi) Real.pi, (0 : ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t _
          change r * (ball (0 : ℝ²) R).indicator f (polar r t) = 0
          rw [indicator_of_notMem (fun hy ↦ h ((H t).1 hy)),mul_zero]
        _ = _ := integral_zero _ _
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R from by ext r; simp [and_comm],
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR]
  apply intervalIntegral.integral_congr
  intro r _
  have hp : Function.Periodic (fun t ↦ f (polar r t)) (2 * Real.pi) := by
    intro t
    simp [polar,Real.sin_add_two_pi,Real.cos_add_two_pi]
  have h := hp.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,zero_add] at h
  rw [show F r = r * ∫ t in -Real.pi..Real.pi, f (polar r t) by exact intervalIntegral.integral_const_mul _ _,h]

theorem zeroPhase_agree {w : ℝ → ℝ} {R : ℝ} {z Z : ℝ² → ℂ} (h : EqOn Z z (closedBall 0 R))
    {r : ℝ} (hr : |r| ≤ R) : zeroPhase w Z r = zeroPhase w z r := by
  unfold zeroPhase
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp
  rw [h (show polar r t ∈ closedBall (0 : ℝ²) R by simpa [mem_closedBall,dist_zero_right,norm_polar] using hr)]

theorem forms_agree {w χ : ℝ → ℝ} {R : ℝ} {z Z : ℝ² → ℂ} (hR : 0 < R) (h : EqOn Z z (closedBall 0 R)) :
    discForm w R Z = discForm w R z ∧
      (∀ j, cutoffMoment w χ R Z j = cutoffMoment w χ R z j) ∧
      (∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w Z) y) =
        (∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y) ∧
      (∫ r in (0 : ℝ)..R, (w r * deriv (zeroPhase w Z) r) ^ 2 * r) =
        (∫ r in (0 : ℝ)..R, (w r * deriv (zeroPhase w z) r) ^ 2 * r) := by
  have hLoc (y : ℝ²) (hy : y ∈ ball (0 : ℝ²) R) : Z =ᶠ[𝓝 y] z :=
    (h.mono ball_subset_closedBall).eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)
  have hzPhase : EqOn (withoutZeroPhase w Z) (withoutZeroPhase w z) (ball (0 : ℝ²) R) := by
    intro y hy
    have hy' : ‖y‖ ≤ R := (by simpa only [mem_ball,dist_zero_right] using hy : ‖y‖ < R).le
    have hp := zeroPhase_agree (w := w) h (r := ‖y‖) (by rwa [abs_of_nonneg (norm_nonneg y)])
    simp only [withoutZeroPhase,hp,h (ball_subset_closedBall hy)]
  refine ⟨?_,?_,?_,?_⟩
  · have hD : (∫ y in ball (0 : ℝ²) R, planarFormDensity w Z y) =
        (∫ y in ball (0 : ℝ²) R, planarFormDensity w z y) := by
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
      simp only [planarFormDensity,planarGradSq,(hLoc y hy).fderiv_eq,h (ball_subset_closedBall hy)]
    have hB : (∫ t in (0 : ℝ)..2 * Real.pi, ‖Z (polar R t)‖ ^ 2) =
        (∫ t in (0 : ℝ)..2 * Real.pi, ‖z (polar R t)‖ ^ 2) := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp
      rw [h (show polar R t ∈ closedBall (0 : ℝ²) R by simp [mem_closedBall,dist_zero_right,norm_polar,abs_of_pos hR])]
    simp only [discForm,hD,hB]
  · intro j
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ by rw [h (ball_subset_closedBall hy)]
  · refine setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ ?_
    have he := (hzPhase.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq (𝕜 := ℝ)
    simp only [planarEnergyDensity,planarGradSq,he,hzPhase hy]
  · apply intervalIntegral.integral_congr_Ioo_of_le hR.le
    intro r hr
    have he : zeroPhase w Z =ᶠ[𝓝 r] zeroPhase w z := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact zeroPhase_agree h (by rw [abs_of_pos hs.1]; exact hs.2.le)
    dsimp
    rw [he.deriv_eq]

end DiscCoercivity
end GPFilament
