/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramProduct
public import GPFilament.Linear.LiftGramJets
import GPFilament.Linear.LiftTube

/-! # The real and imaginary factors of the Gram density on the annulus -/

@[expose] public noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem gram_cutoff_abs_le (B : FilamentData) (y : ℝ²) : |matchingCutoff (B.R / 4) y| ≤ 1 := by
  unfold matchingCutoff
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

/-- The real radial derivative of the vortex after removing its unit phase. -/
def gramRadial (w : ℝ → ℝ) (j : Fin 2) (y : ℝ²) : ℝ :=
  deriv w ‖y‖ * ⟪y, EuclideanSpace.single j 1⟫_ℝ / ‖y‖

/-- The angular derivative of the vortex after removing its unit phase. -/
def gramAngular (w : ℝ → ℝ) (j : Fin 2) (y : ℝ²) : ℝ :=
  w ‖y‖ * ⟪rotPlane y, EuclideanSpace.single j 1⟫_ℝ / ‖y‖ ^ 2

/-- The two components of a dephased exterior translation after factoring out the modulus correction. -/
def gramExteriorJet (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (j : Fin 2) (s t : ℝ) (y : ℝ²) : ℂ :=
  let u := EuclideanSpace.single j (1 : ℝ)
  (gramRadial w j y : ℂ) + Complex.I * gramAngular w j y +
    (w ‖y‖ : ℂ) * (fderiv ℝ (fun z ↦ μ s z t) y u +
      Complex.I * (fderiv ℝ (fun z ↦ B.Θ s z t) y u : ℝ))

theorem gram_exterior_jet_re (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (j : Fin 2) (s t : ℝ) (y : ℝ²) :
    (gramExteriorJet w B μ j s t y).re = gramRadial w j y +
      w ‖y‖ * (fderiv ℝ (fun z ↦ μ s z t) y (EuclideanSpace.single j 1)).re := by
  simp [gramExteriorJet, Complex.add_re, Complex.mul_re]

theorem gram_exterior_jet_im (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (j : Fin 2) (s t : ℝ) (y : ℝ²) :
    (gramExteriorJet w B μ j s t y).im = gramAngular w j y +
      w ‖y‖ * ((fderiv ℝ (fun z ↦ μ s z t) y (EuclideanSpace.single j 1)).im +
        fderiv ℝ (fun z ↦ B.Θ s z t) y (EuclideanSpace.single j 1)) := by
  simp [gramExteriorJet, Complex.add_im, Complex.mul_im]

/-- The exterior Gram density factors into the planar determinant and a common real weight. -/
theorem gram_density_exterior {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) {τ : ℝ} (ht : τ ∈ Icc 0 B.T)
    (i j : Fin 2) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball (0 : ℝ²) B.R) :
    gramDensity B i j s τ y = (B.area τ s y * (matchingCutoff (B.R / 4) y) ^ 2 *
        Real.exp (2 * (μ s y τ).re)) *
      ⟪Complex.I * gramExteriorJet w B μ i s τ y, gramExteriorJet w B μ j s τ y⟫_ℝ := by
  have hr₁ := H.scales.2.2.2.2.2.1
  have hy₀ : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (hr₁.trans hr))
  have hy' : ‖y‖ < 8 * B.d / B.ε := by
    rw [LiftGeometry.radius_eq]
    linarith [mem_ball_zero_iff.mp hy, LiftGeometry.radius_pos H.toIsMovingTube]
  have hyS := mem_ball_zero_iff.mpr hy'
  have hv := (H.tubeField τ ht s y hyS).2 (by linarith)
  let χ := matchingCutoff (B.R / 4) y
  let z := Complex.exp (Complex.I * B.Θ s y τ) * ((χ : ℂ) * Complex.exp (μ s y τ) * residualUnit y)
  have he (k : Fin 2) : B.translation τ k s y = z * gramExteriorJet w B μ k s τ y := by
    rw [translation_eq_core_at H ht s k hy]
    unfold translationCore gramExteriorJet
    dsimp only
    rw [lift_v_normal_eq_at hw H ht s hy hr, hv, ← vortex_eq,
      residual_vortex_fderiv hw hy₀, residualAmplitude_fderiv hw hy₀,
      residual_vortex_value w hy₀]
    unfold z χ gramRadial gramAngular residualAmplitude
    ring
  unfold gramDensity
  rw [he i, he j, lift_pairing_mul]
  have hz : ‖z‖ ^ 2 = χ ^ 2 * Real.exp (2 * (μ s y τ).re) := by
    unfold z
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      mul_zero, sub_zero, Real.exp_zero, one_mul, lift_residual_unit_sq hy₀, mul_one]
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [hz]
  ring

/-- The two vortex jet components have different rates of radial decay. -/
theorem gram_vortex_jet_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ j (y : ℝ²), 1 ≤ ‖y‖ →
      |gramRadial w j y| ≤ C / ‖y‖ ^ 3 ∧ |gramAngular w j y| ≤ 1 / ‖y‖ := by
  obtain ⟨C,hC⟩ := hw.exists_iteratedDeriv_bound (n := 1) (by decide)
  refine ⟨|C|, abs_nonneg _, ?_⟩
  intro j y hy
  have hr := zero_lt_one.trans_le hy
  have hD := hC ‖y‖ hy
  rw [iteratedDeriv_one] at hD
  have hD' : |deriv w ‖y‖| ≤ |C| / ‖y‖ ^ 3 :=
    hD.trans (div_le_div_of_nonneg_right (le_abs_self _) (by positivity))
  have he : ‖(EuclideanSpace.single j (1 : ℝ) : ℝ²)‖ = 1 := by simp
  have hinner : |⟪y, EuclideanSpace.single j 1⟫_ℝ| ≤ ‖y‖ := by
    simpa only [he,mul_one] using abs_real_inner_le_norm y (EuclideanSpace.single j 1)
  have hrot : ‖rotPlane y‖ = ‖y‖ := by
    nlinarith [residual_norm_rot y, norm_nonneg (rotPlane y)]
  have hangular : |⟪rotPlane y, EuclideanSpace.single j 1⟫_ℝ| ≤ ‖y‖ := by
    simpa only [he,hrot,mul_one] using abs_real_inner_le_norm (rotPlane y) (EuclideanSpace.single j 1)
  have hw₁ : |w ‖y‖| ≤ 1 := by rw [abs_of_pos (hw.pos hr)]; exact (hw.lt_one hr).le
  constructor
  · rw [gramRadial,abs_div,abs_mul,abs_of_pos hr]
    apply (div_le_iff₀ hr).2
    exact mul_le_mul hD' hinner (abs_nonneg _) (by positivity)
  · rw [gramAngular,abs_div,abs_mul,abs_of_nonneg (sq_nonneg ‖y‖)]
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    calc
      _ ≤ 1 * ‖y‖ := mul_le_mul hw₁ hangular (abs_nonneg _) zero_le_one
      _ = _ := by field_simp


end GPFilament.LiftSize

end
