/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "𝕊²" => sphere (0 : ℝ³) 1
local notation "σ" => Measure.toSphere (volume : Measure ℝ³)

private theorem sphere_norm (ω : 𝕊²) : ‖(ω : ℝ³)‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp ω.property

/-- Polar integration with one inverse power of the radius in three dimensions. -/
theorem lintegral_inv_norm_ball_eq_spherical {F : ℝ³ → ℝ≥0∞} (hF : Measurable F)
    (x : ℝ³) (T : ℝ) :
    (∫⁻ y in ball (0 : ℝ³) T, ENNReal.ofReal (‖y‖⁻¹) * F (x + y)) =
      ∫⁻ r in Ioo 0 T, ENNReal.ofReal r * ∫⁻ ω : 𝕊², F (x + r • (ω : ℝ³)) ∂σ := by
  let H : ℝ³ → ℝ≥0∞ := (ball 0 T).indicator fun y ↦ ENNReal.ofReal (‖y‖⁻¹) * F (x + y)
  let e := homeomorphUnitSphereProd ℝ³
  have hp := (volume : Measure ℝ³).measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ ℝ³ - 1 = 2 by simp] at hp
  have hpolar : ∫⁻ y, H y = ∫⁻ p, H ((e.symm p : ({0}ᶜ : Set ℝ³)) : ℝ³)
      ∂(Measure.prod σ (Measure.volumeIoiPow 2)) := by
    calc
      _ = ∫⁻ y : ({0}ᶜ : Set ℝ³), H y ∂(volume : Measure ℝ³).comap Subtype.val := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
      _ = _ := ((MeasurePreserving.symm e.toMeasurableEquiv hp).lintegral_comp_emb
        e.symm.measurableEmbedding (fun y : ({0}ᶜ : Set ℝ³) ↦ H y)).symm
  have hprod : Measurable (fun p : 𝕊² × Ioi (0 : ℝ) ↦ H (p.2.val • (p.1 : ℝ³))) := by
    have hH : Measurable H := (by fun_prop : Measurable
      (fun y : ℝ³ ↦ ENNReal.ofReal (‖y‖⁻¹) * F (x + y))).indicator measurableSet_ball
    exact hH.comp (show Measurable (fun p : 𝕊² × Ioi (0 : ℝ) ↦ p.2.val • (p.1 : ℝ³)) by fun_prop)
  rw [← lintegral_indicator measurableSet_ball]
  change ∫⁻ y, H y = _
  rw [hpolar]
  simp_rw [show ∀ p : 𝕊² × Ioi (0 : ℝ), ((e.symm p : ({0}ᶜ : Set ℝ³)) : ℝ³) =
    p.2.val • (p.1 : ℝ³) from homeomorphUnitSphereProd_symm_apply_coe ℝ³]
  rw [lintegral_prod_symm _ hprod.aemeasurable, Measure.volumeIoiPow,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hprod.lintegral_prod_left']
  change (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.val ^ 2) *
    ∫⁻ ω : 𝕊², H (r.val • (ω : ℝ³)) ∂σ ∂(volume : Measure ℝ).comap Subtype.val) = _
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2) *
    ∫⁻ ω : 𝕊², H (r • (ω : ℝ³)) ∂σ)]
  let K : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal r * ∫⁻ ω : 𝕊², F (x + r • (ω : ℝ³)) ∂σ
  have hK : (∫⁻ r in Ioi (0 : ℝ), (Ioo 0 T).indicator K r) = ∫⁻ r in Ioo 0 T, K r := by
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
  change _ = ∫⁻ r in Ioo 0 T, K r
  rw [← hK]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr' : 0 < r := hr
  by_cases hT : r < T
  · rw [indicator_of_mem (show r ∈ Ioo 0 T from ⟨hr', hT⟩)]
    unfold K
    have hω (ω : 𝕊²) : H (r • (ω : ℝ³)) =
        ENNReal.ofReal r⁻¹ * F (x + r • (ω : ℝ³)) := by
      have hn : ‖r • (ω : ℝ³)‖ = r := by
        rw [norm_smul, sphere_norm, mul_one, Real.norm_of_nonneg hr'.le]
      simp [H, mem_ball, dist_zero_right, hn, hT]
    simp_rw [hω]
    rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 2
    field_simp
  · rw [indicator_of_notMem (fun h : r ∈ Ioo 0 T ↦ hT h.2)]
    have hω (ω : 𝕊²) : H (r • (ω : ℝ³)) = 0 := by
      have hn : ‖r • (ω : ℝ³)‖ = r := by
        rw [norm_smul, sphere_norm, mul_one, Real.norm_of_nonneg hr'.le]
      simp [H, mem_ball, dist_zero_right, hn, hT]
    simp [hω]

private def bracket (x : ℝ³) : ℝ := √(1 + ‖x‖ ^ 2)
private def weight (x : ℝ³) : ℝ := (bracket x ^ 3)⁻¹

private theorem bracket_sq (x : ℝ³) : bracket x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem norm_le_bracket (x : ℝ³) : ‖x‖ ≤ bracket x :=
  (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ bracket x from Real.sqrt_nonneg _)).mp (by rw [bracket_sq]; linarith)

private theorem one_le_bracket (x : ℝ³) : 1 ≤ bracket x :=
  (sq_le_sq₀ zero_le_one (show 0 ≤ bracket x from Real.sqrt_nonneg _)).mp (by rw [bracket_sq]; nlinarith [sq_nonneg ‖x‖])

private theorem bracket_le (x : ℝ³) : bracket x ≤ 1 + ‖x‖ :=
  (sq_le_sq₀ (show 0 ≤ bracket x from Real.sqrt_nonneg _) (by positivity)).mp
    (by rw [bracket_sq]; nlinarith [norm_nonneg x])

@[fun_prop] private theorem continuous_weight : Continuous weight := by
  apply Continuous.inv₀ (by unfold bracket; fun_prop)
  intro x
  exact pow_ne_zero _ (by linarith [one_le_bracket x])

private theorem weight_nonneg (x : ℝ³) : 0 ≤ weight x := by
  exact inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) _)

private theorem weight_le_one (x : ℝ³) : weight x ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_bracket x))

/-- The spatial integrand of the weighted spherical mean is integrable. -/
theorem spherical_means_inner_integrable (x : ℝ³) (r : ℝ) :
    Integrable (fun ω : 𝕊² ↦ (√(1 + ‖x + r • (ω : ℝ³)‖ ^ 2) ^ 3)⁻¹) σ := by
  change Integrable (fun ω : 𝕊² ↦ weight (x + r • (ω : ℝ³))) σ
  exact (by fun_prop : Continuous (fun ω : 𝕊² ↦ weight (x + r • (ω : ℝ³)))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The radius integrand of the weighted spherical mean is interval integrable. -/
theorem spherical_means_outer_integrable (x : ℝ³) (T : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ r * ∫ ω : 𝕊²,
      (√(1 + ‖x + r • (ω : ℝ³)‖ ^ 2) ^ 3)⁻¹ ∂σ) volume 0 T := by
  change IntervalIntegrable (fun r : ℝ ↦ r * ∫ ω : 𝕊², weight (x + r • (ω : ℝ³)) ∂σ) volume 0 T
  apply Continuous.intervalIntegrable
  refine continuous_id.mul ?_
  apply continuous_of_dominated
    (bound := fun _ : 𝕊² ↦ (1 : ℝ))
  · intro r
    exact (spherical_means_inner_integrable x r).aestronglyMeasurable
  · intro r
    exact .of_forall fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _)]; exact weight_le_one _
  · exact integrable_const _
  · exact .of_forall fun ω ↦ by fun_prop

private theorem ofReal_intervalIntegral {f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : IntervalIntegrable f volume 0 R) (hn : ∀ r ∈ Ioo 0 R, 0 ≤ f r) :
    ENNReal.ofReal (∫ r in (0 : ℝ)..R, f r) = ∫⁻ r in Ioo 0 R, ENNReal.ofReal (f r) := by
  rw [intervalIntegral.integral_of_le hR, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mpr hf.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact hn r hr

private theorem lintegral_inv_norm_ball (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ y in ball (0 : ℝ³) R, ENNReal.ofReal (‖y‖⁻¹)) = σ univ * ENNReal.ofReal (R ^ 2 / 2) := by
  have he := lintegral_inv_norm_ball_eq_spherical (F := fun _ ↦ 1) measurable_const 0 R
  simp only [mul_one, lintegral_const, one_mul] at he
  rw [he]
  simp_rw [mul_comm (ENNReal.ofReal _) (σ univ)]
  rw [lintegral_const_mul _ (show Measurable (fun r : ℝ ↦ ENNReal.ofReal r) by fun_prop),
    ← ofReal_intervalIntegral (f := fun r : ℝ ↦ r) hR (continuous_id.intervalIntegrable 0 R) (fun _ hr ↦ hr.1.le)]
  simp [integral_id]

private theorem radial_weight_bound (R : ℝ) (hR : 0 ≤ R) :
    (∫⁻ y in ball (0 : ℝ³) R, ENNReal.ofReal (weight y)) ≤
      σ univ * ENNReal.ofReal (2 * Real.log (1 + R)) := by
  let F : ℝ³ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖z‖ * weight z)
  have he := lintegral_inv_norm_ball_eq_spherical (F := F) (by unfold F; fun_prop) 0 R
  simp only [zero_add] at he
  have hleft : (∫⁻ y in ball (0 : ℝ³) R, ENNReal.ofReal (weight y)) =
      ∫⁻ y in ball (0 : ℝ³) R, ENNReal.ofReal (‖y‖⁻¹) * F y := by
    apply lintegral_congr_ae
    have hz : ∀ᵐ y : ℝ³ ∂volume.restrict (ball (0 : ℝ³) R), y ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hz] with y hy
    dsimp [F]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg y))]
    congr 1
    rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy), one_mul]
  have hcomp (r : ℝ) (hr : 0 < r) (ω : 𝕊²) :
      ENNReal.ofReal r * F (r • (ω : ℝ³)) ≤ ENNReal.ofReal (2 * (r + 1)⁻¹) := by
    let y : ℝ³ := r • (ω : ℝ³)
    have hy : ‖y‖ = r := by
      change ‖r • (ω : ℝ³)‖ = r
      rw [norm_smul, sphere_norm, mul_one, Real.norm_of_nonneg hr.le]
    dsimp [F]
    rw [← ENNReal.ofReal_mul hr.le]
    apply ENNReal.ofReal_le_ofReal
    change r * (‖y‖ * weight y) ≤ _
    have hb : 0 < bracket y := zero_lt_one.trans_le (one_le_bracket y)
    have hrb : r ≤ bracket y := hy ▸ norm_le_bracket y
    have h₁ : r * (‖y‖ * weight y) ≤ (bracket y)⁻¹ := by
      rw [hy, weight, ← mul_assoc, ← div_eq_mul_inv]
      apply (div_le_iff₀ (pow_pos hb 3)).2
      rw [inv_mul_eq_div, pow_succ, mul_comm (bracket y ^ 2), mul_div_cancel_left₀ _ hb.ne']
      nlinarith
    apply h₁.trans
    have : r + 1 ≤ 2 * bracket y := by linarith [one_le_bracket y]
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < r + 1)).2
    rw [inv_mul_eq_div, div_le_iff₀ hb]
    linarith
  rw [hleft, he]
  calc
    _ ≤ ∫⁻ r in Ioo 0 R, σ univ * ENNReal.ofReal (2 * (r + 1)⁻¹) := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      rw [← lintegral_const_mul _ (by unfold F; fun_prop)]
      rw [mul_comm (σ univ), ← lintegral_const]
      exact lintegral_mono (fun ω ↦ hcomp r hr.1 ω)
    _ = _ := by
      rw [lintegral_const_mul _ (by fun_prop), ← ofReal_intervalIntegral hR]
      · congr 2
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right
          (fun t : ℝ ↦ t⁻¹), zero_add, integral_inv_of_pos zero_lt_one (by positivity),
          div_one, add_comm R]
      · apply ContinuousOn.intervalIntegrable
        apply continuousOn_const.mul
        apply ContinuousOn.inv₀ (by fun_prop)
        intro r hr
        have : r ∈ Icc 0 R := by rwa [uIcc_of_le hR] at hr
        linarith [this.1]
      · intro r hr
        have := hr.1
        positivity

private theorem shifted_bracket_lower {x y : ℝ³} (h : 2 * ‖y‖ ≤ ‖x‖) :
    bracket x ≤ 2 * bracket (x + y) := by
  have hn : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    simpa using norm_sub_le (x + y) y
  have ht : ‖x‖ ≤ 2 * ‖x + y‖ := by linarith
  apply (sq_le_sq₀ (show 0 ≤ bracket x from Real.sqrt_nonneg _) (by
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, bracket_sq, bracket_sq]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht)
    (show 0 ≤ 2 * ‖x + y‖ + ‖x‖ by positivity)]

private theorem near_weight_bound {x y : ℝ³} (h : 2 * ‖y‖ ≤ ‖x‖) :
    bracket x * weight (x + y) ≤ 8 / bracket x ^ 2 := by
  have hx : 0 < bracket x := zero_lt_one.trans_le (one_le_bracket x)
  have hz : 0 < bracket (x + y) := zero_lt_one.trans_le (one_le_bracket (x + y))
  have hc := pow_le_pow_left₀ hx.le (shifted_bracket_lower h) 3
  rw [mul_pow] at hc
  change bracket x * (bracket (x + y) ^ 3)⁻¹ ≤ _
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (pow_pos hz _) (pow_pos hx _)).mpr
  nlinarith only [hc]

private theorem weighted_ball_bound (T : ℝ) (hT : 2 ≤ T) (x : ℝ³) :
    (∫⁻ y in ball (0 : ℝ³) T, ENNReal.ofReal (bracket x * ‖y‖⁻¹ * weight (x + y))) ≤
      σ univ * ENNReal.ofReal (18 + 12 * Real.log (2 + T)) := by
  have hlog0 : 0 ≤ Real.log (2 + T) := (Real.log_pos (by linarith)).le
  let R := ‖x‖ + 1
  -- Bound the region near the origin, the translated region, and the remaining unit ball.
  let A : ℝ³ → ℝ≥0∞ := (ball 0 R).indicator fun y ↦
    ENNReal.ofReal (8 / bracket x ^ 2) * ENNReal.ofReal (‖y‖⁻¹)
  let B : ℝ³ → ℝ≥0∞ := fun y ↦ (ball (0 : ℝ³) (3 * T)).indicator
    (fun z ↦ ENNReal.ofReal (3 * weight z)) (x + y)
  let D : ℝ³ → ℝ≥0∞ := (ball 0 1).indicator fun y ↦ ENNReal.ofReal 3 * ENNReal.ofReal (‖y‖⁻¹)
  have hmA : Measurable A := (by fun_prop : Measurable
    (fun y : ℝ³ ↦ ENNReal.ofReal (8 / bracket x ^ 2) * ENNReal.ofReal (‖y‖⁻¹))).indicator measurableSet_ball
  have hmB : Measurable B := ((by fun_prop : Measurable
    (fun z : ℝ³ ↦ ENNReal.ofReal (3 * weight z))).indicator measurableSet_ball).comp (by fun_prop)
  have hpoint (y : ℝ³) (hy : y ∈ ball (0 : ℝ³) T) :
      ENNReal.ofReal (bracket x * ‖y‖⁻¹ * weight (x + y)) ≤ A y + B y + D y := by
    have hyT : ‖y‖ < T := by simpa [mem_ball, dist_zero_right] using hy
    by_cases hnear : 2 * ‖y‖ ≤ ‖x‖
    · have hyR : y ∈ ball (0 : ℝ³) R := by
        rw [mem_ball, dist_zero_right]
        dsimp [R]
        linarith [norm_nonneg y]
      have hA : ENNReal.ofReal (bracket x * ‖y‖⁻¹ * weight (x + y)) ≤ A y := by
        dsimp only [A]
        rw [indicator_of_mem hyR, ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (bracket x * weight (x + y)) * ‖y‖⁻¹ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (near_weight_bound hnear) (by positivity)
      exact hA.trans (le_self_add.trans le_self_add)
    · have hx : ‖x‖ < 2 * ‖y‖ := lt_of_not_ge hnear
      by_cases hlarge : 1 ≤ ‖y‖
      · have hz : x + y ∈ ball (0 : ℝ³) (3 * T) := by
          rw [mem_ball, dist_zero_right]
          linarith [norm_add_le x y]
        have hbr : bracket x * ‖y‖⁻¹ ≤ 3 := by
          rw [← div_eq_mul_inv]
          apply (div_le_iff₀ (zero_lt_one.trans_le hlarge)).mpr
          linarith [bracket_le x]
        have hB : ENNReal.ofReal (bracket x * ‖y‖⁻¹ * weight (x + y)) ≤ B y := by
          dsimp only [B]
          rw [indicator_of_mem hz]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hbr (weight_nonneg _))
        exact hB.trans (le_add_self.trans le_self_add)
      · have hsmall : y ∈ ball (0 : ℝ³) 1 := by
          rw [mem_ball, dist_zero_right]
          exact lt_of_not_ge hlarge
        have hD : ENNReal.ofReal (bracket x * ‖y‖⁻¹ * weight (x + y)) ≤ D y := by
          dsimp only [D]
          rw [indicator_of_mem hsmall, ← ENNReal.ofReal_mul (by norm_num)]
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ bracket x * ‖y‖⁻¹ * 1 := mul_le_mul_of_nonneg_left (weight_le_one _) (by
              exact mul_nonneg (Real.sqrt_nonneg _) (by positivity))
            _ ≤ 3 * ‖y‖⁻¹ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right (by linarith [bracket_le x, lt_of_not_ge hlarge])
                (by positivity)
        exact hD.trans le_add_self
  have hA : (∫⁻ y, A y) ≤ σ univ * ENNReal.ofReal 16 := by
    dsimp only [A]
    rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ (by fun_prop),
      lintegral_inv_norm_ball R (by dsimp [R]; positivity)]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    have hb : 0 < bracket x := zero_lt_one.trans_le (one_le_bracket x)
    have hR : R ≤ 2 * bracket x := by dsimp [R]; linarith [norm_le_bracket x, one_le_bracket x]
    have hR2 := pow_le_pow_left₀ (show 0 ≤ R by dsimp [R]; positivity) hR 2
    rw [mul_pow] at hR2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (pow_pos hb 2)).mpr
    linarith
  have hB : (∫⁻ y, B y) ≤ σ univ * ENNReal.ofReal (12 * Real.log (2 + T)) := by
    dsimp only [B]
    rw [lintegral_add_left_eq_self, lintegral_indicator measurableSet_ball]
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    rw [lintegral_const_mul _ (by fun_prop)]
    apply (show ENNReal.ofReal 3 * (∫⁻ y in ball (0 : ℝ³) (3 * T), ENNReal.ofReal (weight y)) ≤
        ENNReal.ofReal 3 * (σ univ * ENNReal.ofReal (2 * Real.log (1 + 3 * T))) by
      gcongr
      exact radial_weight_bound _ (by positivity)).trans
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have hlog : Real.log (1 + 3 * T) ≤ 2 * Real.log (2 + T) := calc
      _ ≤ Real.log ((2 + T) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by simp
    exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by linarith))
  have hD : (∫⁻ y, D y) ≤ σ univ * ENNReal.ofReal 2 := by
    dsimp only [D]
    rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ (by fun_prop),
      lintegral_inv_norm_ball 1 zero_le_one, mul_left_comm,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    gcongr
    norm_num
  calc
    _ ≤ ∫⁻ y in ball (0 : ℝ³) T, A y + B y + D y := setLIntegral_mono' measurableSet_ball hpoint
    _ ≤ ∫⁻ y, A y + B y + D y := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = (∫⁻ y, A y) + (∫⁻ y, B y) + ∫⁻ y, D y := by
      have hm : Measurable (fun y ↦ A y + B y) := hmA.add hmB
      rw [lintegral_add_left hm D, lintegral_add_left hmA B]
    _ ≤ σ univ * ENNReal.ofReal 16 + σ univ * ENNReal.ofReal (12 * Real.log (2 + T)) + σ univ * ENNReal.ofReal 2 :=
      add_le_add (add_le_add hA hB) hD
    _ = _ := by
      rw [← mul_add, ← mul_add]
      congr 1
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      congr 1
      ring

/-- **Lemma 7.2.** The weighted spherical means of `⟨x⟩⁻³`, integrated in the radius, grow like a logarithm. -/
theorem spherical_means : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ x : ℝ³,
    √(1 + ‖x‖ ^ 2) * ∫ r in (0 : ℝ)..T, r * ∫ ω : Metric.sphere (0 : ℝ³) 1,
      (√(1 + ‖x + r • (ω : ℝ³)‖ ^ 2) ^ 3)⁻¹ ∂(volume : Measure ℝ³).toSphere ≤ C * Real.log (2 + T) := by
  refine ⟨(σ univ).toReal * (18 / Real.log 4 + 12), ?_⟩
  intro T hT x
  have hT0 : 0 ≤ T := by linarith
  change bracket x * (∫ r in (0 : ℝ)..T, r * ∫ ω : 𝕊², weight (x + r • (ω : ℝ³)) ∂σ) ≤ _
  have he : ENNReal.ofReal (bracket x * (∫ r in (0 : ℝ)..T,
        r * ∫ ω : 𝕊², weight (x + r • (ω : ℝ³)) ∂σ)) =
      ∫⁻ y in ball (0 : ℝ³) T, ENNReal.ofReal (bracket x * ‖y‖⁻¹ * weight (x + y)) := by
    rw [ENNReal.ofReal_mul (show 0 ≤ bracket x from Real.sqrt_nonneg _),
      ofReal_intervalIntegral hT0 (show IntervalIntegrable
        (fun r : ℝ ↦ r * ∫ ω : 𝕊², weight (x + r • (ω : ℝ³)) ∂σ) volume 0 T from
        spherical_means_outer_integrable x T)]
    · have houter : (∫⁻ r in Ioo 0 T, ENNReal.ofReal
            (r * ∫ ω : 𝕊², weight (x + r • (ω : ℝ³)) ∂σ)) =
          ∫⁻ r in Ioo 0 T, ENNReal.ofReal r *
            ∫⁻ ω : 𝕊², ENNReal.ofReal (weight (x + r • (ω : ℝ³))) ∂σ := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro r hr
        dsimp only
        rw [ENNReal.ofReal_mul hr.1.le, ofReal_integral_eq_lintegral_ofReal
          (show Integrable (fun ω : 𝕊² ↦ weight (x + r • (ω : ℝ³))) σ from
            spherical_means_inner_integrable x r) (.of_forall fun _ ↦ weight_nonneg _)]
      have hpolar := lintegral_inv_norm_ball_eq_spherical
        (F := fun y ↦ ENNReal.ofReal (weight y)) (by fun_prop) x T
      rw [houter, ← hpolar, ← lintegral_const_mul _ (by fun_prop)]
      apply setLIntegral_congr_fun measurableSet_ball
      intro y _
      dsimp only
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg y)),
        ← ENNReal.ofReal_mul (show 0 ≤ bracket x from Real.sqrt_nonneg _), mul_assoc]
    · intro r hr
      exact mul_nonneg hr.1.le (integral_nonneg (fun _ ↦ weight_nonneg _))
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog : Real.log 4 ≤ Real.log (2 + T) := Real.log_le_log (by norm_num) (by linarith)
  have hn : 0 ≤ 18 + 12 * Real.log (2 + T) := by linarith
  have hbound := weighted_ball_bound T hT x
  rw [← he, ← ENNReal.ofReal_toReal (measure_ne_top σ univ), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hbound
  apply ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hn)).mp hbound).trans
  rw [mul_assoc]
  gcongr
  rw [add_mul, div_mul_eq_mul_div]
  have h : 18 ≤ 18 * Real.log (2 + T) / Real.log 4 := by
    apply (le_div_iff₀ hlog4).mpr
    linarith
  linarith

end GPFilament

end
