/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateConnectionBound
import GPFilament.Linear.LiftRateComponents
import GPFilament.Linear.LiftRateCoreBounds
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.RegionalComparison

/-! # The value and time derivative of the material connection on a lift -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament

open LiftRate LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

private theorem connection_density_core {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      B.ε ≤ 1 → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        |connectionDensity B a t (s,y)| ≤ C*B.c*‖a s‖^2*(max 1 ‖y‖)⁻¹^3 := by
  obtain ⟨A,hA,hAB⟩ := coreTranslation_time_bounds hw
  let k := max 1 (2*K)
  let N := 4*A^2*(3/2*max K 0)
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left _ _)
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨N*k^3,by positivity,?_⟩
  intro P B μ t H a ha hp he hsmall s y hy
  have hK := zero_le_one.trans (gram_background_K H)
  have hyR : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
    linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]))
  have hJ (i : Fin 2) := hAB H he hsmall s i y hy
  have hf := weighted_sum_norm (a s) (fun i ↦ translationCore B t s i y) (fun i ↦ (hJ i).1)
  have hg := weighted_sum_norm (a s) (fun i ↦ coreRate B s i y t) (fun i ↦ (hJ i).2.1)
  let f := dephasedLift B a s y t
  let g := dephasedRate B a s y t
  let n := 2*‖a s‖*A
  have hn : 0 ≤ n := by unfold n; positivity
  have harea := (gram_area_value H s (mem_ball_zero_iff.mp hyR).le).1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hIn : |⟪Complex.I*g,f⟫_ℝ| ≤ n^2 := by
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,pow_two]
    exact mul_le_mul hg hf (norm_nonneg _) hn
  have hraw : |connectionDensity B a t (s,y)| ≤ N*B.c*‖a s‖^2 := by
    rw [connectionDensity_eq H ha hp s hyR,abs_mul,abs_mul,abs_of_nonneg hc]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left harea hc) hIn (abs_nonneg _)
      (mul_nonneg hc (mul_nonneg (by norm_num) hK))).trans_eq (by
        simp only [N,max_eq_left hK,n]
        ring)
  have hyr : max 1 ‖y‖ ≤ k :=
    max_le_max le_rfl (hy.trans (mul_le_mul_of_nonneg_left H.scales.2.2.2.2.2.2.1 (by norm_num)))
  have hInv : k⁻¹ ≤ (max 1 ‖y‖)⁻¹ := inv_anti₀ (zero_lt_one.trans_le (le_max_left _ _)) hyr
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hk.le) hInv 3)
    (show 0 ≤ (N*B.c*‖a s‖^2)*k^3 by positivity)
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hk.ne', one_pow, mul_one] at h
  exact hraw.trans (h.trans_eq (by ring))

private theorem connection_density_exterior {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        |connectionDensity B a t (s,y)| ≤ C*B.c*‖a s‖^2*(max 1 ‖y‖)⁻¹^3 := by
  obtain ⟨A,hA,hAB⟩ := exteriorSum_time_bounds hw K P
  let M := max 0 (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 9)
  let U := (3/2*max K 0) * Real.exp (2*(K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3))
  let C := U*(6*M+6)*A^2
  have hM : 0 ≤ M := le_max_left _ _
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ t H a ha hp hd he s y hr hy
  have hK := zero_le_one.trans (gram_background_K H)
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  let D : Set ℝ² := {z | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],(gram_scaled_radius H hd hy₀).2⟩
  have hT := H.toIsMovingTube.positive.2.1
  let m := valueTimeJet B.T μ s y 1 t
  have hμ : HasDerivWithinAt (μ s y) m (Icc 0 B.T) t := by
    simpa only [m,valueTimeJet,gramJetValue_zero] using
      gram_hasDeriv_jet_t hT hD hyD H.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
  have hm : |m.im| ≤ M*‖y‖⁻¹ := by
    have h := LiftStatic.modulus_time_le H hd he s hr hy₀
    rw [hμ.derivWithin (uniqueDiffOn_Icc hT t ht)] at h
    rw [← div_eq_mul_inv]
    exact (Complex.abs_im_le_norm m).trans (h.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let G := exteriorSum w B μ a s y t
  let j := exteriorSumRate w B μ a s y 1 t
  have h := hAB H hd he a s y hr hy
  have hbr := (exterior_connection_majorants hr₁ (mul_nonneg hA (norm_nonneg (a s))) hM
    (δ := 0) (η := 0) le_rfl le_rfl (G := G) (j := j) (J := 0) (m := m.im) (m' := 0)
    (by simpa only [G,div_eq_mul_inv,← inv_pow] using h.1)
    (by simpa only [G,div_eq_mul_inv] using h.2.1)
    (by simpa only [j,div_eq_mul_inv,← inv_pow] using h.2.2.1)
    (by simpa only [j,div_eq_mul_inv] using h.2.2.2.1)
    (by simp only [Complex.zero_re,abs_zero,add_zero]; positivity)
    (by simp only [Complex.zero_im,abs_zero, mul_zero,add_zero]; positivity)
    hm (by simp only [abs_zero,add_zero]; positivity)).1
  simp only [zero_mul,add_zero] at hbr
  have hWt : |connectionExteriorWeight B μ s y t| ≤ B.c*U := by
    simpa only [U,max_eq_left hK,mul_assoc] using exteriorWeight_bound H hd he s hr hy₀
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  rw [connectionDensity_exterior hw H hd ha hp s hr hy,abs_mul,max_eq_right hr₁]
  exact (mul_le_mul hWt hbr (abs_nonneg _) (mul_nonneg hc hU)).trans_eq (by unfold C; ring)

private theorem connection_value_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ t}, IsLiftBackground w K P B μ t →
      B.d ≤ 1 → B.ε ≤ ε₀ → ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        |connection B a t| ≤ C*B.c*B.coeffSq a := by
  obtain ⟨A,hA,hCore⟩ := connection_density_core hw K
  obtain ⟨D,_hD,hExt⟩ := connection_density_exterior hw K P
  obtain ⟨ζ,hζ,hSmall⟩ := Regional.eventually_log_small (M := max K 0) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  let N := max A D
  have hN := hA.trans (le_max_left A D)
  refine ⟨3*Real.pi*N,by positivity,min 1 ζ,lt_min zero_lt_one hζ,?_⟩
  intro B μ t H hd hε a ha hp
  have he := H.scales.2.2.2.1
  have he₁ := hε.trans (min_le_left _ _)
  have hsmall : K*B.ε*|Real.log B.ε| ≤ 1 := by
    have h := hSmall he (hε.trans (min_le_right _ _))
    rw [Real.rpow_one,Real.rpow_zero,mul_one] at h
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (mul_nonneg (le_max_right _ _) he.le)).trans h
  have hR : 1 ≤ B.R := by
    linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  let V := Ioc 0 B.L ×ˢ ball (0 : ℝ²) B.R
  let W := gramEnvelope
  have hW : (∫ y in ball 0 B.R, W y) ≤ 3*Real.pi := gram_envelope_integral hR
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hPt (p : Q) (hp' : p ∈ V) : ‖connectionDensity B a t p‖ ≤ N*B.c*‖a p.1‖^2*W p.2 := by
    rw [Real.norm_eq_abs]
    have hscale {D' : ℝ} (hD' : D' ≤ N) :
        D'*B.c*‖a p.1‖^2*W p.2 ≤ N*B.c*‖a p.1‖^2*W p.2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hc) (sq_nonneg _))
        (by unfold W gramEnvelope; positivity)
    rcases p with ⟨s,y⟩
    by_cases h : ‖y‖ ≤ 2*B.r₁
    · exact (hCore H ha hp he₁ hsmall s y h).trans (hscale (le_max_left _ _))
    · have h' : B.r₁ ≤ ‖y‖ := by linarith only [le_of_not_ge h,H.scales.2.2.2.2.2.1]
      exact (hExt H ha hp hd he₁ s y h' hp'.2).trans (hscale (le_max_right _ _))
  have hAint : IntegrableOn (fun s ↦ ‖a s‖^2) (Ioc 0 B.L) :=
    (ha.continuous.norm.pow 2).intervalIntegrable 0 B.L |>.1
  have hWint : IntegrableOn W (ball 0 B.R) :=
    (gram_envelope_continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hInt : IntegrableOn (fun p : Q ↦ N*B.c*‖a p.1‖^2*W p.2) V := by
    change Integrable _ (((volume : Measure ℝ).prod (volume : Measure ℝ²)).restrict
      (Ioc 0 B.L ×ˢ ball (0 : ℝ²) B.R))
    rw [← Measure.prod_restrict]
    exact (hAint.const_mul (N*B.c)).mul_prod hWint
  have hI := norm_integral_le_of_norm_le (f := connectionDensity B a t) hInt
    ((ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_ball)).2
      (Filter.Eventually.of_forall hPt))
  have hprod : (∫ p in V, N*B.c*‖a p.1‖^2*W p.2) =
      (∫ s in Ioc 0 B.L, N*B.c*‖a s‖^2) * ∫ y in ball 0 B.R, W y :=
    setIntegral_prod_mul (μ := volume) (ν := volume) (fun s : ℝ ↦ N*B.c*‖a s‖^2) W _ _
  rw [Real.norm_eq_abs,hprod,integral_const_mul] at hI
  rw [connection_tube H ha hp,abs_mul,abs_of_nonneg (inv_nonneg.mpr he.le)]
  refine (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr he.le)).trans ?_
  have hCoeff : 0 ≤ ∫ s in Ioc 0 B.L, ‖a s‖^2 :=
    setIntegral_nonneg measurableSet_Ioc (fun s _ ↦ sq_nonneg ‖a s‖)
  have h := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg hN hc) hCoeff)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr he.le)).trans_eq ?_
  rw [FilamentData.coeffSq,intervalIntegral.integral_of_le H.scales.1.le]
  ring

/-- L11 (`linear-lem-connection`, `linear-eq-connectionbound`): the material connection on a lift, for a coefficient `a` that does not depend on the time, and its derivative in time. -/
theorem material_connection {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) : ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ},
    (∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) → B.d ≤ 1 → B.ε ≤ ε₀ → ∀ t ∈ Icc 0 B.T, ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
      let 𝔠 : ℝ → ℝ := fun t ↦ ∫ x, ⟪Complex.I * (B.c : ℂ) * movingDeriv B.T B.Y B.θ (fun x t ↦ B.lift t a x) x t, B.lift t a x⟫_ℝ
      DifferentiableWithinAt ℝ 𝔠 (Icc 0 B.T) t ∧ |𝔠 t| + |derivWithin 𝔠 (Icc 0 B.T) t| ≤ C * B.c * B.coeffSq a := by
  obtain ⟨A,hA,e,he,hValue⟩ := connection_value_bound hw K P
  obtain ⟨D,hD,f,hf,hRate⟩ := connection_rate_bound hw K P
  refine ⟨A+D,add_nonneg hA hD,min e f,lt_min he hf,?_⟩
  intro B μ H hd hε t ht a ha hp 𝔠
  change DifferentiableWithinAt ℝ (connection B a) (Icc 0 B.T) t ∧
    |connection B a t| + |derivWithin (connection B a) (Icc 0 B.T) t| ≤ (A+D)*B.c*B.coeffSq a
  refine ⟨(connection_deriv_tube H ht ha hp).differentiableWithinAt,?_⟩
  exact (add_le_add (hValue (H t ht) hd (hε.trans (min_le_left _ _)) ha hp)
    (hRate H ht ha hp hd (hε.trans (min_le_right _ _)))).trans_eq (by ring)

end GPFilament

end
