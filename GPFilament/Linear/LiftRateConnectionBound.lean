/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateConnectionCoreBound
public import GPFilament.Linear.LiftRateConnectionWeights
import GPFilament.Linear.LiftRateComponents
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.LiftGramArea

/-! # The uniform bound for the differentiated connection -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem connectionDensity_exterior_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        |derivWithin (fun r ↦ connectionDensity B a r (s,y)) (Icc 0 B.T) t| ≤
          C * B.c * ‖a s‖^2 * connectionWeight B.ε y := by
  obtain ⟨A,hA,hAB⟩ := exteriorSum_time_bounds hw K P
  let M := max 0 (K * (4 * (P.factorial : ℝ) * Real.exp 1) + 9)
  let L := 3 * max K 0 + 2*M
  let U := (3/2*max K 0) * Real.exp (2*(K * (4 * (P.factorial : ℝ) * Real.exp 1) + 3))
  let C := U*(L+1)*(6*M+6)*A^2
  have hM : 0 ≤ M := le_max_left _ _
  have hL : 0 ≤ L := by unfold L; positivity
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht a ha hp hd he₁ s y hr hy
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have he := Ht.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hr₁ := Ht.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  let S := Icc 0 B.T
  let D : Set ℝ² := {z | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := ⟨by linarith only [hr,Ht.scales.2.2.2.2.2.1],
    (gram_scaled_radius Ht hd hy₀).2⟩
  let B₀ (r : ℝ) := connectionExteriorWeight B μ s y r
  let b := fieldDivergence (B.Y · t) (B.point t s y)
  let z (r : ℝ) := exteriorSum w B μ a s y r
  let j (r : ℝ) := exteriorSumRate w B μ a s y 1 r
  let J := exteriorSumRate w B μ a s y 2 t
  let m₁ (r : ℝ) := valueTimeJet B.T μ s y 1 r
  let m₂ := valueTimeJet B.T μ s y 2 t
  let m (r : ℝ) := (m₁ r).im
  let W := connectionWeight B.ε y
  let N := (6*M+6)*(A*‖a s‖)^2*W
  have hμ : HasDerivWithinAt (μ s y) (m₁ t) S t := by
    simpa only [m₁,valueTimeJet,gramJetValue_zero] using
      gram_hasDeriv_jet_t hT hD hyD Ht.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
  have hμ' : HasDerivWithinAt m₁ m₂ S t :=
    hasDerivWithin_tubeJet_time hT hD hyD Ht.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
  have hm := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hμ'
  have hm' : HasDerivWithinAt m m₂.im S t := by
    change HasDerivWithinAt m m₂.im S t at hm
    exact hm
  have hμB : ‖m₁ t‖ ≤ M/‖y‖ := by
    have hh := LiftStatic.modulus_time_le Ht hd he₁ s hr hy₀
    rw [hμ.derivWithin (uniqueDiffOn_Icc hT t ht)] at hh
    exact hh.trans (div_le_div_of_nonneg_right (le_max_right _ _) hr₀.le)
  have hμB' : ‖m₂‖ ≤ M/‖y‖ + B.ε^(1/8:ℝ) := by
    have hh := (gram_jet_eval_le (fun _ ↦ 0) (fun _ ↦ by simp) 0 2 s y t (F := μ)).trans
      (modulus_time₂_bounds Ht hd he₁ s hr hy₀).1
    exact hh.trans (add_le_add_left (div_le_div_of_nonneg_right (by
      exact (by linarith : K * (4 * (P.factorial : ℝ) * Real.exp 1) + 5 ≤
        K * (4 * (P.factorial : ℝ) * Real.exp 1) + 9).trans (le_max_right _ _)) hr₀.le) _)
  have hB := exteriorWeight_bound Ht hd he₁ s hr hy₀
  have hB' : |B₀ t| ≤ B.c*U := by
    simpa only [B₀,U,max_eq_left hK.le,mul_assoc] using hB
  have hb : |b + 2*(m₁ t).re| ≤ L := by
    have hh := (Complex.abs_re_le_norm _).trans (hμB.trans (div_le_self hM hr₁))
    calc
      _ ≤ |b| + 2*|(m₁ t).re| := by
        simpa only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using abs_add_le b (2*(m₁ t).re)
      _ ≤ 3*K + 2*M := add_le_add (LiftStatic.lift_divergence_le Ht _) (mul_le_mul_of_nonneg_left hh (by norm_num))
      _ = L := by simp only [L,max_eq_left hK.le]
  have hJ := hAB Ht hd he₁ a s y hr hy
  have hmain := exterior_connection_majorants hr₁ (mul_nonneg hA (norm_nonneg (a s))) hM
    (Real.rpow_nonneg he.le (1/8:ℝ)) (Real.rpow_nonneg he.le (9/8:ℝ))
    (G := z t) (j := j t) (J := J) (m := m t) (m' := m₂.im)
    (by simpa only [z,div_eq_mul_inv,← inv_pow] using hJ.1)
    (by simpa only [z,div_eq_mul_inv] using hJ.2.1)
    (by simpa only [j,div_eq_mul_inv,← inv_pow] using hJ.2.2.1)
    (by simpa only [j,div_eq_mul_inv] using hJ.2.2.2.1)
    hJ.2.2.2.2.1 (hJ.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (le_mul_of_one_le_left (Real.rpow_nonneg he.le _) (by norm_num : (1:ℝ) ≤ 2)) _)
      (mul_nonneg hA (norm_nonneg _))))
    (by simpa only [div_eq_mul_inv] using (Complex.abs_im_le_norm _).trans hμB)
    (by simpa only [div_eq_mul_inv] using (Complex.abs_im_le_norm _).trans hμB')
  have hW : W = ‖y‖⁻¹^3+B.ε^(1/8:ℝ)*‖y‖⁻¹^2+B.ε^(9/8:ℝ)*‖y‖⁻¹ := by
    simp only [W,connectionWeight,max_eq_right hr₁]
  rw [← hW] at hmain
  change _ ≤ _
  have hz := exteriorSum_derivatives Ht hd a s hr hy₀
  have hwgt := connectionExteriorWeight_rate H ht hd s hr hy
  have hD' := weighted_connection_deriv hz.1 hz.2 hm' hwgt
  have heq (r : ℝ) (hr' : r ∈ S) :
      connectionDensity B a r (s,y) = B₀ r * connectionBracket (z r) (j r) (m r) :=
    connectionDensity_exterior hw (H r hr') hd ha hp s hr hy
  have hder := (hD'.congr heq (heq t ht)).derivWithin (uniqueDiffOn_Icc hT t ht)
  let U₀ := connectionBracket (z t) (j t) (m t)
  let U₁ := connectionBracket (z t) J m₂.im -
    2*m t*((z t).re*(j t).re+(z t).im*(j t).im)
  change derivWithin (fun r ↦ connectionDensity B a r (s,y)) S t =
    B₀ t * (b+2*(m₁ t).re) * U₀ + B₀ t * U₁ at hder
  rw [hder,show B₀ t * (b+2*(m₁ t).re) * U₀ + B₀ t * U₁ =
    B₀ t * ((b+2*(m₁ t).re)*U₀+U₁) by ring,abs_mul]
  have hb' : |(b+2*(m₁ t).re)*U₀| ≤ L*N := by
    rw [abs_mul]
    exact mul_le_mul hb hmain.1 (abs_nonneg _) hL
  have hh : |(b+2*(m₁ t).re)*U₀+U₁| ≤ L*N+N :=
    (abs_add_le ..).trans (add_le_add hb' hmain.2)
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  exact (mul_le_mul hB' hh (abs_nonneg _) (mul_nonneg hc hU)).trans_eq (by
    dsimp only [C,N]
    ring)

theorem connection_rate_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d ≤ 1 → B.ε ≤ ε₀ →
        |derivWithin (connection B a) (Icc 0 B.T) t| ≤ C * B.c * B.coeffSq a := by
  obtain ⟨A,hA,hAB⟩ := connectionDensity_core_bound hw K
  obtain ⟨D,hD,hDB⟩ := connectionDensity_exterior_bound hw K P
  obtain ⟨η,hη,hLog⟩ := Regional.eventually_log_small (M := 1) (η := 1)
    (p := 1/8) (q := 0) zero_lt_one (by norm_num)
  obtain ⟨ζ,hζ,hSmall⟩ := Regional.eventually_log_small (M := max K 0) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  let N := max A D
  have hN := hA.trans (le_max_left A D)
  refine ⟨16*Real.pi*N,by positivity [Real.pi_pos],min (1/4) (min η ζ),
    lt_min (by norm_num) (lt_min hη hζ),?_⟩
  intro B μ H t ht a ha hp hd hε
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have he := Ht.scales.2.2.2.1
  have he₄ := hε.trans (min_le_left _ _)
  have he₁ := he₄.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hεη := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεζ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : K*B.ε*|Real.log B.ε| ≤ 1 := by
    have h := hSmall he hεζ
    rw [Real.rpow_one,Real.rpow_zero,mul_one] at h
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le)
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (mul_nonneg (le_max_right _ _) he.le)).trans h
  have hlog : B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 := by
    have h := hLog he hεη
    rw [one_mul,Real.rpow_zero,mul_one] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg he.le _)).trans h
  have hr : 1 ≤ B.R := by
    linarith only [Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]
  have hr' : 1 ≤ 4*B.d/B.ε := hr
  have hW := connectionWeight_integral he he₄ Ht.scales.2.2.2.2.1 hd hr' hlog
  let V := Ioc 0 B.L ×ˢ ball (0 : ℝ²) B.R
  let W := connectionWeight B.ε
  let f (p : Q) := derivWithin (fun r ↦ connectionDensity B a r p) (Icc 0 B.T) t
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hPt (p : Q) (hp' : p ∈ V) : ‖f p‖ ≤ N*B.c*‖a p.1‖^2*W p.2 := by
    rw [Real.norm_eq_abs]
    have hscale {D' : ℝ} (hD' : D' ≤ N) :
        D'*B.c*‖a p.1‖^2*W p.2 ≤ N*B.c*‖a p.1‖^2*W p.2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD' hc)
          (sq_nonneg _)) (connectionWeight_nonneg he.le _)
    by_cases h : ‖p.2‖ ≤ 2*B.r₁
    · exact (hAB H ht ha hp he₁ hsmall p.1 p.2 h).trans (hscale (le_max_left _ _))
    · have h' : B.r₁ ≤ ‖p.2‖ := by linarith only [le_of_not_ge h,Ht.scales.2.2.2.2.2.1]
      exact (hDB H ht ha hp hd he₁ p.1 p.2 h' hp'.2).trans (hscale (le_max_right _ _))
  have hAint : IntegrableOn (fun s ↦ ‖a s‖^2) (Ioc 0 B.L) :=
    (ha.continuous.norm.pow 2).intervalIntegrable 0 B.L |>.1
  have hWint : IntegrableOn W (ball 0 B.R) :=
    ((connectionWeight_continuous B.ε).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hInt : IntegrableOn (fun p : Q ↦ N*B.c*‖a p.1‖^2*W p.2) V := by
    change Integrable _ (((volume : Measure ℝ).prod (volume : Measure ℝ²)).restrict
      (Ioc 0 B.L ×ˢ ball (0 : ℝ²) B.R))
    rw [← Measure.prod_restrict]
    exact (hAint.const_mul (N*B.c)).mul_prod hWint
  have hI := norm_integral_le_of_norm_le (f := f) hInt
    ((ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_ball)).2
      (Filter.Eventually.of_forall hPt))
  have hh : (∫ p in V, N*B.c*‖a p.1‖^2*W p.2) =
      (∫ s in Ioc 0 B.L, N*B.c*‖a s‖^2) * ∫ y in ball 0 B.R, W y :=
    setIntegral_prod_mul (μ := volume) (ν := volume) (fun s : ℝ ↦ N*B.c*‖a s‖^2) W _ _
  rw [Real.norm_eq_abs,hh,integral_const_mul] at hI
  have heq := (connection_deriv_tube H ht ha hp).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [heq,abs_mul,abs_of_nonneg (inv_nonneg.mpr he.le)]
  refine (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr he.le)).trans ?_
  have hProd := mul_le_mul_of_nonneg_left hW
    (show 0 ≤ N*B.c*(∫ s in Ioc 0 B.L, ‖a s‖^2) by
      exact mul_nonneg (mul_nonneg hN hc) (setIntegral_nonneg measurableSet_Ioc (fun _ _ ↦ sq_nonneg _)))
  refine (mul_le_mul_of_nonneg_left hProd (inv_nonneg.mpr he.le)).trans_eq ?_
  rw [FilamentData.coeffSq,intervalIntegral.integral_of_le Ht.scales.1.le]
  ring

end GPFilament.LiftRate

end
