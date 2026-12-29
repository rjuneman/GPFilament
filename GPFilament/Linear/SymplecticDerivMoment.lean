/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticDerivEstimates
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube
import GPFilament.Linear.Lift
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.ProjectionsAuxiliary

/-! # The bound on the derivative of the symplectic measurements -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.SymplecticDeriv

open LiftSize LiftStatic LiftTime Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem longTest_sq_integral {w K P B μ t m} (H : IsLiftBackground w K P B μ t)
    (hm : 0 < m) (hlower : ∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (i : Fin 2)
    (hd : B.d ≤ 1) (he₄ : B.ε ≤ 1 / 4) (heL : B.ε ≤ Real.exp (-1))
    {A : ℝ} (hA : 0 ≤ A)
    (hT : ∀ p : Q, p.2 ∈ ball 0 B.R → ‖test B t i p‖ ≤ A * weight p.2) :
    B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, (B.ε * ∫ y in ball 0 B.R, longTest B t m i h (s,y)) ^ 2) ≤
      (A ^ 2 * (18 * Real.pi * max K 0)) * |Real.log B.ε| * B.longForm t h := by
  let L := |Real.log B.ε|
  let F (s : ℝ) := ∫ y in ball 0 B.R, longTest B t m i h (s,y)
  let Q₀ (s : ℝ) := ∫ y in ball 0 B.R, Regional.longDensity B t h (s,y)
  let C := (A ^ 2 * (18 * Real.pi * max K 0)) * L
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he := H.scales.2.2.2.1
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hsub {y : ℝ²} (hy : ‖y‖ ≤ B.R) : ‖y‖ < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hQ := Regional.longDensity_continuousOn Hs hm hlower hh
  have hQn (s : ℝ) : 0 ≤ Q₀ s := setIntegral_nonneg measurableSet_ball fun y hy ↦
    Regional.longDensity_nonneg Hs h (s,y) (hsub (mem_ball_zero_iff.mp hy).le).le
  have hQcont (s : ℝ) :
      ContinuousOn (fun y ↦ Regional.longDensity B t h (s,y)) (closedBall 0 B.R) :=
    hQ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨mem_univ s,mem_ball_zero_iff.mpr (hsub (mem_closedBall_zero_iff.mp hy))⟩)
  have hIQ : IntervalIntegrable Q₀ volume 0 B.L :=
    Regional.intervalIntegrable_nested measurableSet_ball
      (((hQ.mono (show Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R ⊆
        univ ×ˢ ball 0 (Regional.radius B) from fun p hp ↦
          ⟨mem_univ p.1,mem_ball_zero_iff.mpr (hsub (mem_closedBall_zero_iff.mp hp.2))⟩)).integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
        (Set.prod_mono (by rw [uIoc_of_le H.scales.1.le]; exact Ioc_subset_Icc_self)
          ball_subset_closedBall))
  have hpoint (s : ℝ) : (B.ε * F s) ^ 2 ≤ (B.ε * C) * Q₀ s := by
    have H₀ := disc_weighted_measurement hR (mul_nonneg hA (Real.sqrt_nonneg (3 * K * B.ε⁻¹)))
      (hQcont s) (f := fun y ↦ longTest B t m i h (s,y))
      (fun y hy ↦ Regional.longDensity_nonneg Hs h (s,y) (hsub (mem_ball_zero_iff.mp hy).le).le)
      (fun y hy ↦ longTest_pointwise H hm hlower hh i (s,y)
        (hsub (mem_ball_zero_iff.mp hy).le) (hT (s,y) hy))
    change F s ^ 2 ≤ _ at H₀
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 3 * K * B.ε⁻¹)] at H₀
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left H₀ (sq_nonneg _)).trans ?_
    have hlog := radius_log_le he H.scales.2.2.2.2.1 hd he₄ heL
    have h := mul_le_mul_of_nonneg_right hlog (hQn s)
    unfold C L
    rw [max_eq_left hK.le]
    have hEq : B.ε ^ 2 * (A ^ 2 * (3 * K * B.ε⁻¹) *
        (2 * Real.pi * (1 / 2 + Real.log B.R)) * Q₀ s) =
        (6 * B.ε * A ^ 2 * K * Real.pi) * ((1 / 2 + Real.log B.R) * Q₀ s) := by
      field_simp [he.ne']
      ring
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6 * B.ε * A ^ 2 * K * Real.pi)).trans_eq (by ring)
  have hF := disc_continuous (R := B.R) (longTest_continuous H hm hh i)
  have hin := normalized_integral_bound he H.scales.1.le
    (((hF.const_mul B.ε).pow 2).intervalIntegrable _ _) hIQ (fun s _ ↦ hpoint s)
  change _ ≤ _
  refine hin.trans_eq ?_
  rw [show (∫ s in (0 : ℝ)..B.L, Q₀ s) = B.longForm t h from (Regional.longFormOn_eq _ _).symm]
  field_simp [he.ne']
  dsimp only [C,L]
  ring

theorem error_lift_sq_integral {w K P B μ t m} (H : IsLiftBackground w K P B μ t)
    (hm : 0 < m) (i : Fin 2) (hd : B.d ≤ 1) (he₄ : B.ε ≤ 1 / 4) (heL : B.ε ≤ Real.exp (-1))
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hT : ∀ p : Q, p.2 ∈ ball 0 B.R → ‖testRate B t m i p‖ ≤ D * weight p.2)
    (htr : ∀ s j y, y ∈ ball (0 : ℝ²) B.R → ‖B.translation t j s y‖ ≤ A * weight y) :
    B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, (B.ε * momentRateError B t m i (B.lift t a) s) ^ 2) ≤
      (12 * A * D * Real.pi) ^ 2 * |Real.log B.ε| * B.c * B.coeffSq a := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have he := H.scales.2.2.2.1
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  let L := |Real.log B.ε|
  let T (s : ℝ) (y : ℝ²) := ⟪testRate B t m i (s,y), B.lift t a (B.point t s y)⟫_ℝ
  let e (s : ℝ) := momentRateError B t m i (B.lift t a) s
  have hpoint (s : ℝ) : (B.ε * e s) ^ 2 ≤ ((12 * A * D * Real.pi) ^ 2 * L * B.c) * ‖a s‖ ^ 2 := by
    have htest (y : ℝ²) (hy : y ∈ ball 0 B.R) : ‖T s y‖ ≤ (2 * A * D * ‖a s‖) * weight y ^ 2 := by
      have hf : ‖B.lift t a (B.point t s y)‖ ≤ 2 * ‖a s‖ * (A * weight y) := by
        apply (sq_le_sq₀ (norm_nonneg _) (by positivity [weight_nonneg y])).mp
        exact (lift_norm_sq_le_of_translation_le H.toIsMovingTube ht hp s hy (fun j ↦ htr s j y hy)).trans_eq
          (by ring)
      exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hT (s,y) hy) hf (norm_nonneg _)
        (mul_nonneg hD (weight_nonneg y)))).trans_eq (by ring)
    have htest' : ‖e s‖ ≤ (12 * A * D * Real.pi) * L * ‖a s‖ := by
      change ‖∫ y in ball (0 : ℝ²) B.R, T s y‖ ≤ _
      have hI : IntegrableOn (fun y ↦ (2 * A * D * ‖a s‖) * weight y ^ 2) (ball 0 B.R) :=
        disc_integrable ((weight_continuous.pow 2).const_mul
          (2 * A * D * ‖a s‖)).continuousOn
      have h := norm_integral_le_of_norm_le hI (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with y hy
        exact htest y hy)
      rw [integral_const_mul,show (∫ y in ball (0 : ℝ²) B.R, weight y ^ 2) =
        2 * Real.pi * (1 / 2 + Real.log B.R) from inverse_radius_mass hR] at h
      exact (h.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (radius_log_le he H.scales.2.2.2.2.1 hd he₄ heL) (by positivity))
        (by positivity))).trans_eq (by ring)
    have hh := pow_le_pow_left₀ (norm_nonneg _) htest' 2
    rw [Real.norm_eq_abs,sq_abs] at hh
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by unfold FilamentData.c L; ring)
  have he' := momentRateError_continuous H hm i
    (lift_sobolev_slice H.toIsMovingTube ht ha hp).1.continuous
  exact normalized_integral_bound he H.scales.1.le
    (((he'.const_mul B.ε).pow 2).intervalIntegrable _ _)
    ((ha.continuous.norm.pow 2).intervalIntegrable _ _) (fun s _ ↦ hpoint s)

set_option maxHeartbeats 900000 in
theorem moment_deriv_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ t},
      IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → B.ε ≤ 1 / 4 →
      B.ε ≤ Real.exp (-1) → B.ε * (1 + |Real.log B.ε|) ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 → (∀ x, B.r₁ ≤ B.dist t x → m ≤ ‖B.V x t‖) →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t a x
        IsSobolevSmooth u → B.farForm t u = B.farForm t h →
        B.coeffSq (fun s ↦ B.ε • deriv (B.symplecticMoment t h) s) ≤ C * |Real.log B.ε| *
          (B.longForm t h + B.transverseEnergy t w u + B.c * B.coeffSq a) := by
  obtain ⟨A,hA,hAB⟩ := lift_translation_le hw K P
  obtain ⟨D,hD,hDB⟩ := testRate_bounds hw K P hm
  obtain ⟨δ,hδ,herr⟩ := error_pairing_bound hw K P hm
  refine ⟨min (1 / 4) δ,lt_min (by norm_num) hδ,?_⟩
  intro d hd
  obtain ⟨M,hM,e,he,hMB⟩ := herr d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  let T := 3 / 2 * max K 0 * A
  let C₁ := T ^ 2 * (18 * Real.pi * max K 0)
  let C₂ := (12 * A * D * Real.pi) ^ 2
  let C := 6 * (C₁ + M + C₂)
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 ≤ C₂ := sq_nonneg _
  refine ⟨C,by dsimp only [C]; positivity,e,he,?_⟩
  intro B μ t H hBd hε he₄ heL helog hcore hlower h hh a ha hp u hu hfar
  let Hs := H.toIsRateBackground.toIsStaticBackground
  let L := |Real.log B.ε|
  let E := B.transverseEnergy t w u
  let Q₀ := B.longForm t h
  let aM := B.c * B.coeffSq a
  let p := B.symplecticMoment t h
  have hL := log_ge_one H.scales.2.2.2.1 heL
  have hR : 0 < B.R := LiftGeometry.radius_pos H.toIsMovingTube
  have he₀ := H.scales.2.2.2.1
  have he₁ : B.ε ≤ 1 := he₄.trans (by norm_num)
  have hd' : B.d ≤ 1 / 4 := hBd ▸ hd.2.trans (min_le_left _ _)
  have hd'' := hd'.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have htr := hAB H hd'' he₁
  have hT (i : Fin 2) (q : Q) (hq : q.2 ∈ ball 0 B.R) : ‖test B t i q‖ ≤ T * weight q.2 := by
    have harea := (gram_area_value H q.1 (mem_ball_zero_iff.mp hq).le).1
    rw [test,norm_smul,Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul]
    exact (mul_le_mul (harea.trans (mul_le_mul_of_nonneg_left (le_max_left K 0) (by norm_num)))
      (htr q.1 i q.2 hq) (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [T,weight]; ring)
  have hD' := hDB H hd' he₁ hcore hlower
  have hfar' := Regional.farForm_le_longForm Hs hm hlower hh.1
  have hdL : 0 ≤ Q₀ := Regional.longForm_nonneg Hs h
  have hdE : 0 ≤ E := Regional.transverseEnergy_nonneg Hs u
  have hDa : 0 ≤ aM := mul_nonneg (by unfold FilamentData.c; positivity)
    (coeffSq_nonneg he₀.le H.scales.1.le a)
  have hFar : 0 ≤ B.farForm t u := Regional.farForm_nonneg Hs u
  let k := B.lift t a
  have hk := lift_sobolev_slice H.toIsMovingTube ht ha hp
  let F (i : Fin 2) (s : ℝ) := ∫ y in ball 0 B.R, longTest B t m i h (s,y)
  let G (i : Fin 2) := momentRateError B t m i u
  let J (i : Fin 2) := momentRateError B t m i k
  have hi {f : ℝ → ℝ} (hf : Continuous f) :
      IntervalIntegrable (fun s ↦ (B.ε * f s) ^ 2) volume 0 B.L :=
    ((hf.const_mul B.ε).pow 2).intervalIntegrable _ _
  have hpC := symplecticMoment_smooth H.toIsMovingTube ht hh
  have hdP (i : Fin 2) (s : ℝ) : deriv p s i = deriv (fun v ↦ p v i) s :=
    ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      (hpC.differentiable (by simp) s).hasDerivAt).deriv.symm
  have hsplit (i : Fin 2) (s : ℝ) : deriv p s i = F i s + G i s + J i s := by
    rw [hdP,moment_deriv_split H hm hlower hh.1 i s]
    change F i s + (∫ y in ball 0 B.R, ⟪testRate B t m i (s,y),h (B.point t s y)⟫_ℝ) = _
    have hhi {f : ℝ³ → ℂ} (hf : Continuous f) : IntegrableOn
        (fun y ↦ ⟪testRate B t m i (s,y),f (B.point t s y)⟫_ℝ) (ball 0 B.R) :=
      disc_integrable (((testRate_smooth H hm i).continuous.comp (continuous_const.prodMk continuous_id)).inner
        (hf.comp ((Regional.point_smooth Hs).continuous.comp (continuous_const.prodMk continuous_id)))).continuousOn
    have heq : (∫ y in ball 0 B.R, ⟪testRate B t m i (s,y),h (B.point t s y)⟫_ℝ) = G i s + J i s := by
      unfold G J momentRateError
      rw [← integral_add (hhi hu.1.continuous) (hhi hk.1.continuous)]
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      dsimp only
      rw [← inner_add_right]
      congr 1
      exact (sub_add_cancel _ _).symm
    rw [heq]
    ring
  have hcomp (i : Fin 2) :
      B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, (B.ε * deriv p s i) ^ 2) ≤ (C / 2) * L * (Q₀ + E + aM) := by
    let l (s : ℝ) := (B.ε * F i s) ^ 2
    let g (s : ℝ) := (B.ε * G i s) ^ 2
    let j (s : ℝ) := (B.ε * J i s) ^ 2
    have hI₀ : IntervalIntegrable l volume 0 B.L := hi (disc_continuous (longTest_continuous H hm hh.1 i))
    have hI₁ : IntervalIntegrable g volume 0 B.L := hi (momentRateError_continuous H hm i hu.1.continuous)
    have hI₂ : IntervalIntegrable j volume 0 B.L := hi (momentRateError_continuous H hm i hk.1.continuous)
    have hI₃ : IntervalIntegrable (fun s ↦ (B.ε * deriv p s i) ^ 2) volume 0 B.L :=
      hi (((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp
        (hpC.deriv' (n := ∞)).continuous))
    have hb (s : ℝ) : (B.ε * deriv p s i) ^ 2 ≤ 3 * (l s + g s + j s) := by
      rw [hsplit i s]
      dsimp only [l,g,j]
      nlinarith only [sq_nonneg (B.ε * F i s - B.ε * G i s),
        sq_nonneg (B.ε * F i s - B.ε * J i s),sq_nonneg (B.ε * G i s - B.ε * J i s)]
    have hi' := normalized_integral_bound he₀ H.scales.1.le hI₃ ((hI₀.add hI₁).add hI₂) (fun s _ ↦ hb s)
    rw [intervalIntegral.integral_add (hI₀.add hI₁) hI₂,intervalIntegral.integral_add hI₀ hI₁] at hi'
    have h₀ : B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, l s) ≤ C₁ * L * Q₀ :=
      longTest_sq_integral H hm hlower hh.1 i hd'' he₄ heL (by dsimp only [T]; positivity) (hT i)
    have h₁ : B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, g s) ≤ M * (E + Q₀) := by
      have hh := hMB H hBd hε he₄ heL helog hcore hlower i hu
      rw [hfar] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hfar' _) hM)
    have h₂ : B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, j s) ≤ C₂ * L * aM :=
      (error_lift_sq_integral H hm i hd'' he₄ heL ha hp hA hD (hD' i) htr).trans_eq (by dsimp only [C₂,aM,k,L]; ring)
    have hLg : M * (E + Q₀) ≤ M * L * (E + Q₀) := by
      exact (le_mul_of_one_le_left (mul_nonneg hM (add_nonneg hdE hdL)) hL).trans_eq (by ring)
    refine hi'.trans ?_
    dsimp only [C]
    nlinarith only [h₀,h₁.trans hLg,h₂,show 0 ≤ M * L * aM by positivity,
      show 0 ≤ C₁ * L * (E + aM) by positivity,show 0 ≤ C₂ * L * (Q₀ + E) by positivity]
  change B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, ‖B.ε • deriv p s‖ ^ 2) ≤ _
  simp_rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,PiLp.smul_apply,smul_eq_mul]
  have hi' (i : Fin 2) : IntervalIntegrable (fun s ↦ (B.ε * deriv p s i) ^ 2) volume 0 B.L :=
    hi ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).continuous.comp (hpC.deriv' (n := ∞)).continuous)
  rw [intervalIntegral.integral_add (hi' 0) (hi' 1),mul_add]
  exact (add_le_add (hcomp 0) (hcomp 1)).trans_eq (by dsimp only [L,Q₀,E,aM]; ring)

end GPFilament.SymplecticDeriv

end
