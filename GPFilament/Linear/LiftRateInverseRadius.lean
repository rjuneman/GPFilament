/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticLiftBounds
public import GPFilament.Linear.LiftStaticDiagonalIntegral
public import GPFilament.Linear.LiftRateBudget
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftSmooth
import GPFilament.Linear.LiftStaticPaired
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.TubePairingDisc

/-! # Pairings of an inverse-radius source on the lift tube -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Projections TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The diagonal pairing of an inverse-radius source costs one radial logarithm. -/
theorem inverse_radius_source_diagonal {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1/4 →
      B.ε^(3/4:ℝ) ≤ 1/2 → 1 ≤ |Real.log B.ε| →
      ∀ {G : ℝ → ℝ² → ℂ} {a b : ℝ → ℝ²} {M : ℝ},
        ContinuousOn (uncurry G) (univ ×ˢ closedBall 0 B.R) →
        Continuous b → ContDiff ℝ ∞ a → Periodic a B.L → 0 ≤ M →
        (∀ s y, y ∈ ball 0 B.R → ‖G s y‖ ≤ M*(max 1 ‖y‖)⁻¹*‖b s‖) →
        |sourcePairing B t G (B.lift t a)| ≤
          C*M*|Real.log B.ε| * √(B.coeffSq b)*√(B.coeffSq a) := by
  obtain ⟨A,hA,hLift⟩ := lift_diag_profiles hw K P
  refine ⟨6*Real.pi*A,by positivity,?_⟩
  intro B μ t H hd he hm hlog G a b M hG hb ha hp hM hsource
  let W (y : ℝ²) := (A*M)*pairedWeight 2 y
  have hwc := (pairedWeight_continuous 2).const_mul (A*M)
  have hwn (y : ℝ²) : 0 ≤ W y := mul_nonneg (mul_nonneg hA hM) (pairedWeight_nonneg _ _)
  have hL := H.scales.1.le
  have hε := H.scales.2.2.2.1
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hpoint := (Regional.point_smooth H.toIsRateBackground.toIsStaticBackground).continuous
  have hZ := (lift_contDiff_slice H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2 ha hp).continuous
  have hpair := paired_integral_bound hε hL hb ha.continuous hG hZ hpoint (W := W) hwc hwn (fun s y hy ↦ by
    have hl := (hLift H hd (he.trans (by norm_num)) hm hp s y hy).1
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hsource s y hy) hl (norm_nonneg _) (by positivity)).trans_eq ?_)
    unfold W pairedWeight
    ring)
  have hmass : (∫ y in ball (0:ℝ²) B.R, W y) ≤ (A*M)*(6*Real.pi*|Real.log B.ε|) := by
    unfold W
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hM)
    change (∫ y in ball (0:ℝ²) B.R, (max 1 ‖y‖)⁻¹ ^ 2) ≤ _
    rw [inverse_radius_mass hR]
    have hl : Real.log B.R ≤ 2*|Real.log B.ε| := projection_log_radius hε he H.scales.2.2.2.2.1 hd
    exact (mul_le_mul_of_nonneg_left (show 1/2+Real.log B.R ≤ 3*|Real.log B.ε| by linarith)
      (show 0 ≤ 2*Real.pi by positivity)).trans_eq (by ring)
  exact hpair.trans ((mul_le_mul_of_nonneg_right hmass (by positivity)).trans_eq (by ring))

/-- The mixed pairing of a source with inverse-radius decay. -/
theorem inverse_radius_source_mixed {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B t},
      IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → ∀ {G : ℝ → ℝ² → ℂ} {b : ℝ → ℝ²} {M : ℝ},
        ContinuousOn (uncurry G) (univ ×ˢ closedBall 0 B.R) → Continuous b → 0 ≤ M →
        (∀ s y, ‖y‖ ≤ B.R → ‖G s y‖ ≤ M*(max 1 ‖y‖)⁻¹*‖b s‖) →
        (∀ s y, 2*B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R → ‖B.V (B.point t s y) t‖ ≤ 2) →
        |sourcePairing B t G u| ≤ C*(M/B.ε)*√(B.coeffSq b)*
          √(B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨d₀,hd₀,hS⟩ := sourcePairing_bound hw K
  obtain ⟨Q,hQ⟩ := pairing_envelopes
  have hQ₀ : 0 ≤ Q := by
    have h := (hQ (R := 1) le_rfl).1
    have hz := phaseSize_nonneg (R := 1) le_rfl (p := fun r ↦ r⁻¹)
      (fun r hr ↦ inv_nonneg.mpr (zero_le_one.trans hr.1))
    simpa only [mul_one] using hz.trans h
  refine ⟨d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨A,hA,e,he,hAB⟩ := hS d hd
  refine ⟨A*(1+8*(1+Q)),by positivity,e,he,?_⟩
  intro B t H hBd hε hd₁ he₁ u hu G b M hG hb hM hsource hV
  have he₀ := H.scales.2.2.2.1
  have hr₀ := H.scales.2.2.2.2.2.1
  have hR : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.2.2.1]
  let p (r : ℝ) := 2*M*r⁻¹
  have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hp := hi.const_mul (2*M)
  have hinv (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_le_one.trans hr.1)
  have hEnv : HasSourceEnvelope B t G b M p p := by
    refine ⟨hM,hG,hp,hp,fun r hr ↦ ⟨mul_nonneg (by positivity) (hinv r hr),mul_nonneg (by positivity) (hinv r hr)⟩,?_,?_⟩
    · intro s y hy
      have hyR : ‖y‖ ≤ B.R := by linarith [H.scales.2.2.2.2.2.2.2.1]
      have h := inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖)) |>.2 (le_max_left 1 ‖y‖)
      exact (hsource s y hyR).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM h) (norm_nonneg _))
    · intro s y hy hyR
      have hr : 1 ≤ ‖y‖ := by linarith
      have h := hsource s y hyR
      rw [max_eq_right hr] at h
      have hproj (z : ℂ) (hz : ‖z‖ ≤ 2) : |⟪z,G s y⟫_ℝ| ≤ p ‖y‖*‖b s‖ := by
        exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hz h (norm_nonneg _) (by norm_num)).trans_eq (by unfold p; ring))
      exact ⟨hproj _ (by simpa only [norm_mul,Complex.norm_I,one_mul] using hV s y hy hyR),hproj _ (hV s y hy hyR)⟩
  obtain ⟨hP,hA'⟩ := (pairing_size_calculus hR hi hi hinv hinv).2.1 (2*M) (by positivity)
  change phaseSize B.R p = _ at hP
  change amplitudeSize B.R p = _ at hA'
  have hq := hQ hR
  have hRε : B.R ≤ 4/B.ε := by
    unfold FilamentData.R
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hlogε : √|Real.log B.ε| ≤ B.ε⁻¹ := by
    have hεinv := (one_le_inv₀ he₀).2 he₁
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr he₀)
    rw [Real.log_inv,← abs_of_nonpos (Real.log_nonpos he₀.le he₁)] at h
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity,by nlinarith only [h,hεinv,sq_nonneg (B.ε⁻¹-1)]⟩
  have hlogR : √(Real.log B.R) ≤ B.R := by
    have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hR)
    exact (Real.sqrt_le_iff).2 ⟨zero_le_one.trans hR,by nlinarith only [h,hR,sq_nonneg (B.R-1)]⟩
  have hSize : M*√|Real.log B.ε| + amplitudeSize B.R p + phaseSize B.R p ≤ (1+8*(1+Q))*(M/B.ε) := by
    rw [hA',hP]
    have hC := mul_le_mul_of_nonneg_left hlogε hM
    have hD := mul_le_mul_of_nonneg_left ((hq.2.2.2.1).trans hlogR) (show 0 ≤ 2*M by positivity)
    have hE := mul_le_mul_of_nonneg_left hq.1 (show 0 ≤ 2*M by positivity)
    have hF := mul_le_mul_of_nonneg_left hRε (show 0 ≤ 2*M*(1+Q) by positivity)
    simp only [div_eq_mul_inv] at hF ⊢
    nlinarith only [hC,hD,hE,hF]
  have h := hAB H hBd hε hu hb hEnv
  calc
    _ ≤ _ := h
    _ ≤ A*√(B.coeffSq b)*((1+8*(1+Q))*(M/B.ε))*√(B.transverseEnergy t w u+B.farForm t u) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSize (by positivity)) (by positivity)
    _ = _ := by ring

end GPFilament.LiftRate

end
