/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticEnvelopes
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.ProjectionsSizes

/-! # The envelope for the drift times the differentiated coefficient -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftStatic

open Projections LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The uniformly decaying part of the unadjusted translation is its amplitude. -/
theorem projectionPhase_le_inverse_square (P : ℕ) {ε r : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    (hr : 1 ≤ r) (hεr : ε * r ≤ 4) :
    projectionPhase ε P r ≤ (5 + 4 * (P.factorial : ℝ) * Real.exp 1) * r⁻¹ ^ 2 := by
  have hr₀ := zero_lt_one.trans_le hr
  have h₀ : 0 ≤ r⁻¹ := inv_nonneg.mpr hr₀.le
  have hi : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).2 hr
  have h₁ : r⁻¹ ^ 3 ≤ r⁻¹ ^ 2 := by
    simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hi (sq_nonneg r⁻¹)
  have h₂ := mul_le_mul_of_nonneg_right (modulus_log_le P hε.le hr hεr) (sq_nonneg r⁻¹)
  have hεpow := Real.rpow_le_self_of_le_one hε.le he (by norm_num : (1 : ℝ) ≤ 15 / 8)
  have h₃ : ε ^ (15 / 8 : ℝ) * r⁻¹ ≤ 4 * r⁻¹ ^ 2 := by
    have hh := (mul_le_mul_of_nonneg_right hεpow hr₀.le).trans hεr
    have hg := mul_le_mul_of_nonneg_right hh (sq_nonneg r⁻¹)
    convert hg using 1
    field_simp [hr₀.ne']
  unfold projectionPhase
  nlinarith only [h₁,h₂,h₃]

theorem drift_source_envelope {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      ∀ {a : ℝ → ℝ²} {b : ℝ → ℝ² → ℝ}, Continuous a →
        ContinuousOn (uncurry b) (univ ×ˢ closedBall 0 B.R) →
        (∀ s y, ‖y‖ ≤ 2 * B.r₁ → |b s y| ≤ D * B.ε) →
        (∀ s y, 2 * B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R → |b s y| ≤ D * (B.ε + B.c * ‖y‖)) →
        HasSourceEnvelope B t (fun s y ↦ (b s y : ℂ) * projectionSource B t a s y) a
          (C * B.ε) (fun r ↦ C * derivativePhase B.ε P r)
          (fun r ↦ C * derivativeAmplitude B.ε r) := by
  obtain ⟨A,hA,hsrc⟩ := projectionSource_bounds hw K P
  let J := 5 + 4 * (P.factorial : ℝ) * Real.exp 1
  let C := D * A * J
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [show 0 ≤ 4 * (P.factorial : ℝ) * Real.exp 1 by positivity]
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg hD hA) (zero_le_one.trans hJ)
  have hCA : D * A ≤ C := le_mul_of_one_le_right (mul_nonneg hD hA) hJ
  refine ⟨C,hC,?_⟩
  intro B μ t H hd he hm a b ha hb hcore hext
  have hε := H.scales.2.2.2.1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) := continuousOn_id.inv₀
    (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hp := projectionPhase_continuousOn B.ε P (R := B.R)
  have ht := H.scales.2.2.2.2.2.2.2.2
  obtain ⟨hsrc₀,hsrc₁⟩ := hsrc H hd he hm a
  refine ⟨mul_nonneg hC hε.le,?_,?_,?_,?_,?_,?_⟩
  · exact (Complex.continuous_ofReal.comp_continuousOn hb).mul
      (projectionSource_continuous H.toIsMovingTube ht ha).continuousOn
  · exact ((hp.const_mul B.ε).add (hi.const_mul B.c)).const_mul C
  · exact ((hi.const_mul B.ε).add continuousOn_const).const_mul C
  · intro r hr
    have hi₀ := inv_nonneg.mpr (zero_le_one.trans hr.1)
    have hp₀ := projectionPhase_nonneg hε.le P hr.1
    exact ⟨mul_nonneg hC (add_nonneg (mul_nonneg hε.le hp₀) (mul_nonneg hc hi₀)),
      mul_nonneg hC (add_nonneg (mul_nonneg hε.le hi₀) hc)⟩
  · intro s y hy
    rw [norm_mul,Complex.norm_real]
    calc
      _ ≤ (D * B.ε) * (A * ‖a s‖) :=
        mul_le_mul (hcore s y hy) (hsrc₀ s y hy) (norm_nonneg _) (mul_nonneg hD hε.le)
      _ = (D * A) * (B.ε * ‖a s‖) := by ring
      _ ≤ C * (B.ε * ‖a s‖) :=
        mul_le_mul_of_nonneg_right hCA (mul_nonneg hε.le (norm_nonneg _))
      _ = _ := by ring
  · intro s y hr hR
    let r := ‖y‖
    have hr₁ : 1 ≤ r := by linarith [H.scales.2.2.2.2.2.1]
    have hrp := zero_lt_one.trans_le hr₁
    have hεr : B.ε * r ≤ 4 := by
      refine (mul_le_mul_of_nonneg_left hR hε.le).trans ?_
      unfold FilamentData.R
      rw [mul_div_cancel₀ _ hε.ne']
      linarith only [hd]
    have hp₁ : projectionPhase B.ε P r ≤ J * r⁻¹ ^ 2 :=
      projectionPhase_le_inverse_square P hε he hr₁ hεr
    have hp₀ := projectionPhase_nonneg hε.le P hr₁
    have hB := hext s y hr hR
    have hE : 0 ≤ D * (B.ε + B.c * r) := by positivity
    have hrad : r * projectionPhase B.ε P r ≤ J * r⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hp₁ hrp.le).trans_eq ?_
      field_simp [hrp.ne']
    have hv (z : ℂ) : |⟪z,(b s y : ℂ) * projectionSource B t a s y⟫_ℝ| =
        |b s y| * |⟪z,projectionSource B t a s y⟫_ℝ| := by
      rw [← Complex.real_smul,real_inner_smul_right,abs_mul]
    rw [hv,hv]
    constructor
    · refine (mul_le_mul hB (hsrc₁ s y hr hR).1 (abs_nonneg _) hE).trans ?_
      change _ ≤ C * (B.ε * projectionPhase B.ε P r + B.c * r⁻¹) * ‖a s‖
      have hh := mul_le_mul_of_nonneg_left hrad hc
      have hb₁ := mul_le_mul_of_nonneg_right hCA (show 0 ≤ B.ε * projectionPhase B.ε P r * ‖a s‖ by positivity)
      have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ D * A * ‖a s‖ by positivity)
      dsimp only [C] at hh' ⊢
      nlinarith only [hh',hb₁]
    · refine (mul_le_mul hB (hsrc₁ s y hr hR).2 (abs_nonneg _) hE).trans ?_
      change _ ≤ C * (B.ε * r⁻¹ + B.c) * ‖a s‖
      calc
        _ = (D * A) * (B.ε * r⁻¹ + B.c) * ‖a s‖ := by
          change (D * (B.ε + B.c * r)) * (A * r⁻¹ * ‖a s‖) = _
          field_simp [hrp.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCA (by positivity)) (norm_nonneg _)

end GPFilament.LiftStatic

end
