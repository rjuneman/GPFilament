/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftTimeMass
public import GPFilament.Linear.LiftStaticPairing
public import GPFilament.Linear.LiftStaticEnvelopes
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.PairingEnvelopes

/-! # The mixed pairing with the material derivative of a lift -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftTime

open LiftStatic LiftSize TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem material_source_envelope {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ s i y, y ∈ ball (0 : ℝ²) B.R →
        ‖basisRate B t i s y‖ ≤ A * (max 1 ‖y‖)⁻¹ ∧
        (2 * B.r₁ ≤ ‖y‖ →
          let V := B.V (B.point t s y) t
          let G := Complex.I * (B.c : ℂ) * basisRate B t i s y
          |⟪Complex.I * V,G⟫_ℝ| ≤ A * B.c * ‖y‖⁻¹ ^ 2 ∧
            |⟪V,G⟫_ℝ| ≤ A * B.c * ‖y‖⁻¹)) :
    let N := 3 * max K 0 * A
    HasSourceEnvelope B t
      (fun s y ↦ (B.area t s y : ℂ) * (Complex.I * (B.c : ℂ) * materialLift B a t (B.point t s y)))
      a (N * B.c) (fun r ↦ N * staticPhase B.ε r) (fun r ↦ N * staticAmplitude B.ε r) := by
  intro N
  let G (s : ℝ) (y : ℝ²) :=
    (B.area t s y : ℂ) * (Complex.I * (B.c : ℂ) * materialLift B a t (B.point t s y))
  let Z (s : ℝ) (y : ℝ²) (i : Fin 2) := Complex.I * (B.c : ℂ) * basisRate B t i s y
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hP : ContinuousOn (staticPhase B.ε) (Icc 1 B.R) :=
    (hi.const_mul (B.ε ^ 2)).add ((hi.pow 2).const_mul B.c)
  have hQ : ContinuousOn (staticAmplitude B.ε) (Icc 1 B.R) :=
    hi.const_mul (B.ε ^ 2 + B.c)
  have harea := (LiftGeometry.area_smooth H.toIsMovingTube).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun p : ℝ × ℝ² ↦ ⟨mem_univ p,ht⟩)
  have hG : Continuous (fun p : ℝ × ℝ² ↦ G p.1 p.2) :=
    (Complex.ofRealCLM.continuous.comp harea).mul
      (continuous_const.mul ((materialLift_smooth H ha hp).continuous.comp (Regional.point_smooth Hs).continuous))
  have hs (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
      G s y = B.area t s y • (a s 0 • Z s y 0 + a s 1 • Z s y 1) := by
    unfold G Z
    rw [materialLift_sum H ha hp s hy,Fin.sum_univ_two]
    simp only [Complex.real_smul]
    ring
  refine ⟨mul_nonneg hN hc,hG.continuousOn,hP.const_mul N,hQ.const_mul N,?_,?_,?_⟩
  · intro r hr
    have hr₀ := zero_lt_one.trans_le hr.1
    unfold staticPhase staticAmplitude
    constructor <;> positivity
  · intro s y hy
    have hy' : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
      linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]))
    have hZ (i : Fin 2) : ‖Z s y i‖ ≤ B.c * A := by
      have hh := (h s i y hy').1
      have hInv : (max 1 ‖y‖)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (le_max_left _ _)
      simp only [Z,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_of_le_one_right hA hInv)) hc
    have hh (i : Fin 2) : ‖a s i • Z s y i‖ ≤ ‖a s‖ * (B.c * A) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (hZ i) (norm_nonneg _) (norm_nonneg _)
    change ‖G s y‖ ≤ _
    rw [hs s hy',norm_smul,Real.norm_eq_abs]
    have harea := (gram_area_value H s (mem_ball_zero_iff.mp hy').le).1
    exact (mul_le_mul (harea.trans (mul_le_mul_of_nonneg_left (le_max_left K 0) (by norm_num)))
      ((norm_add_le _ _).trans (add_le_add (hh 0) (hh 1))) (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [N]; ring)
  · intro s y hr hy
    have hr₀ : 0 < ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
    let V := B.V (B.point t s y) t
    have one {W : ℂ} {q : ℝ} (hq : 0 ≤ q) (hb : ∀ i, |⟪W,Z s y i⟫_ℝ| ≤ q)
        (hy' : y ∈ ball 0 B.R) :
        |⟪W,G s y⟫_ℝ| ≤ (3 * max K 0 * q) * ‖a s‖ := by
      rw [hs s hy',real_inner_smul_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,abs_mul]
      have harea := (gram_area_value H s hy).1
      have hh (i : Fin 2) : |a s i * ⟪W,Z s y i⟫_ℝ| ≤ ‖a s‖ * q := by
        rw [abs_mul]
        exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (hb i) (abs_nonneg _) (norm_nonneg _)
      exact (mul_le_mul (harea.trans (mul_le_mul_of_nonneg_left (le_max_left K 0) (by norm_num)))
        ((abs_add_le _ _).trans (add_le_add (hh 0) (hh 1))) (abs_nonneg _) (by positivity)).trans_eq
          (by ring)
    by_cases hlt : ‖y‖ < B.R
    · have hy' := mem_ball_zero_iff.mpr hlt
      have hP (i : Fin 2) := ((h s i y hy').2 hr).1
      have hQ (i : Fin 2) := ((h s i y hy').2 hr).2
      change |⟪Complex.I * V,G s y⟫_ℝ| ≤ _ ∧ |⟪V,G s y⟫_ℝ| ≤ _
      constructor
      · refine (one (W := Complex.I * V) (q := A * B.c * ‖y‖⁻¹ ^ 2) (by positivity) hP hy').trans ?_
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold staticPhase N
        change 3 * max K 0 * (A * B.c * ‖y‖⁻¹ ^ 2) ≤ 3 * max K 0 * A *
          (B.ε ^ 2 * ‖y‖⁻¹ + B.c * ‖y‖⁻¹ ^ 2)
        nlinarith only [show 0 ≤ 3 * max K 0 * A * (B.ε ^ 2 * ‖y‖⁻¹) by positivity]
      · refine (one (W := V) (q := A * B.c * ‖y‖⁻¹) (by positivity) hQ hy').trans ?_
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        unfold staticAmplitude N
        change 3 * max K 0 * (A * B.c * ‖y‖⁻¹) ≤ 3 * max K 0 * A * ((B.ε ^ 2 + B.c) * ‖y‖⁻¹)
        nlinarith only [show 0 ≤ 3 * max K 0 * A * (B.ε ^ 2 * ‖y‖⁻¹) by positivity]
    · have hr' : ‖y‖ = B.R := le_antisymm hy (le_of_not_gt hlt)
      have hd : B.dist t (B.point t s y) = B.R := by
        rw [Regional.dist_point Hs s _,hr']
        rw [Regional.radius,LiftGeometry.radius_eq]
        linarith
      have hzero : G s y = 0 := by simp [G,materialLift_zero H hp hd.ge]
      change |⟪Complex.I * V,G s y⟫_ℝ| ≤ _ ∧ |⟪V,G s y⟫_ℝ| ≤ _
      rw [hzero,inner_zero_right,inner_zero_right,abs_zero]
      constructor <;> simp only [staticPhase,staticAmplitude] <;> positivity

theorem material_pairing_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {u : ℝ³ → ℂ} (hu : Continuous u) :
    B.c * (∫ x, ⟪Complex.I * materialLift B a t x,u x⟫_ℝ) =
      sourcePairing B t
        (fun s y ↦ (B.area t s y : ℂ) * (Complex.I * (B.c : ℂ) * materialLift B a t (B.point t s y))) u := by
  rw [← integral_const_mul]
  have hZ := (materialLift_smooth H ha hp).continuous
  rw [tube_integral H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2
    (f := fun x ↦ B.c * ⟪Complex.I * materialLift B a t x,u x⟫_ℝ)
    (((continuous_const.mul hZ).inner hu).const_mul B.c)
    (fun x hx ↦ by simp [materialLift_zero H hp hx])]
  unfold sourcePairing
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  dsimp only
  rw [show (B.area t s y : ℂ) * (Complex.I * (B.c : ℂ) * materialLift B a t (B.point t s y)) =
    B.area t s y • (B.c • (Complex.I * materialLift B a t (B.point t s y))) by
      simp only [Complex.real_smul]; ring,real_inner_smul_left,real_inner_smul_left]

end GPFilament.LiftTime

end
