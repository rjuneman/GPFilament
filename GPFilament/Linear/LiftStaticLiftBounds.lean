/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticDrift
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.MovingCalculus
import GPFilament.Linear.RegionalGeometry

/-! # Phase and amplitude bounds for a test lift in the diagonal estimate -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftStatic

open LiftSize Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem projectionSource_eq_lift {K B t} (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : Periodic a B.L) (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) :
    projectionSource B t a s y = (B.area t s y : ℂ) * (Complex.I * B.lift t a (B.point t s y)) := by
  unfold projectionSource
  rw [((lift_tube H ht ha).1 s y hy).2,Fin.sum_univ_two,Fin.sum_univ_two]
  push_cast
  ring

theorem lift_diag_profiles {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      ∀ {a : ℝ → ℝ²}, Periodic a B.L → ∀ s y, y ∈ ball (0 : ℝ²) B.R →
        ‖B.lift t a (B.point t s y)‖ ≤ C * (max 1 ‖y‖)⁻¹ * ‖a s‖ ∧
        (2 * B.r₁ ≤ ‖y‖ →
          |⟪B.V (B.point t s y) t,B.lift t a (B.point t s y)⟫_ℝ| ≤ C * ‖y‖⁻¹ ^ 2 * ‖a s‖ ∧
          |⟪Complex.I * B.V (B.point t s y) t,B.lift t a (B.point t s y)⟫_ℝ| ≤ C * ‖y‖⁻¹ * ‖a s‖) := by
  obtain ⟨A,hA,hT⟩ := lift_translation_le hw K P
  obtain ⟨D,hD,hP⟩ := projectionSource_bounds hw K P
  let J := 5 + 4 * (P.factorial : ℝ) * Real.exp 1
  let C := 2 * A + 2 * max K 0 * D * J
  have hJ : 1 ≤ J := by dsimp only [J]; linarith [show 0 ≤ 4 * (P.factorial : ℝ) * Real.exp 1 by positivity]
  refine ⟨C,by dsimp only [C,J]; positivity,?_⟩
  intro B μ t H hd he hm a ha s y hy
  let x := B.point t s y
  let z := B.lift t a x
  let V := B.V x t
  let j := B.area t s y
  let r := ‖y‖
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he' := H.scales.2.2.2.1
  have h1 : ‖z‖ ≤ 2 * A * (max 1 r)⁻¹ * ‖a s‖ := by
    unfold z x
    rw [((lift_tube H.toIsMovingTube ht ha).1 s y hy).2,Fin.sum_univ_two]
    have hb (i : Fin 2) : ‖(a s i : ℂ) * B.translation t i s y‖ ≤
        ‖a s‖ * (A * (max 1 r)⁻¹) := by
      rw [norm_mul,Complex.norm_real]
      exact mul_le_mul (EuclideanSpace.abs_apply_le_norm (a s) i)
        (hT H hd he s i y hy) (norm_nonneg _) (norm_nonneg _)
    exact ((norm_add_le _ _).trans (add_le_add (hb 0) (hb 1))).trans_eq (by ring)
  refine ⟨h1.trans ?_,?_⟩
  · have hC : 2 * A ≤ C := le_add_of_nonneg_right (by dsimp only [J]; positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (by positivity)) (norm_nonneg _)
  · intro hr
    have hr₁ : 1 ≤ r := by linarith [H.scales.2.2.2.2.2.1]
    have hr₀ := zero_lt_one.trans_le hr₁
    have hj₀ : (2 * K)⁻¹ ≤ j := by
      have hh := Exterior.tubeFactor_bounds H.tube s ((mem_ball_zero_iff.mp hy).le.trans
        (by rw [LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
      change (2 * K)⁻¹ ≤ speed B.γ t * _
      calc
        _ = K⁻¹ * (1 / 2) := by field_simp [hK.ne']
        _ ≤ _ := mul_le_mul H.speed_mem.1 hh.1 (by norm_num) (gram_speed_pos H).le
    have hj : 0 ≤ j := (inv_nonneg.mpr (by positivity : 0 ≤ 2 * K)).trans hj₀
    have hc : 2 * K * j ≥ 1 := by
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < 2 * K)).1 hj₀
    have hproj := (hP H hd he hm a).2 s y hr (mem_ball_zero_iff.mp hy).le
    rw [projectionSource_eq_lift H.toIsMovingTube ht ha s hy] at hproj
    change |⟪Complex.I * V,(j : ℂ) * (Complex.I * z)⟫_ℝ| ≤ _ ∧
      |⟪V,(j : ℂ) * (Complex.I * z)⟫_ℝ| ≤ _ at hproj
    have hv (u z : ℂ) : ⟪Complex.I * u,Complex.I * z⟫_ℝ = ⟪u,z⟫_ℝ := by
      simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
      ring
    have hv' (u z : ℂ) : ⟪u,Complex.I * z⟫_ℝ = -⟪Complex.I * u,z⟫_ℝ := by
      simp only [Moving.real_inner_complex,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
      ring
    simp only [← Complex.real_smul,real_inner_smul_right,abs_mul,abs_of_nonneg hj,hv,hv',abs_neg] at hproj
    have hεr : B.ε * r ≤ 4 :=
      (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).1
    have hpr : projectionPhase B.ε P r ≤ J * r⁻¹ ^ 2 :=
      projectionPhase_le_inverse_square P he' he hr₁ hεr
    have hCr : 2 * K * D * J ≤ C := by
      unfold C; rw [max_eq_left hK.le]
      exact le_add_of_nonneg_left (by positivity)
    have hCp : 2 * K * D ≤ C :=
      (le_mul_of_one_le_right (by positivity) hJ).trans hCr
    have hrel {u m : ℝ} (hu : 0 ≤ u) (hh : j * u ≤ m) : u ≤ 2 * K * m := by
      calc
        _ ≤ (2 * K * j) * u := le_mul_of_one_le_left hu hc
        _ = (2 * K) * (j * u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    constructor
    · change |⟪V,z⟫_ℝ| ≤ C * r⁻¹ ^ 2 * ‖a s‖
      refine (hrel (abs_nonneg _) hproj.1).trans ?_
      calc
        _ ≤ (2 * K) * (D * (J * r⁻¹ ^ 2) * ‖a s‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr hD) (norm_nonneg _))
            (by positivity)
        _ = (2 * K * D * J) * r⁻¹ ^ 2 * ‖a s‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCr (sq_nonneg _)) (norm_nonneg _)
    · change |⟪Complex.I * V,z⟫_ℝ| ≤ C * r⁻¹ * ‖a s‖
      exact (hrel (abs_nonneg _) hproj.2).trans
        ((by ring : (2 * K) * (D * r⁻¹ * ‖a s‖) = (2 * K * D) * r⁻¹ * ‖a s‖).le.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp (inv_nonneg.mpr hr₀.le)) (norm_nonneg _)))

end GPFilament.LiftStatic

end
