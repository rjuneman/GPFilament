/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCoefficientEnvelopes
public import GPFilament.Linear.LiftRateInverseRadius
import GPFilament.Linear.LiftStaticPaired
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftRateRemainderTangential

/-! # The paired first coefficient derivative on a test lift -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

set_option maxHeartbeats 850000 in
theorem first_rate_source_diagonal {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1/4 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ {a b : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → Continuous b →
        |sourcePairing B t (rateFirstSource B t b) (B.lift t a)| ≤
          C*B.ε*|Real.log B.ε| * √(B.coeffSq a)*√(B.coeffSq b) := by
  obtain ⟨A,hA,hAB⟩ := first_rate_pointwise hw K P d hd
  obtain ⟨D,hD,hDB⟩ := lift_diag_profiles hw K P
  obtain ⟨m,hm,hmB⟩ := Regional.lower_V_off_core hw
  let C₀ := A*D
  let C₁ := A*D*(max 1 (2*K)^3+3*m⁻¹^2)
  let C := 2*(6*Real.pi*C₀+3*Real.pi*C₁)
  have hC₀ : 0 ≤ C₀ := mul_nonneg hA hD
  have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm' hpow a b ha hp hb
  let ℓ := |Real.log B.ε|
  let ε := B.ε
  let G := rateFirstSource B t b
  let Z := B.lift t a
  let W₂ := pairedWeight 2
  let W₃ := pairedWeight 3
  let W (y : ℝ²) := 2*(C₀*ε*W₂ y+C₁*(ε*ℓ)*W₃ y)
  let D₀ := ball (0:ℝ²) B.R
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have hε := Ht.scales.2.2.2.1
  have hε₁ := he.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hd' := hBd.trans_le (hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hR : 1 ≤ B.R := by linarith [Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]
  have hC : A*D*max 1 (2*K)^3 ≤ C₁ := by unfold C₁; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC₀
  have hC' : m⁻¹^2*(3*A*D) ≤ C₁ := by
    unfold C₁
    calc
      _ = A*D*(3*m⁻¹^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ max 1 (2*K)^3)) hC₀
  have hG : Continuous (uncurry G) := coefficientSource_continuous (fun i ↦ (chartFirstRate_smooth H ht i).continuous) hb
  have hZ := (lift_contDiff_slice Ht.toIsMovingTube ht ha hp).continuous
  have hW : Continuous W := (((pairedWeight_continuous 2).const_mul _).add ((pairedWeight_continuous 3).const_mul _)).const_mul _
  have hW₀ (y : ℝ²) : 0 ≤ W y := by unfold W; positivity [pairedWeight_nonneg 2 y,pairedWeight_nonneg 3 y]
  have hPoint (s : ℝ) (y : ℝ²) (hy : y ∈ D₀) : |⟪G s y,Z (B.point t s y)⟫_ℝ| ≤ W y*(‖b s‖*‖a s‖) := by
    let p : Q := (s,y)
    let x := B.point t s y
    let r := ‖y‖
    let V := B.V x t
    let z := Z x
    let R₀ := (max 1 r)⁻¹
    obtain ⟨hz,hzP⟩ := hDB Ht hd' hε₁ hm' hp s y hy
    have hEach (i : Fin 2) : |⟪chartFirstRate B t i p,z⟫_ℝ| ≤
        (C₀*ε*W₂ y+C₁*(ε*ℓ)*W₃ y)*‖a s‖ := by
      obtain ⟨h₁,h₂,heq,hphase⟩ := hAB H ht hBd hε₁ hc hl hs hm' hpow s y hy i
      let S₁ := chartWeightedRate B t p (centeredAxialFirst B i p)
      let S₂ := chartWeightedRate B t p (centeredAxialDrift B i p)
      have hr : 0 < 1+r := by unfold r; positivity
      have hR₀ : (1+r)⁻¹ ≤ R₀ := inv_anti₀ (zero_lt_one.trans_le (le_max_left 1 r))
        (max_le (by unfold r; linarith [norm_nonneg y]) (by linarith))
      have hS₁ : |⟪S₁,z⟫_ℝ| ≤ C₀*ε*W₂ y*‖a s‖ := by
        refine (abs_real_inner_le_norm ..).trans ?_
        have h₁' : ‖S₁‖ ≤ A*ε*R₀ := by
          refine h₁.trans ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hR₀ (by positivity)
        exact (mul_le_mul h₁' hz (norm_nonneg _) (by positivity)).trans_eq (by unfold C₀ W₂ pairedWeight; ring)
      have hS₂ : |⟪S₂,z⟫_ℝ| ≤ C₁*(ε*ℓ)*W₃ y*‖a s‖ := by
        by_cases hnear : r ≤ 2*B.r₁
        · have hb := pairedWeight_core (K := K) (hnear.trans (by linarith [Ht.scales.2.2.2.2.2.2.1]))
          have hz' : ‖z‖ ≤ D*‖a s‖ := hz.trans (mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hD ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 r))).2 (le_max_left 1 r))) (norm_nonneg _))
          have h₂' : ‖S₂‖ ≤ A*(ε*ℓ) := h₂.trans (div_le_self (by positivity) (by linarith [norm_nonneg y]))
          refine (abs_real_inner_le_norm ..).trans ((mul_le_mul h₂' hz' (norm_nonneg _) (by positivity)).trans ?_)
          have h' := (le_mul_of_one_le_right hC₀ hb).trans (show _ ≤ C₁*W₃ y from
            (by ring : C₀*(max 1 (2*K)^3*W₃ y) = (A*D*max 1 (2*K)^3)*W₃ y).le.trans
              (mul_le_mul_of_nonneg_right hC (pairedWeight_nonneg 3 y)))
          calc
            _ = C₀*((ε*ℓ)*‖a s‖) := by unfold C₀; ring
            _ ≤ _ := (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq (by ring)
        · have hnear' : 2*B.r₁ ≤ r := le_of_lt (lt_of_not_ge hnear)
          have hr₁ : 1 ≤ r := by linarith [Ht.scales.2.2.2.2.2.1]
          have hr₀ := zero_lt_one.trans_le hr₁
          have hvR := (gram_scaled_radius Ht hd' (mem_ball_zero_iff.mp hy).le).2
          have hv := (remainder_outer_V hw Ht hd' hm' s (by linarith [Ht.scales.2.2.2.2.2.1]) hy).2
          have hVm : m ≤ ‖V‖ := by
            apply hmB Hs hm'
            change B.r₁ ≤ B.dist t (B.point t s y)
            rw [Regional.dist_point Hs _ (show ‖y‖ < Regional.radius B from hvR)]
            linarith [Ht.scales.2.2.2.2.2.1]
          obtain ⟨hza,hzp⟩ := hzP hnear'
          have hpa : |⟪V,S₂⟫_ℝ| ≤ (2*A)*(ε*ℓ)*r⁻¹ := by
            refine (abs_real_inner_le_norm ..).trans ((mul_le_mul hv h₂ (norm_nonneg _) (by norm_num)).trans ?_)
            have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ A*(ε*ℓ)) hr₀ (by linarith : r ≤ 1+r)
            exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by simp only [div_eq_mul_inv]; ring)
          have hpp := hphase (by linarith [Ht.scales.2.2.2.2.2.1])
          refine (abs_inner_phase_amplitude hm hVm).trans ?_
          have hsum := add_le_add (mul_le_mul hpa hza (abs_nonneg _) (by positivity))
            (mul_le_mul hpp hzp (abs_nonneg _) (by positivity))
          refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
          have hW₃ : W₃ y = r⁻¹^3 := by unfold W₃ pairedWeight; rw [max_eq_right hr₁]
          rw [hW₃]
          calc
            _ = (m⁻¹^2*(3*A*D))*((ε*ℓ)*r⁻¹^3*‖a s‖) := by simp only [div_eq_mul_inv,inv_pow]; ring
            _ ≤ _ := (mul_le_mul_of_nonneg_right hC' (by positivity)).trans_eq (by ring)
      rw [heq,inner_add_left]
      exact ((abs_add_le ..).trans (add_le_add hS₁ hS₂)).trans_eq (by ring)
    have he := coefficientSource_inner_le (u := chartFirstRate B t) (b := b) (s := s) (y := y) z
      (show 0 ≤ (C₀*ε*W₂ y+C₁*(ε*ℓ)*W₃ y)*‖a s‖ by positivity [pairedWeight_nonneg 2 y,pairedWeight_nonneg 3 y])
      (fun i ↦ by rw [real_inner_comm]; exact hEach i)
    rw [real_inner_comm]
    exact he.trans_eq (by unfold W; ring)
  have h := paired_integral_bound hε Ht.scales.1.le hb ha.continuous hG.continuousOn hZ
    (Regional.point_smooth Hs).continuous hW hW₀ hPoint
  have hI₂ : IntegrableOn W₂ D₀ := ((pairedWeight_continuous 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hI₃ : IntegrableOn W₃ D₀ := ((pairedWeight_continuous 3).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hmass₂ : (∫ y in D₀, W₂ y) ≤ 6*Real.pi*ℓ := by
    change (∫ y in ball (0:ℝ²) B.R, (max 1 ‖y‖)⁻¹^2) ≤ _
    rw [inverse_radius_mass hR]
    have hh : Real.log B.R ≤ 2*|Real.log B.ε| := projection_log_radius hε he Ht.scales.2.2.2.2.1 hd'
    exact (mul_le_mul_of_nonneg_left (show 1/2+Real.log B.R ≤ 3*ℓ by unfold ℓ; linarith only [hh,hl]) (show 0 ≤ 2*Real.pi by positivity)).trans_eq (by ring)
  have hmass : (∫ y in D₀, W y) ≤ C*ε*ℓ := by
    unfold W
    rw [integral_const_mul,integral_add (hI₂.const_mul _) (hI₃.const_mul _),integral_const_mul,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmass₂ (by positivity))
      (mul_le_mul_of_nonneg_left (inverse_radius_cube_mass hR) (by positivity))) (by norm_num)).trans_eq (by unfold C; ring)
  exact h.trans ((mul_le_mul_of_nonneg_right hmass (by positivity)).trans_eq (by unfold ε ℓ; ring))

end GPFilament.LiftRate

end
