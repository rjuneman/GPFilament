/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateFirstDiagonal
public import GPFilament.Linear.LiftRateCoefficientBudget
import GPFilament.Linear.LiftRateRemainderTangential
import GPFilament.Linear.LiftTube

/-! # The mixed and diagonal estimates of the basis rate in the chart -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem commutator_paths_differentiable {B : FilamentData} {t s C D : ℝ} {y : ℝ²}
    (h₁ : ∀ i : Fin 2, TimeBound (Icc 0 B.T) t (centeredWeightedBasis B i (s,y)) (C*B.c/(1+‖y‖)) ∧
      TimeBound (Icc 0 B.T) t (centeredAxialFirst B i (s,y)) (C*B.ε/(1+‖y‖)) ∧
      TimeBound (Icc 0 B.T) t (centeredAxialSecond B i (s,y)) (C*B.ε/(1+‖y‖)))
    (h₂ : ∀ i : Fin 2, TimeBound (Icc 0 B.T) t (centeredAxialDrift B i (s,y)) D) :
    ∀ i j, DifferentiableWithinAt ℝ (commutatorPaths B i (s,y) j) (Icc 0 B.T) t := by
  intro i j
  fin_cases j
  · exact ((h₁ i).1.rate.choose_spec.1).differentiableWithinAt
  · exact ((h₁ i).2.1.rate.choose_spec.1).differentiableWithinAt
  · exact ((h₂ i).rate.choose_spec.1).differentiableWithinAt
  · exact ((h₁ i).2.2.rate.choose_spec.1).differentiableWithinAt

set_option maxHeartbeats 850000 in
theorem basis_source_pointwise {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ {a : ℝ → ℝ²}, Continuous a → ∀ s y, ‖y‖ ≤ B.R →
        ‖rateBasisSource B t a s y‖ ≤ (C*B.c)*(max 1 ‖y‖)⁻¹*‖a s‖ := by
  obtain ⟨A,hA,hAB⟩ := centered_weighted_time_bounds hw K P d hd
  obtain ⟨F,hF,hFB⟩ := centered_axial_drift_bounds hw K P d hd
  let k := max 0 K
  let C := 2*(1+3*k/2)*A
  have hk₀ : 0 ≤ k := le_max_left _ _
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow a ha s y hy
  have Ht := H t ht
  have hK := zero_le_one.trans (gram_background_K Ht)
  have hk : k = K := max_eq_right hK
  have hc' : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hG := coefficientSource_continuous (fun i ↦ (chartRateSource_smooth H ht (a := fun _ ↦ e i) contDiff_const (fun _ ↦ rfl)).continuous) ha
  have hG₀ : Continuous (fun z ↦ ‖rateBasisSource B t a s z‖) := (hG.comp (continuous_const.prodMk continuous_id)).norm
  have hW : Continuous (fun z : ℝ² ↦ (C*B.c)*(max 1 ‖z‖)⁻¹*‖a s‖) :=
    (((continuous_const.max continuous_norm).inv₀ (fun _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne')).const_mul _).mul_const _
  refine continuous_le_closedBall (LiftGeometry.radius_pos Ht.toIsMovingTube) hG₀ hW ?_ y (mem_closedBall_zero_iff.mpr hy)
  intro z hz
  have hb (i : Fin 2) := hAB H ht hBd he hc hl hs hm hpow s z hz i
  have hf (i : Fin 2) := (hFB H ht hBd he hc hl hs hm hpow s z hz i).1
  have hd := commutator_paths_differentiable hb hf
  have h (i : Fin 2) : ‖chartRateSource B t (fun _ ↦ e i) (s,z)‖ ≤ (1+3*K/2)*(A*B.c/(1+‖z‖)) := by
    rw [chartRateSource_const_eq hw H ht hm s hz i hd]
    exact chartWeightedRate_bound Ht (s,z) (hb i).1
  refine (coefficientSource_norm_le (by positivity) h).trans ?_
  have hi : (1+‖z‖)⁻¹ ≤ (max 1 ‖z‖)⁻¹ := inv_anti₀ (zero_lt_one.trans_le (le_max_left 1 ‖z‖))
    (max_le (by linarith [norm_nonneg z]) (by linarith))
  rw [← hk]
  calc
    _ = (C*B.c*‖a s‖)*(1+‖z‖)⁻¹ := by unfold C; simp only [div_eq_mul_inv]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hi (by unfold C; positivity)).trans_eq (by ring)

/-- The upper bound for the background field on the closed exterior part of the tube. -/
theorem upper_V_closed_tube {w K P B μ t} (hw : IsVortexProfile w) (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (hm : B.ε^(3/4:ℝ) ≤ 1/2) (s : ℝ) (y : ℝ²)
    (hr : 2*B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) : ‖B.V (B.point t s y) t‖ ≤ 2 := by
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hr' : B.r₁ ≤ ‖y‖ := by linarith [H.scales.2.2.2.2.2.1]
  have hR := (gram_scaled_radius H hd hy).2
  have h := Regional.modulus_bounds Hs hw hm s hR hr'
  rw [← Regional.norm_V_point Hs s hR] at h
  have hh := hw.lt_one (zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr'))
  linarith only [hh,h.2]

end GPFilament.LiftRate

end
