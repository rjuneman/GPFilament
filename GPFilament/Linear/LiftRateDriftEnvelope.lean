/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeightedDerivative
public import GPFilament.Linear.LiftRateDriftProjectionBound
import GPFilament.Linear.LiftStaticTimeJet
import GPFilament.Linear.LiftGramExterior

/-! # Phase and amplitude bounds for the differentiated axial drift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem centered_velocity_factor_time_bound {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    let p : Q := (s,y)
    let k := max 0 K
    let M := 9*k*(1+k^2+k^4)
    TimeBound (Icc 0 B.T) t (fun r ↦ (B.c*StaticLift.liftCutoff B p)*⟪B.Y (B.point r s y) r,B.tangent r s⟫_ℝ)
      (M*(B.ε*|Real.log B.ε|)) := by
  intro p k M
  have Ht := H t ht
  have he := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hV : TimeBound (Icc 0 B.T) t (fun r ↦ ⟪B.Y (B.point r s y) r,B.tangent r s⟫_ℝ) (M/B.ε) := by
    unfold M
    rw [hk,mul_comm (9*K),mul_div_assoc]
    exact (velocity_frame_time_bound H ht hd s hy).1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hM : 0 ≤ M := by dsimp only [M,k]; positivity
  have h := hV.const_smul (B.c*StaticLift.liftCutoff B p)
  refine h.mono ?_
  rw [abs_mul,abs_of_nonneg hc]
  have hχ := gram_cutoff_abs_le B y
  calc
    _ ≤ B.c*(M/B.ε) := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hc hχ) (by positivity)
    _ = _ := by unfold FilamentData.c; field_simp [he.ne']

set_option maxHeartbeats 850000 in
theorem centered_axial_drift_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2, let p : Q := (s,y)
        TimeBound (Icc 0 B.T) t (centeredAxialDrift B i p) (C*(B.ε*|Real.log B.ε|)/(1+‖y‖)) ∧
          (B.r₁ ≤ ‖y‖ → TimeBound (Icc 0 B.T) t
            (fun r ↦ ⟪Complex.I*centeredField B p p t,centeredAxialDrift B i p r⟫_ℝ)
            (C*(B.ε*|Real.log B.ε|)/‖y‖^2)) := by
  obtain ⟨A,hA,hAB⟩ := centered_directions_time_bounds hw K P d hd
  obtain ⟨D,hD,hDB⟩ := centered_exterior_normal_projection hw K P d hd
  let k := max 0 K
  let M := 9*k*(1+k^2+k^4)
  let C := 2*M*(A+D)
  have hM : 0 ≤ M := by dsimp only [M,k]; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i p
  let S := Icc 0 B.T
  let f (r : ℝ) := centeredField B p p r
  let n (r : ℝ) := along (vertical (e i)) (centeredField B p · r) p
  let h (r : ℝ) := (B.c*StaticLift.liftCutoff B p)*⟪B.Y (B.point r s y) r,B.tangent r s⟫_ℝ
  have Ht := H t ht
  have hε := Ht.scales.2.2.2.1
  have hd' := hBd.trans_le (hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hh : TimeBound S t h (M*(B.ε*|Real.log B.ε|)) := centered_velocity_factor_time_bound H ht hd' s hy
  have hn : TimeBound S t n (A/(1+‖y‖)) := (hAB H ht hBd he hc hl hs hm hpow s y hy).2.2 i
  have hEq (r : ℝ) : centeredAxialDrift B i p r = Complex.I*(h r • n r) := by
    unfold centeredAxialDrift centeredTranslation h n
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring
  refine ⟨?_,?_⟩
  · have h := ((hh.smul hn).const_mul Complex.I).congr ht (fun r _ ↦ hEq r)
    refine h.mono ?_
    rw [Complex.norm_I,one_mul]
    calc
      _ = 2*M*A*(B.ε*|Real.log B.ε|)/(1+‖y‖) := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD) (by positivity)) (by positivity)) (by positivity)
  · intro hr
    have hp := hDB H ht hBd he hc hl hs hm hpow s y hr hy i
    have heq (r : ℝ) (_hr : r ∈ S) : ⟪Complex.I*f t,centeredAxialDrift B i p r⟫_ℝ = h r*⟪f t,n r⟫_ℝ := by
      rw [hEq]
      simp only [Moving.real_inner_complex,Complex.real_smul,Complex.mul_re,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      ring
    refine ((hh.mul hp).congr ht heq).mono ?_
    calc
      _ = 2*M*D*(B.ε*|Real.log B.ε|)/‖y‖^2 := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity)) (by positivity)) (sq_nonneg _)

end GPFilament.LiftRate

end
