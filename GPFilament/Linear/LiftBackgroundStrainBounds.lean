/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundStrain
public import GPFilament.Linear.LiftBackgroundDrift
import GPFilament.Linear.PhaseFormJets

/-! # The strain error off the axis and its contraction with the phase slope -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem strain_error {B : FilamentData} {K t s : ℝ} (h : IsMovingTube K B)
    (hg : IsGaugeBackground K B t) (ht : t ∈ Icc 0 B.T) (y : ℝ²) (u v : ℝ³) :
    let A := fderiv ℝ (B.Y · t) (B.point t s y)
    let A₀ := fderiv ℝ (B.Y · t) (B.point t s 0)
    let T := B.tangent t s
    |strainBilinear A u v - ⟪u,T⟫_ℝ * ⟪v,T⟫_ℝ * strainBilinear A₀ T T| ≤
      (2*K*B.ε*‖y‖) * ‖u‖ * ‖v‖ := by
  intro A A₀ T
  have he := h.positive.2.2.1
  have hK := (norm_nonneg _).trans (velocity_low hg he (B.point t s y)).2.1
  have hEq : strainBilinear A₀ u v = _ := strain_axis h hg ht u v
  have hP : B.point t s 0 = B.curve t s := by simp [FilamentData.point,tubePoint]
  have hA := velocity_diff_bound hg ht he (B.point t s y) (B.point t s 0)
  rw [hP,show ‖B.point t s y - B.curve t s‖ = ‖y‖ from
    Exterior.norm_tubePoint_sub (h.tubes t ht).framed s y] at hA
  rw [← hP] at hA
  change ‖A-A₀‖ ≤ _ at hA
  have hDiff : strainBilinear A u v - strainBilinear A₀ u v = strainBilinear (A-A₀) u v := by
    change ⟪A u,v⟫_ℝ + ⟪A v,u⟫_ℝ - (⟪A₀ u,v⟫_ℝ + ⟪A₀ v,u⟫_ℝ) =
      ⟪A u-A₀ u,v⟫_ℝ + ⟪A v-A₀ v,u⟫_ℝ
    rw [inner_sub_left,inner_sub_left]
    ring
  rw [← hEq,hDiff,strainBilinear]
  have H (p q : ℝ³) : |⟪(A-A₀) p,q⟫_ℝ| ≤ K*B.ε*‖y‖*‖p‖*‖q‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((A-A₀).le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _))
  exact ((abs_add_le ..).trans (add_le_add (H u v) (H v u))).trans_eq (by ring)

theorem core_strain_bound {B : FilamentData} {K t s : ℝ} (h : IsMovingTube K B)
    (hg : IsGaugeBackground K B t) (ht : t ∈ Icc 0 B.T) (y : ℝ²) (u : ℝ³) :
    |⟪fderiv ℝ (B.Y · t) (B.point t s y) u,u⟫_ℝ| ≤
       K * ⟪u,B.tangent t s⟫_ℝ ^ 2 + K*B.ε*‖y‖*‖u‖^2 := by
  let T := B.tangent t s
  let A := fderiv ℝ (B.Y · t) (B.point t s y)
  let A₀ := fderiv ℝ (B.Y · t) (B.point t s 0)
  have he := h.positive.2.2.1
  have hErr := strain_error (s := s) h hg ht y u u
  change |strainBilinear A u u - ⟪u,T⟫_ℝ * ⟪u,T⟫_ℝ * strainBilinear A₀ T T| ≤ _ at hErr
  simp only [strainBilinear,← two_mul] at hErr
  have hE : |⟪A u,u⟫_ℝ - ⟪u,T⟫_ℝ ^ 2 * ⟪A₀ T,T⟫_ℝ| ≤ K*B.ε*‖y‖*‖u‖^2 := by
    have H := hErr
    rw [show 2 * ⟪A u,u⟫_ℝ - ⟪u,T⟫_ℝ * ⟪u,T⟫_ℝ * (2 * ⟪A₀ T,T⟫_ℝ) =
      2 * (⟪A u,u⟫_ℝ - ⟪u,T⟫_ℝ ^ 2 * ⟪A₀ T,T⟫_ℝ) by ring,abs_mul,abs_of_nonneg (by norm_num)] at H
    nlinarith only [H]
  have hA : |⟪A₀ T,T⟫_ℝ| ≤ K := by
    simpa only [show ‖T‖ = 1 from (h.tubes t ht).framed.norm_tangent s,one_pow,mul_one] using
      strain_le hg he (B.point t s 0) T
  rw [show ⟪A u,u⟫_ℝ = (⟪A u,u⟫_ℝ - ⟪u,T⟫_ℝ ^ 2*⟪A₀ T,T⟫_ℝ) +
    ⟪u,T⟫_ℝ ^ 2*⟪A₀ T,T⟫_ℝ by ring]
  have H : |⟪u,T⟫_ℝ ^ 2*⟪A₀ T,T⟫_ℝ| ≤ ⟪u,T⟫_ℝ ^ 2*K := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hA (sq_nonneg _)
  exact ((abs_add_le ..).trans (add_le_add hE H)).trans_eq (by change _ = K*⟪u,T⟫_ℝ^2 + _; ring)

private theorem phaseSlope_basis (V : ℝ³ → ℂ) (x T : ℝ³) :
    ∑ i, ⟪e i,T⟫_ℝ * phaseSlope V x (e i) = phaseSlope V x T := by
  let A := phaseSlopeMap V x
  have hBasis : ∑ i, ⟪e i,T⟫_ℝ • e i = T := by
    have H := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr' T
    simpa only [EuclideanSpace.basisFun_apply,OrthonormalBasis.repr_apply_apply] using H
  simp_rw [← phaseSlopeMap_eq,← smul_eq_mul,← map_smul]
  rw [← map_sum,hBasis]

theorem drift_rate_tube {B : FilamentData} {K t s : ℝ} (h : IsMovingTube K B)
    (hg : IsGaugeBackground K B t) (ht : t ∈ Icc 0 B.T) (y : ℝ²)
    {A D : ℝ}
    (hA : ∀ i, |phaseSlope (B.V · t) (B.point t s y) (e i)| ≤ A)
    (hD : |phaseSlope (B.V · t) (B.point t s y) (B.tangent t s)| ≤ D) (u : ℝ³) :
    |driftRate B.c B.T B.V B.Y B.θ (B.point t s y) t u| ≤
      (3*K*B.ε*|Real.log B.ε| + 4*K*D + 12*K*B.ε*‖y‖*A)*‖u‖ := by
  let x := B.point t s y
  let R := fderiv ℝ (B.Y · t) x
  let R₀ := fderiv ℝ (B.Y · t) (B.point t s 0)
  let T := B.tangent t s
  let S := phaseSlope (B.V · t) x
  let a := ⟪u,T⟫_ℝ * strainBilinear R₀ T T
  let E (i : Fin 3) := strainBilinear R u (e i) - ⟪u,T⟫_ℝ * ⟪e i,T⟫_ℝ * strainBilinear R₀ T T
  have he := h.positive.2.2.1
  have hvel := velocity_low hg he x
  have hK := (norm_nonneg _).trans hvel.2.1
  have hA₀ := (abs_nonneg _).trans (hA 0)
  have hD₀ := (abs_nonneg _).trans hD
  have hR : |strainBilinear R₀ T T| ≤ 2*K := by
    simp only [strainBilinear,← two_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [show ‖T‖ = 1 from (h.tubes t ht).framed.norm_tangent s,one_pow,mul_one] using
        strain_le hg he (B.point t s 0) T) (by norm_num)
  have ha : |a| ≤ ‖u‖ * (2*K) := by
    dsimp only [a]
    rw [abs_mul]
    exact mul_le_mul ((abs_real_inner_le_norm _ _).trans_eq
      (by rw [show ‖T‖ = 1 from (h.tubes t ht).framed.norm_tangent s,mul_one]))
      hR (abs_nonneg _) (norm_nonneg _)
  have hE (i : Fin 3) : |E i| ≤ (2*K*B.ε*‖y‖)*‖u‖ := by
    simpa [E,R,R₀,T] using strain_error (s := s) h hg ht y u (e i)
  have hSum : (∑ i, strainBilinear R u (e i) * S (e i)) = a * S T + ∑ i, E i * S (e i) := by
    calc
      _ = ∑ i, (a * (⟪e i,T⟫_ℝ * S (e i)) + E i * S (e i)) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold E a
        ring
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,phaseSlope_basis]
  have hESum : |∑ i, E i * S (e i)| ≤ 3*((2*K*B.ε*‖y‖)*‖u‖)*A := by
    rw [← Real.norm_eq_abs]
    refine (norm_sum_le _ _).trans ?_
    have H (i : Fin 3) : ‖E i * S (e i)‖ ≤ ((2*K*B.ε*‖y‖)*‖u‖)*A := by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hE i) (hA i) (abs_nonneg _) (by positivity)
    exact (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ H i)).trans_eq (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring)
  unfold driftRate
  have heq (j : Fin 3) :
      fderiv ℝ (B.Y · t) x u j + ⟪fderiv ℝ (B.Y · t) x (e j),u⟫_ℝ =
        strainBilinear R u (e j) := by rw [strainBilinear,PhaseForm.inner_basis]
  change |B.c*⟪derivWithin (B.Y x) (Icc 0 B.T) t,u⟫_ℝ -
    2 * fderiv ℝ (B.θ · t) x u + 2 * ∑ j, _| ≤ _
  unfold x at heq
  simp_rw [heq]
  change |B.c*⟪derivWithin (B.Y x) (Icc 0 B.T) t,u⟫_ℝ -
    2 * fderiv ℝ (B.θ · t) x u + 2 * ∑ j, strainBilinear R u (e j) * S (e j)| ≤ _
  rw [hSum]
  have hY : |B.c*⟪derivWithin (B.Y x) (Icc 0 B.T) t,u⟫_ℝ| ≤ (K*B.ε*|Real.log B.ε|)*‖u‖ := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ B.c by unfold FilamentData.c; positivity)]
    calc
      _ ≤ B.c * ((K*B.ε⁻¹)*‖u‖) := mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hvel.2.2.2.1 (norm_nonneg _)))
        (by unfold FilamentData.c; positivity)
      _ = (K*B.ε*|Real.log B.ε|)*‖u‖ := by rw [← mul_assoc,mul_left_comm B.c K,c_velocity_scale he,← mul_assoc]
  have hθ : |2*fderiv ℝ (B.θ · t) x u| ≤ 2*((K*B.ε*|Real.log B.ε|)*‖u‖) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ (B.θ · t) x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hg.gauge x).2.1 (norm_nonneg _))) (by norm_num)
  have hLead : |a * S T| ≤ ‖u‖*(2*K)*D := by
    rw [abs_mul]
    exact mul_le_mul ha hD (abs_nonneg _) (by positivity)
  have hTerm := mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add hLead hESum))
    (by norm_num : (0:ℝ) ≤ 2)
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul] at hTerm
  exact ((abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans (add_le_add hY hθ)) hTerm)).trans_eq (by ring)

end GPFilament.LiftBackground
