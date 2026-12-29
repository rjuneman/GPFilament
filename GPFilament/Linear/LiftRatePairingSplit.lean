/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakPairings
import GPFilament.Linear.LiftRateJacobiDecomposition
import GPFilament.Linear.LiftStaticCombine

/-! # The three source pairings for the differentiated Jacobi commutator -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

set_option maxHeartbeats 850000 in
theorem commutator_chart_pairing_split {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
        let b (s : ℝ) := B.ε • deriv a s
        (∫ x, ⟪movingDeriv B.T B.Y B.θ (jacobiComm B a) x t,u x⟫_ℝ) =
          sourcePairing B t (rateBasisSource B t a) u+sourcePairing B t (rateFirstSource B t b) u+
            sourcePairing B t (weakRateSource B t b) u := by
  obtain ⟨A,hA,hAB⟩ := centered_weighted_time_bounds hw K P d hd
  obtain ⟨D,hD,hDB⟩ := centered_axial_drift_bounds hw K P d hd
  intro B μ H t ht hBd he hc hl hs hm hpow a ha hp u hu b
  let G (s : ℝ) (y : ℝ²) := chartRateSource B t a (s,y)
  let U₀ := rateBasisSource B t a
  let U₁ := rateFirstSource B t b
  let U₂ := weakRateSource B t b
  let S := (univ : Set ℝ) ×ˢ closedBall (0:ℝ²) B.R
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have hb : ContDiff ℝ ∞ b := (ha.deriv' (n := ∞)).const_smul _
  have h₀ : ContinuousOn (uncurry U₀) S :=
    (coefficientSource_continuous (fun i ↦ (chartRateSource_smooth H ht (a := fun _ ↦ e i) contDiff_const (fun _ ↦ rfl)).continuous)
      ha.continuous).continuousOn
  have h₁ : ContinuousOn (uncurry U₁) S :=
    (coefficientSource_continuous (fun i ↦ (chartFirstRate_smooth H ht i).continuous) hb.continuous).continuousOn
  have h₂ : ContinuousOn (uncurry U₂) S :=
    (coefficientSource_continuous (fun i ↦ (weakAxialSource_smooth H ht i).continuous) (hb.deriv' (n := ∞)).continuous).continuousOn.neg
  have hA (s : ℝ) (y : ℝ²) (hy : y ∈ ball 0 B.R) : G s y = (U₀ s y+U₁ s y)+U₂ s y := by
    let Z (i : Fin 2) (j : Fin 4) := chartWeightedRate B t (s,y) (commutatorPaths B i (s,y) j)
    have hB (i : Fin 2) := hAB H ht hBd he hc hl hs hm hpow s y hy i
    have hD (i : Fin 2) := (hDB H ht hBd he hc hl hs hm hpow s y hy i).1
    have hj := commutator_paths_differentiable hB hD
    have ho (i : Fin 2) : Z i 0 = chartRateSource B t (fun _ ↦ e i) (s,y) :=
      (chartRateSource_const_eq hw H ht hm s hy i hj).symm
    have hq (i : Fin 2) : Z i 1+Z i 2 = chartFirstRate B t i (s,y) :=
      (chartFirstRate_eq hw H ht hm s hy i hj).symm
    have hr (i : Fin 2) : Z i 3 = weakAxialSource B t i (s,y) := by
      have hDiff : DifferentiableWithinAt ℝ (centeredAxialSecond B i (s,y)) (Icc 0 B.T) t :=
        (hB i).2.2.rate.choose_spec.1.differentiableWithinAt
      exact (weakAxialSource_eq H ht i (p := (s,y)) hy hDiff).symm
    have h := weighted_commutator_rate_split hw H ht hm ha hp s hy hj
    change G s y = ∑ i : Fin 2, ((a s i:ℂ)*Z i 0+(b s i:ℂ)*(Z i 1+Z i 2)-(deriv b s i:ℂ)*Z i 3) at h
    rw [h,Fin.sum_univ_two,ho 0,ho 1,hq 0,hq 1,hr 0,hr 1]
    unfold U₀ U₁ U₂ rateBasisSource rateFirstSource weakRateSource coefficientSource
    rw [Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
    ring
  have heq := jacobiComm_rate_pairing_eq H ht ha hp hu.1.continuous
  change (∫ x, ⟪movingDeriv B.T B.Y B.θ (jacobiComm B a) x t,u x⟫_ℝ) = sourcePairing B t G u at heq
  rw [heq]
  have hX := (Regional.point_smooth Hs).continuous
  have h01 : ContinuousOn (uncurry (fun s y ↦ U₀ s y+U₁ s y)) S := h₀.add h₁
  rw [sourcePairing_congr_add h01 h₂ hu.1.continuous hX Ht.scales.1.le hA,
    sourcePairing_congr_add h₀ h₁ hu.1.continuous hX Ht.scales.1.le (fun _ _ _ ↦ rfl)]

end GPFilament.LiftRate

end
