/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRemainderCoreJets
public import GPFilament.Linear.LiftRateRemainderGeometry
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.LiftRateConnectionDensity
import GPFilament.Linear.LiftGramArea

/-! # The dephased material remainder in core coordinates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The dephased remainder of a single normal translation. -/
def coreRemainder (B : FilamentData) (t : ℝ) (i : Fin 2) (s : ℝ) (y : ℝ²) : ℂ :=
  coreRate B s i y t +
    (fieldDivergence (B.Y · t) (B.point t s y)/2-lengthRate B t : ℝ)*translationCore B t s i y

theorem materialRemainder_core_sum {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) :
    materialRemainder B a t (B.point t s y) =
      Complex.exp (Complex.I * B.Θ s y t) * ∑ i, (a s i : ℂ)*coreRemainder B t i s y := by
  rw [materialRemainder_tube H ha hp s hy (dephasedLift_derivatives H a s hy).1]
  simp only [coreRemainder,dephasedRate,Fin.sum_univ_two]
  ring

theorem core_remainder_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T),
      B.d ≤ 1 → 1 ≤ |Real.log B.ε| → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ i s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        let E := B.ε*|Real.log B.ε|
        EnergyChartJet (coreRemainder B t i) s y (C*E) (C*E) (C*E) := by
  obtain ⟨A,hA,hAB⟩ := core_rate_chart_jet hw
  obtain ⟨D,hD,hDB⟩ := lift_raw_core_jet hw K
  let k := max 0 K
  let N := 2*k^6+4*k^4+k^5
  let N₁ := 64*k^10+64*k^8+4*k^6+4*k^4
  let N₂ := 8*k^6+8*k^4+2*k*(k+16*k^3+8*k^5)*N
  let L := 2*k*N+N₁+2*k*N₂
  let C := A*k+2*D*L
  have hN : 0 ≤ N := by unfold N; positivity
  have hN₁ : 0 ≤ N₁ := by unfold N₁; positivity
  have hN₂ : 0 ≤ N₂ := by unfold N₂; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro P B μ H t ht hd hlog hsmall i s y hy E
  have Ht := H t ht
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have he := Ht.scales.2.2.2.1
  have hE : 0 ≤ E := by unfold E; positivity
  have hYe : ‖y‖ ≤ 2*k := hy.trans (mul_le_mul_of_nonneg_left
    (Ht.scales.2.2.2.2.2.2.1.trans (le_max_right _ _)) (by norm_num))
  have hyR : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
    linarith only [Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]))
  let b (u : ℝ) (z : ℝ²) := fieldDivergence (B.Y · t) (B.point t u z)/2-lengthRate B t
  have hεE : B.ε ≤ E := le_mul_of_one_le_right he.le hlog
  have hB : ‖b s y‖ ≤ L*E := by
    have h : |b s y| ≤ N*B.ε*‖y‖ := by simpa only [b,N,hk] using materialLength_remainder H ht s hyR
    rw [Real.norm_eq_abs]
    exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hεE hN) hYe (norm_nonneg _) (by positivity)).trans
      (by dsimp only [L]; nlinarith only [mul_nonneg hN₁ hE,mul_nonneg (mul_nonneg (le_max_left 0 K) hN₂) hE]))
  obtain ⟨hb₀,hb₀B⟩ := materialLength_normal_grad H ht hd s hyR
  obtain ⟨b₁,hb₁,hb₁B⟩ := materialLength_axial_grad H ht hd s hyR
  have hB₀ : ‖fderiv ℝ (b s) y‖ ≤ N₁*B.ε := by simpa only [N₁,hk] using hb₀B
  have hB₁ : |b₁| ≤ N₂*B.ε*‖y‖ := by simpa only [N₂,N,hk] using hb₁B
  have hX : EnergyChartJet b s y (L*E) (L*E) (L*E) := by
    refine ⟨⟨hb₀,hB,?_⟩,⟨hb₁.differentiableAt,hB,?_⟩⟩
    · exact (hB₀.trans (mul_le_mul_of_nonneg_left hεE hN₁)).trans (by
        dsimp only [L]
        nlinarith only [mul_nonneg (mul_nonneg (le_max_left 0 K) hN) hE,
          mul_nonneg (mul_nonneg (le_max_left 0 K) hN₂) hE])
    · change ‖fderiv ℝ (fun v ↦ b v y) s‖ ≤ _
      rw [norm_deriv_eq_norm_fderiv.symm,hb₁.deriv,Real.norm_eq_abs]
      exact hB₁.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hεE hN₂) hYe (norm_nonneg _) (by positivity)).trans
        (by dsimp only [L]; nlinarith only [mul_nonneg hN₁ hE,mul_nonneg (mul_nonneg (le_max_left 0 K) hN) hE]))
  have hQ := (hAB Ht hsmall i s y hy).add (hX.ofReal.mul (hDB Ht hsmall i s y hy).1)
  apply hQ.mono <;> dsimp only [C,E]
  · rw [hk]
    nlinarith only [mul_nonneg (mul_nonneg hL hD) hE]
  · rw [hk]
    exact le_of_eq (by ring)
  · rw [hk]
    exact le_of_eq (by ring)

end GPFilament.LiftRate

end
