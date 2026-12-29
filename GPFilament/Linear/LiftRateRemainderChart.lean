/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRemainderCoreChart
public import GPFilament.Linear.LiftRateRemainderExteriorJets
import GPFilament.Linear.LiftRateConnectionWeights

/-! # Spatial remainder estimates after summing the two translations -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- Multiply two basis fields by a varying real coefficient in tube coordinates. -/
theorem weighted_sum_chart {a : ℝ → ℝ²} {s : ℝ} (ha : DifferentiableAt ℝ a s)
    {y : ℝ²} {f : Fin 2 → ℝ → ℝ² → ℂ} {A B C : ℝ}
    (h : ∀ i, EnergyChartJet (f i) s y A B C) :
    EnergyChartJet (fun u z ↦ ∑ i, (a u i : ℂ)*f i u z) s y
      (2*‖a s‖*A) (2*‖a s‖*B) (2*(‖a s‖*C+‖deriv a s‖*A)) := by
  have hCoeff (i : Fin 2) : EnergyChartJet (fun u _ ↦ a u i) s y ‖a s‖ 0 ‖deriv a s‖ := by
    let L : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    have hd := L.hasFDerivAt.comp_hasDerivAt s ha.hasDerivAt
    have h₀ : ‖a s i‖ ≤ ‖a s‖ := by
      rw [Real.norm_eq_abs]
      exact EuclideanSpace.abs_apply_le_norm _ _
    have h₁ : ‖L (deriv a s)‖ ≤ ‖deriv a s‖ := by
      rw [Real.norm_eq_abs]
      exact EuclideanSpace.abs_apply_le_norm _ _
    refine EnergyChartJet.axial_only ⟨hd.differentiableAt,h₀,?_⟩
    rw [← norm_deriv_eq_norm_fderiv]
    change ‖deriv (L ∘ a) s‖ ≤ _
    rw [hd.deriv]
    exact h₁
  have h₀ := (hCoeff 0).ofReal.mul (h 0)
  have h₁ := (hCoeff 1).ofReal.mul (h 1)
  rw [show (fun u z ↦ ∑ i, (a u i : ℂ)*f i u z) =
    fun u z ↦ (a u 0 : ℂ)*f 0 u z+(a u 1 : ℂ)*f 1 u z from funext (fun u ↦ funext (fun z ↦ Fin.sum_univ_two _))]
  apply (h₀.add h₁).mono <;> exact le_of_eq (by ring)

theorem core_remainder_sum_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T),
      B.d ≤ 1 → 1 ≤ |Real.log B.ε| → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → ∀ s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        let E := B.ε*|Real.log B.ε|
        EnergyChartJet (fun u z ↦ ∑ i, (a u i : ℂ)*coreRemainder B t i u z) s y
          (C*E*‖a s‖) (C*E*‖a s‖) (C*E*(‖a s‖+‖deriv a s‖)) := by
  obtain ⟨C,hC,hCB⟩ := core_remainder_jet hw K
  refine ⟨2*C,by positivity,?_⟩
  intro P B μ H t ht hd hlog hsmall a ha s y hy E
  have h := weighted_sum_chart (ha.differentiable (by simp) s) (fun i ↦ hCB H ht hd hlog hsmall i s y hy)
  apply h.mono <;> exact le_of_eq (by dsimp only [E]; ring)

theorem exterior_remainder_sum_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ}
      (_ht : t ∈ Icc 0 B.T), B.d = d → B.ε ≤ 1 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        let r := ‖y‖
        let L := 1+|Real.log (B.ε*r)|
        let G := remainderFactor w B μ a t
        EnergyChartJet G s y (C*B.ε*L*‖a s‖) (C*B.ε/r*‖a s‖) (C*B.ε*L*(‖a s‖+‖deriv a s‖)) ∧
          |(G s y).re| ≤ C*B.ε/r*‖a s‖ := by
  obtain ⟨C,hC,hCB⟩ := exterior_remainder_basis_jet hw K P d hd₀ hd₁
  refine ⟨2*C,by positivity,?_⟩
  intro B μ H t ht hd he a ha s y hr hy r L G
  have Ht := H t ht
  have hr₀ := zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr)
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp hr₀.ne'
  let F (u : ℝ) (z : ℝ²) := ∑ i, (a u i : ℂ)*remainderBasisFactor w B μ t i u z
  have hF : EnergyChartJet F s y (2*C*B.ε*L*‖a s‖) (2*C*B.ε/r*‖a s‖)
      (2*C*B.ε*L*(‖a s‖+‖deriv a s‖)) := by
    have h := weighted_sum_chart (ha.differentiable (by simp) s) (fun i ↦ (hCB H ht hd he i s y hr hy).1)
    apply h.mono <;> exact le_of_eq (by dsimp only [r,L]; ring)
  have hN : F s =ᶠ[𝓝 y] G s := by
    filter_upwards [isOpen_ne.mem_nhds hy₀] with z hz using (remainderFactor_eq_sum hw a s hz).symm
  have hS : (fun u ↦ F u y) =ᶠ[𝓝 s] fun u ↦ G u y :=
    Eventually.of_forall fun u ↦ (remainderFactor_eq_sum hw a u hy₀).symm
  refine ⟨⟨hF.normal.congr hN,hF.axial.congr hS⟩,?_⟩
  change |(remainderFactor w B μ a t s y).re| ≤ _
  rw [remainderFactor_eq_sum hw a s hy₀]
  have hu (i : Fin 2) := (hCB H ht hd he i s y hr hy).2
  obtain ⟨hR,_⟩ := weighted_sum_components (a s) (fun i ↦ remainderBasisFactor w B μ t i s y)
    hu (fun i ↦ (Complex.abs_im_le_norm _).trans (hCB H ht hd he i s y hr hy).1.normal.value)
  exact hR.trans_eq (by ring)

end GPFilament.LiftRate

end
