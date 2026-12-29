/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftEnergyRadial

/-! # Bounds for the quotient and the reduced translation in the annulus -/

@[expose] public noncomputable section

open Set Metric Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The transition factor in the exterior formula for the reduced lift. -/
def liftExteriorTransition (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ) (t s : ℝ) (y : ℝ²) : ℂ :=
  ((1 - B.cut ‖y‖ : ℝ) : ℂ) * Complex.exp (μ s y t) + (B.cut ‖y‖ : ℂ)

theorem lift_exterior_transition_jet (K : ℝ) (P : ℕ) :
    ∃ C ≥ 1, ∀ {w B μ t}, IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
        EnergyChartJet (liftExteriorTransition B μ t) s y C (C / ‖y‖) C := by
  obtain ⟨D,hD,hχ⟩ := lift_core_cutoff_jet
  let L := max K 0 * (4 * (P.factorial : ℝ) * Real.exp 1) + 4
  let E := Real.exp L
  let N := E * L + E * D + D
  let C := 2 * max 1 K * N + E + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hN : 0 ≤ N := by dsimp [N,E]; positivity
  have hK₁ : 1 ≤ max 1 K := le_max_left _ _
  have hN₀ : 0 ≤ 2 * max 1 K * N := by positivity
  have hE₀ : 0 ≤ E := (Real.exp_pos L).le
  have hC : 1 ≤ C := le_add_of_nonneg_left (add_nonneg hN₀ hE₀)
  refine ⟨C,hC,?_⟩
  intro w B μ t H hd he s y hr hy
  let r := ‖y‖
  let U : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hr₁ := H.scales.2.2.2.2.2.1
  have hr₀ := zero_lt_one.trans_le (hr₁.trans hr)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyU : y ∈ U := ⟨by linarith,(gram_scaled_radius H hd hy).2⟩
  by_cases hs : ‖y‖ ≤ 2 * B.r₁
  · have hμ₀ (k : ℕ) (hk : k ≤ 1) : ‖tubeJet B.T μ 0 k 0 s y t‖ ≤ L :=
      (gram_modulus_zero_jet H hd he hk (by decide : 0 ≤ 1) s hr hy).trans
        (by simp only [L,max_eq_left hK]; linarith)
    have hμ₁ : ‖tubeJet B.T μ 1 0 0 s y t‖ ≤ L := by
      have hh := lift_modulus_jet_le H hd he (i := 1) (k := 0) (by decide) s hr hy
      have hpow : ‖y‖ ^ (-1 - (1:ℕ) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (hr₁.trans hr) (by norm_num)
      exact hh.trans ((mul_le_of_le_one_right (by positivity) hpow).trans (by simp [L,max_eq_left hK]))
    have hμ := tube_value_energyJet hT hU ht s hyU H.tubeSmooth.2.2
      (hμ₀ 0 (by decide)) hμ₁ (hμ₀ 1 (by decide))
    have hExp : ‖Complex.exp (μ s y t)‖ ≤ E := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hμ.normal.value))
    have hχ₀ := hχ B hr₁ y
    have hc₀ : ‖1 - B.cut ‖y‖‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Regional.cut_mem B ‖y‖).2)]
      linarith [(Regional.cut_mem B ‖y‖).1]
    have hc' : EnergyJet (fun z : ℝ² ↦ 1 - B.cut ‖z‖) y 1 D := by
      have hh := (EnergyJet.const (1 : ℝ) y).sub hχ₀
      exact ⟨hh.diff,hc₀,by simpa only [zero_add] using hh.gradient⟩
    have h := ((EnergyChartJet.normal_only hc'.ofReal).mul (hμ.exp hExp)).add (EnergyChartJet.normal_only hχ₀.ofReal)
    have hrK : r ≤ 2 * max 1 K := by linarith [H.scales.2.2.2.2.2.2.1,le_max_right 1 K]
    unfold liftExteriorTransition
    refine h.mono ?_ ?_ ?_
    · simp only [one_mul]
      change E + 1 ≤ (2 * max 1 K * N + E) + 1
      exact add_le_add (le_add_of_nonneg_left hN₀) le_rfl
    · simp only [one_mul]
      change N ≤ C / r
      apply (le_div_iff₀ hr₀).2
      exact (mul_le_mul_of_nonneg_left hrK hN).trans
        (by change N * (2 * max 1 K) ≤ (2 * max 1 K * N + E) + 1; linarith only [hE₀])
    · simp only [one_mul,mul_zero,add_zero]
      have hEL : E * L ≤ N := by
        change E * L ≤ E * L + E * D + D
        exact (le_add_of_nonneg_right (mul_nonneg hE₀ hD)).trans (le_add_of_nonneg_right hD)
      have hNC : N ≤ C := by
        have hNN := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * max 1 K by linarith) hN
        change N ≤ (2 * max 1 K * N + E) + 1
        exact ((one_mul N ▸ hNN).trans (le_add_of_nonneg_right hE₀)).trans
          (le_add_of_nonneg_right zero_le_one)
      exact hEL.trans hNC
  · have hr' : 2 * B.r₁ < ‖y‖ := lt_of_not_ge hs
    have hJ (u : ℝ) (z : ℝ²) (hz : 2 * B.r₁ ≤ ‖z‖) : liftExteriorTransition B μ t u z = 1 := by
      unfold liftExteriorTransition
      rw [Regional.cut_one H.toIsRateBackground.toIsStaticBackground hz]
      simp
    have hn : (fun _ : ℝ² ↦ (1 : ℂ)) =ᶠ[𝓝 y] liftExteriorTransition B μ t s := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr'] with z hz using (hJ s z hz.le).symm
    have ha : (fun _ : ℝ ↦ (1 : ℂ)) =ᶠ[𝓝 s] (fun u ↦ liftExteriorTransition B μ t u y) :=
      Filter.Eventually.of_forall (fun u ↦ (hJ u y hr'.le).symm)
    have hJ' : EnergyChartJet (liftExteriorTransition B μ t) s y 1 0 0 :=
      ⟨by simpa using (EnergyJet.const (1 : ℂ) y).congr hn,
       by simpa using (EnergyJet.const (1 : ℂ) s).congr ha⟩
    exact hJ'.mono hC (div_nonneg (zero_le_one.trans hC) hr₀.le) (zero_le_one.trans hC)

theorem lift_exterior_component_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      ∀ j s (y : ℝ²), B.r₁ ≤ ‖y‖ → ‖y‖ ≤ B.R →
        EnergyChartJet (liftExteriorQuotient w B μ t j) s y (C / ‖y‖) (C / ‖y‖ ^ 2) (C / ‖y‖) ∧
        EnergyChartJet (liftExteriorReduced w B μ t j) s y (C / ‖y‖) (C / ‖y‖ ^ 2) (C / ‖y‖) := by
  obtain ⟨A,hA,hAw⟩ := lift_exterior_factor_jet hw K P
  obtain ⟨W,hW,hW'⟩ := lift_vortex_jets_two hw
  obtain ⟨D,hD,hχ⟩ := lift_matching_cutoff_jet
  obtain ⟨E,hE,hE'⟩ := lift_exterior_transition_jet K P
  have hE₀ := zero_le_one.trans hE
  let C := E * A * (2 + W + D)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro B μ t H hd he j s y hr hy
  let r := ‖y‖
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hχ' := EnergyChartJet.normal_only (s := s) ((hχ hR y).mono le_rfl (div_le_div_of_nonneg_left hD hr₀ hy)).ofReal
  have hV : EnergyJet (GLSolvability.vortex w) y 1 (W / r) := by
    refine ⟨hw.toGL.contDiff_vortex.differentiable (by simp) y,lift_vortex_norm_le hw y,?_⟩
    simpa only [norm_iteratedFDeriv_one,max_eq_right hr₁,pow_one,div_eq_mul_inv] using hW' 1 (by decide) y
  have hf := (hAw H hd he j s y hr hy).1
  have hq := (hχ'.mul hf).const_mul (-Complex.I)
  have hz := (hE' H hd he s y hr hy).mul ((hχ'.mul (EnergyChartJet.normal_only hV)).mul hf)
  have hval' : E * A ≤ C := le_mul_of_one_le_right (mul_nonneg hE₀ hA) (by linarith)
  have hval : A ≤ C := (le_mul_of_one_le_left hA hE).trans hval'
  constructor
  · unfold liftExteriorQuotient
    refine hq.mono ?_ ?_ ?_
    · simpa only [norm_neg,Complex.norm_I,one_mul] using div_le_div_of_nonneg_right hval hr₀.le
    · simp only [norm_neg,Complex.norm_I,one_mul]
      rw [show A / r ^ 2 + A / r * (D / r) = (A * (1 + D)) / r ^ 2 by ring]
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      calc
        A * (1 + D) ≤ (E * A) * (1 + D) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA hE) (by positivity)
        _ ≤ C := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hE₀ hA)
    · simpa only [norm_neg,Complex.norm_I,one_mul,mul_zero,add_zero] using div_le_div_of_nonneg_right hval hr₀.le
  · unfold liftExteriorReduced
    change EnergyChartJet (fun u z ↦ liftExteriorTransition B μ t u z *
      (((matchingCutoff (B.R / 4) z : ℂ) * GLSolvability.vortex w z) * liftExteriorFactor w B μ t j u z))
      s y (C / r) (C / r ^ 2) (C / r)
    refine hz.mono ?_ ?_ ?_
    · simpa only [one_mul,mul_div_assoc] using div_le_div_of_nonneg_right hval' hr₀.le
    · simp only [one_mul]
      rw [show E * (A / r ^ 2 + A / r * (W / r + D / r)) + A / r * (E / r) = C / r ^ 2 by dsimp [C]; ring]
    · simp only [one_mul,mul_zero,add_zero]
      rw [show E * (A / r) + A / r * E = (2 * E * A) / r by ring]
      apply div_le_div_of_nonneg_right _ hr₀.le
      dsimp [C]
      nlinarith only [mul_nonneg (mul_nonneg hE₀ hA) (add_nonneg hW hD)]

end GPFilament.LiftSize

end
