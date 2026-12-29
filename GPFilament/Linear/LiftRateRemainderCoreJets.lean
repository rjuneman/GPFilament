/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateMaterialJets
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.LiftTube

/-! # The value and spatial derivatives of the dephased core rate -/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 1000000 in
theorem core_rate_chart_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {K P B μ t}, IsLiftBackground w K P B μ t → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ i s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        let E := K*B.ε*|Real.log B.ε|
        EnergyChartJet (fun a z ↦ coreRate B a i z t) s y (C*E) (C*E) (C*E) := by
  obtain ⟨A,hA,hAB⟩ := lift_core_jet_bounds hw
  obtain ⟨D,hD,hDB⟩ := lift_matching_cutoff_jet
  let C := (A+4)*(D+4)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro K P B μ t H hsmall i s y hy E
  let S := Icc 0 B.T
  let U := ball (0:ℝ²) (8*B.d/B.ε)
  let u := EuclideanSpace.single i (1:ℝ)
  let W := GLSolvability.vortex w
  let Δ (a : ℝ) (z : ℝ²) (r : ℝ) := B.v a z r-W z
  have hu : ‖u‖ ≤ 1 := by simp [u]
  have he := H.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hE : 0 ≤ E := by unfold E; positivity
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hR₁ : 1 ≤ B.R := by linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hyU : y ∈ U := by
    change y ∈ ball (0:ℝ²) (8*B.d/B.ε)
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith only [hy,H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1])
  have hyC := mem_closedBall_zero_iff.mpr hy
  have hΔ : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ Δ p.1.1 p.1.2 p.2) ((univ ×ˢ U) ×ˢ S) :=
    H.tubeSmooth.2.1.sub ((hw.toGL.contDiff_vortex.comp contDiff_fst.snd).contDiffOn)
  have hΔJ (n k : ℕ) (h : n+k ≤ 3) : ‖tubeJet B.T Δ n k 1 s y t‖ ≤ E := by
    have h' := (le_max_left _ _).trans (H.coreJets n k 1 h (by decide) s y hyC)
    simpa only [Δ,Nat.le_refl,ite_true,E] using h'
  have hΘJ (n k : ℕ) (hn : 1 ≤ n) (h : n+k ≤ 3) : ‖tubeJet B.T B.Θ n k 1 s y t‖ ≤ E := by
    have h' := (le_max_right _ _).trans (H.coreJets n k 1 h (by decide) s y hyC)
    simpa only [show n ≠ 0 by omega,ite_false,Nat.le_refl,ite_true,E] using h'
  have hΘₜ := timeNormalEnergyJet hT ht isOpen_ball hyU H.tubeSmooth.1 hu
    (hΘJ 1 0 (by decide) (by decide)) (hΘJ 2 0 (by decide) (by decide)) (hΘJ 1 1 (by decide) (by decide))
  have hv := timeValueEnergyJet hT ht isOpen_ball hyU hΔ
    (hΔJ 0 0 (by decide)) (hΔJ 1 0 (by decide)) (hΔJ 0 1 (by decide))
  have hvN := timeNormalEnergyJet hT ht isOpen_ball hyU hΔ hu
    (hΔJ 1 0 (by decide)) (hΔJ 2 0 (by decide)) (hΔJ 1 1 (by decide))
  obtain ⟨hV,_,hΘ₀⟩ := hAB H hsmall i s y hy
  have hχ := (EnergyChartJet.normal_only (s := s) ((hDB hR y).mono le_rfl (div_le_self hD hR₁))).ofReal
  let Q (a : ℝ) (z : ℝ²) := (matchingCutoff (B.R/4) z : ℂ) *
    (fderiv ℝ (fun v ↦ derivWithin (Δ a v) S t) z u + Complex.I *
      ((fderiv ℝ (fun v ↦ derivWithin (B.Θ a v) S t) z u : ℝ) * B.v a z t +
        (fderiv ℝ (fun v ↦ B.Θ a v t) z u : ℝ) * derivWithin (Δ a z) S t))
  have hQ : EnergyChartJet Q s y (C*E) (C*E) (C*E) := by
    have h := hχ.mul (hvN.add (((hΘₜ.ofReal.mul hV).add (hΘ₀.ofReal.mul hv)).const_mul Complex.I))
    apply h.mono <;> simp only [Complex.norm_I,one_mul,mul_zero,add_zero] <;> dsimp only [C]
    · nlinarith only [hE,mul_nonneg hD hE,mul_nonneg hA hE,mul_nonneg (mul_nonneg hA hD) hE]
    · nlinarith only [hE,mul_nonneg hD hE,mul_nonneg hA hE,mul_nonneg (mul_nonneg hA hD) hE]
    · nlinarith only [hE,mul_nonneg hD hE,mul_nonneg hA hE,mul_nonneg (mul_nonneg hA hD) hE]
  have hTj (a : ℝ) (z : ℝ²) :
      derivWithin (Δ a z) S t = derivWithin (B.v a z) S t := derivWithin_sub_const (W z)
  have hEq (a : ℝ) (z : ℝ²) (hz : z ∈ U) : coreRate B a i z t = Q a z := by
    have hN : fderiv ℝ (fun v ↦ derivWithin (Δ a v) S t) z u =
        fderiv ℝ (fun v ↦ derivWithin (B.v a v) S t) z u := by
      exact congrArg (fun f ↦ fderiv ℝ f z u) (funext (hTj a))
    dsimp only [coreRate,Q]
    rw [valueTimeJet_first hT ht isOpen_ball hz H.tubeSmooth.2.1,
      normalTimeJet_first hT ht isOpen_ball hz H.tubeSmooth.2.1,
      normalTimeJet_first hT ht isOpen_ball hz H.tubeSmooth.1,hN,hTj a z]
    simp only [valueTimeJet,normalTimeJet,tubeJet,iteratedDerivWithin_zero,iteratedDeriv_zero,
      iteratedFDeriv_one_apply,iteratedFDeriv_zero_apply,u,S]
  exact ⟨hQ.normal.congr (by
    filter_upwards [isOpen_ball.mem_nhds hyU] with z hz using (hEq s z hz).symm),
    hQ.axial.congr (Eventually.of_forall fun a ↦ (hEq a y hyU).symm)⟩

end GPFilament.LiftRate

end
