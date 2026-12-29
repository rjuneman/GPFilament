/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyRepresentations
public import GPFilament.Linear.LiftEnergyCutoff
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftEnergyVortex

/-! # Pointwise bounds for the core translation and its derivatives -/

@[expose] public noncomputable section

open Set Metric
open scoped ContDiff

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The three quantities in the core used to differentiate a dephased translation. -/
theorem lift_core_jet_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 0, ∀ {K P B μ t}, IsLiftBackground w K P B μ t →
      K * B.ε * |Real.log B.ε| ≤ 1 →
      ∀ j s (y : ℝ²), ‖y‖ ≤ 2 * B.r₁ →
        EnergyChartJet (fun a z ↦ B.v a z t) s y 2 C 1 ∧
        EnergyChartJet (fun a z ↦ fderiv ℝ (fun v ↦ B.v a v t) z (EuclideanSpace.single j 1)) s y C C 1 ∧
        EnergyChartJet (fun a z ↦ fderiv ℝ (fun v ↦ B.Θ a v t) z (EuclideanSpace.single j 1)) s y 1 1 1 := by
  obtain ⟨A,hA,hAw⟩ := lift_vortex_jets_two hw
  refine ⟨1 + A,by positivity,?_⟩
  intro K P B μ t H hsmall j s y hy
  let W := GLSolvability.vortex w
  let Δ (a : ℝ) (z : ℝ²) (b : ℝ) := B.v a z b - W z
  let D := ball (0 : ℝ²) (8 * B.d / B.ε)
  let u := EuclideanSpace.single j (1 : ℝ)
  have hu : ‖u‖ ≤ 1 := by simp [u]
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hyD : y ∈ D := by
    change y ∈ ball (0 : ℝ²) (8 * B.d / B.ε)
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith [H.scales.2.2.2.2.2.2.2.1])
  have hyc : y ∈ closedBall (0 : ℝ²) (2 * B.r₁) := mem_closedBall_zero_iff.mpr hy
  have hΔ : ContDiffOn ℝ ∞ (fun a : (ℝ × ℝ²) × ℝ ↦ Δ a.1.1 a.1.2 a.2) ((univ ×ˢ D) ×ˢ Icc 0 B.T) :=
    H.tubeSmooth.2.1.sub ((hw.toGL.contDiff_vortex.comp contDiff_fst.snd).contDiffOn)
  have hjet (n k : ℕ) (hn : n + k ≤ 3) :
      ‖tubeJet B.T Δ n k 0 s y t‖ ≤ 1 ∧
        (1 ≤ n → ‖tubeJet B.T B.Θ n k 0 s y t‖ ≤ 1) := by
    have h := H.coreJets n k 0 hn (by decide) s y hyc
    simp only [Nat.zero_le,ite_true] at h
    refine ⟨((le_max_left _ _).trans h).trans hsmall,?_⟩
    intro hn'
    simpa only [Nat.ne_of_gt (zero_lt_one.trans_le hn'),ite_false] using ((le_max_right _ _).trans h).trans hsmall
  have h₀ : ‖W y‖ ≤ 1 := lift_vortex_norm_le hw y
  have hA' (n : ℕ) (hn : n ≤ 2) : ‖iteratedFDeriv ℝ n W y‖ ≤ A :=
    (hAw n hn y).trans (mul_le_of_le_one_right hA
      (pow_le_one₀ (by positivity) ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left 1 ‖y‖))).2 (le_max_left _ _))))
  have h₁ : ‖fderiv ℝ W y‖ ≤ A := by simpa only [norm_iteratedFDeriv_one] using hA' 1 (by decide)
  have hW : EnergyJet W y 1 A := ⟨hw.toGL.contDiff_vortex.differentiable (by simp) y,h₀,h₁⟩
  have hW₁ := (normal_component_jet hw.toGL.contDiff_vortex.contDiffAt hu).mono h₁ (hA' 2 le_rfl)
  have hv := (tube_value_energyJet hT isOpen_ball ht s hyD hΔ (hjet 0 0 (by decide)).1
    (hjet 1 0 (by decide)).1 (hjet 0 1 (by decide)).1).add (EnergyChartJet.normal_only (s := s) hW)
  have hvn := (tube_normal_energyJet hT isOpen_ball ht s hyD hΔ hu (hjet 1 0 (by decide)).1
    (hjet 2 0 (by decide)).1 (hjet 1 1 (by decide)).1).add (EnergyChartJet.normal_only (s := s) hW₁)
  have hθ := tube_normal_energyJet hT isOpen_ball ht s hyD H.tubeSmooth.1 hu
    ((hjet 1 0 (by decide)).2 le_rfl) ((hjet 2 0 (by decide)).2 (by decide))
    ((hjet 1 1 (by decide)).2 le_rfl)
  refine ⟨?_,?_,hθ⟩
  · simpa only [Δ, sub_add_cancel, add_zero, show (1 + 1 : ℝ) = 2 by norm_num] using hv
  · have hh (a : ℝ) (z : ℝ²) (hz : z ∈ D) :
        fderiv ℝ (fun v ↦ Δ a v t) z u + fderiv ℝ W z u =
          fderiv ℝ (fun v ↦ B.v a v t) z u := by
      have hd := (tube_slice_contDiffAt ht a isOpen_ball hz H.tubeSmooth.2.1).differentiableAt (by simp)
      rw [show (fun v ↦ Δ a v t) = (fun v ↦ B.v a v t) - W from rfl,
        fderiv_sub hd (hw.toGL.contDiff_vortex.differentiable (by simp) z), IsSubApply.sub_apply,
        sub_add_cancel]
    refine ⟨hvn.normal.congr ?_, ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hyD] with z hz using hh s z hz
    · exact (hvn.axial.congr (Filter.Eventually.of_forall fun a ↦ hh a y hyD)).mono le_rfl (by simp)

theorem lift_raw_core_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      K * B.ε * |Real.log B.ε| ≤ 1 →
      ∀ j s (y : ℝ²), ‖y‖ ≤ 2 * B.r₁ →
        EnergyChartJet (fun a z ↦ translationCore B t a j z) s y C C C ∧
        EnergyChartJet (fun a z ↦ Complex.exp (Complex.I * B.Θ a z t) * translationCore B t a j z)
          s y C C C := by
  obtain ⟨A,hA,hAw⟩ := lift_core_jet_bounds hw
  obtain ⟨D,hD,hχ⟩ := lift_matching_cutoff_jet
  let L := A + 2 + (A + 2) * D + A + (2 + A) + 4
  let C := (2 + max 0 K) * L
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P B μ t H hsmall j s y hy
  have hK := (zero_lt_one.trans_le (gram_background_K H)).le
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hR₁ : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hyD : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (by linarith [H.scales.2.2.2.2.2.2.2.1])
  have hyc : y ∈ closedBall (0 : ℝ²) (2 * B.r₁) := mem_closedBall_zero_iff.mpr hy
  obtain ⟨hv,hvn,hθ⟩ := hAw H hsmall j s y hy
  have hc := EnergyChartJet.normal_only (s := s) ((hχ hR y).mono le_rfl (div_le_self hD hR₁)).ofReal
  have hh := hc.mul (hvn.add ((hθ.ofReal.const_mul Complex.I).mul hv))
  have hh' : EnergyChartJet (fun a z ↦ translationCore B t a j z) s y L L L := by
    unfold translationCore
    dsimp only
    refine hh.mono ?_ ?_ ?_ <;> simp only [Complex.norm_I,one_mul,mul_zero,add_zero] <;> dsimp [L]
    · nlinarith
    · nlinarith
    · nlinarith
  have hΘ : EnergyChartJet (fun a z ↦ B.Θ a z t) s y ‖B.Θ s y t‖ 1 K := by
    have hρ := H.corePhase s y hyc
    have hΘN := (tube_slice_contDiffAt ht s isOpen_ball hyD H.tubeSmooth.1).differentiableAt (by simp)
    have hΘS : DifferentiableAt ℝ (fun a ↦ B.Θ a y t) s := by
      have hs : ContDiffOn ℝ ∞ (fun a ↦ B.Θ a y t) univ :=
        H.tubeSmooth.1.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
          (fun a _ ↦ ⟨⟨mem_univ a,hyD⟩,ht⟩)
      exact (contDiffOn_univ.mp hs).differentiable (by simp) s
    have hphaseN := (H.coreJets 1 0 0 (by decide) (by decide) s y hyc)
    have hphaseN' : ‖fderiv ℝ (fun z ↦ B.Θ s z t) y‖ ≤ 1 := by
      have hh := (le_max_right _ _).trans hphaseN
      simpa only [Nat.one_ne_zero,ite_false,Nat.zero_le,ite_true,tubeJet,iteratedDerivWithin_zero,
        iteratedDeriv_zero,norm_iteratedFDeriv_one] using hh.trans hsmall
    exact ⟨⟨hΘN,le_rfl,hphaseN'⟩,⟨hΘS,le_rfl,by
      rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
      exact hρ.2⟩⟩
  have phaseNorm : ‖Complex.exp (Complex.I * ↑(B.Θ s y t))‖ ≤ 1 := by
    simp [Complex.norm_exp,Complex.mul_re]
  have hphase := (hΘ.ofReal.const_mul Complex.I).exp phaseNorm
  have hLC : L ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg (le_max_left 0 K) hL,hL]
  refine ⟨hh'.mono hLC hLC hLC, (hphase.mul hh').mono ?_ ?_ ?_⟩
  · simpa only [one_mul] using hLC
  · simp only [Complex.norm_I,one_mul]
    dsimp [C]
    nlinarith only [mul_nonneg (le_max_left 0 K) hL]
  · simp only [Complex.norm_I,one_mul]
    dsimp [C]
    rw [max_eq_right hK]
    linarith

end GPFilament.LiftSize

end
