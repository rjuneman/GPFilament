/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAxialCoefficients
public import GPFilament.Linear.StaticLiftFieldJets
import GPFilament.Linear.LiftRateMaterialJets
import GPFilament.Linear.TerminalTubeTimeOps

/-! # The spatial jets of the material field rate with the phase fixed at the test point -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open StaticLift LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem centered_phase_rate_scaled_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1/4) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) {A : ℝ} (hA : 0 ≤ A)
    (hs : |deriv (fun z ↦ chartPhaseRate B z y t) s| ≤ A)
    (hss : |iteratedDeriv 2 (fun z ↦ chartPhaseRate B z y t) s| ≤ A) (a : ℝ²) (ha : ‖a‖ ≤ 1) :
    let M := (1+2*max 0 K)^3+8*max 0 K+A
    StaticLift.FieldJet (fun z : Q ↦ ((chartPhaseRate B z.1 z.2 t-chartPhaseRate B s y t : ℝ) : ℂ)) s y a (4*M) := by
  intro M
  let d := 1+‖y‖
  let U := ball (0:ℝ²) (8*B.d/B.ε)
  let φ (z : Q) := chartPhaseRate B z.1 z.2 t
  let f (z : Q) := φ z-φ (s,y)
  have hU : y ∈ U := mem_ball_zero_iff.mpr (gram_scaled_radius H (hd.trans (by norm_num : (1:ℝ)/4 ≤ 1)) hy).2
  have hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ U) := chartPhaseRate_smooth_slice H
  have hb : ContDiffOn ℝ ∞ f (univ ×ˢ U) := hφ.sub contDiffOn_const
  have hd₀ : 0 < d := by unfold d; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hφs : ContDiffAt ℝ ∞ (fun z ↦ φ (z,y)) s :=
    (contDiffOn_univ.mp (SymbolCalculus.smooth_section_right (f := fun z v ↦ φ (z,v)) hφ hU)).contDiffAt
  have hfs : ContDiffAt ℝ ∞ (fun z ↦ f (z,y)) s := hφs.sub contDiffAt_const
  have hf : ContDiffAt ℝ ∞ f (s,y) := hb.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hU⟩)
  have h₀ : JetAt 2 (f ∘ dilatedChart d y) (s,0) (4*M) := by
    refine (jetAt_of_mixed isOpen_univ isOpen_ball (mem_univ s) hU hd₀ hM (m := 2) hb
      (fun j i hij ↦ ?_)).mono le_rfl (by norm_num)
    by_cases hi : i = 0
    · subst i
      rw [zero_normal_jet_norm (f := f) (y := y) hfs,pow_zero,one_mul]
      have hj : j ≤ 2 := by omega
      have hAM : A ≤ M := le_add_of_nonneg_left (by positivity)
      interval_cases j
      · simpa only [f,iteratedDeriv_zero,sub_self,norm_zero] using hM
      · change ‖iteratedDeriv 1 (fun z ↦ φ (z,y)-φ (s,y)) s‖ ≤ M
        rw [iteratedDeriv_fun_sub (hφs.of_le (by simp)) contDiffAt_const,iteratedDeriv_const,
          ite_eq_right (by decide : (1:ℕ) ≠ 0),sub_zero,iteratedDeriv_one,Real.norm_eq_abs]
        exact hs.trans hAM
      · change ‖iteratedDeriv 2 (fun z ↦ φ (z,y)-φ (s,y)) s‖ ≤ M
        rw [iteratedDeriv_fun_sub (hφs.of_le (by simp)) contDiffAt_const,iteratedDeriv_const,
          ite_eq_right (by decide : (2:ℕ) ≠ 0),sub_zero,Real.norm_eq_abs]
        exact hss.trans hAM
    · have hEq : (fun z ↦ iteratedFDeriv ℝ i (fun v ↦ f (z,v)) y) =
          fun z ↦ iteratedFDeriv ℝ i (fun v ↦ φ (z,v)) y := by
        funext z
        exact iteratedFDeriv_sub_const_apply (by omega) (φ (s,y))
      rw [hEq,← tubeJet_zero_time (F := chartPhaseRate B) (T := B.T),phase_rate_tubeJet H hU]
      exact (normal_time_phase_weighted H hd hsmall s hy (by omega) (by omega)).trans (le_add_of_nonneg_right hA)
  have hN : normalComponent a f = normalComponent a φ := by
    funext p
    unfold normalComponent f
    rw [fderiv_sub_const]
  have h₁ : JetAt 2 (normalComponent a f ∘ dilatedChart d y) (s,0) (4*M/d) := by
    rw [hN]
    have h := normal_phase_rate_scaled_jet H hd hsmall s hy a ha
    refine h.mono le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hd₀.le)
    exact le_add_of_nonneg_right hA
  exact FieldJet.ofReal hf h₀ h₁

theorem core_dephased_rate_scaled_jet {w K P B μ t} (hw : IsVortexProfile w) (H : IsLiftBackground w K P B μ t)
    (hsmall : K*B.ε*|Real.log B.ε| ≤ 1) (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ 2*B.r₁) (a : ℝ²) (ha : ‖a‖ ≤ 1) :
    let V (p : Q) := derivWithin (B.v p.1 p.2) (Icc 0 B.T) t
    StaticLift.FieldJet V s y a (4*(1+2*max 0 K)^3) := by
  intro V
  let S := Icc 0 B.T
  let U := ball (0:ℝ²) (8*B.d/B.ε)
  let d := 1+‖y‖
  let M := (1+2*max 0 K)^3
  have hT := H.toIsMovingTube.positive.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hyU : y ∈ U := mem_ball_zero_iff.mpr (by
    have hR : 8*B.d/B.ε = 2*B.R := by rw [FilamentData.R]; ring
    rw [hR]
    linarith only [hy,H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1])
  have hf : ContDiffOn ℝ ∞ V (univ ×ˢ U) :=
    (LiftBackground.tube_time_jet_smooth hT isOpen_ball H.tubeSmooth.2.1).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp ↦ ⟨hp,ht⟩)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have h (i j : ℕ) (hij : i+j ≤ 3) : d^i*‖tubeJet B.T B.v i j 1 s y t‖ ≤ M := by
    have h₁ := H.coreJets i j 1 hij (by decide) s y (mem_closedBall_zero_iff.mpr hy)
    have heq : tubeJet B.T B.v i j 1 s y t =
        tubeJet B.T (fun u z r ↦ B.v u z r-GLSolvability.vortex w z) i j 1 s y t := by
      let F (u : ℝ) (z : ℝ²) (r : ℝ) := B.v u z r-GLSolvability.vortex w z
      have hF : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ F p.1.1 p.1.2 p.2) ((univ ×ˢ U) ×ˢ S) :=
        H.tubeSmooth.2.1.sub ((hw.toGL.contDiff_vortex.comp contDiff_fst.snd).contDiffOn)
      have hEq (u : ℝ) (z : ℝ²) : derivWithin (F u z) S t = derivWithin (B.v u z) S t :=
        derivWithin_sub_const _
      have h₀ := TerminalTube.time_spatial_jet (f := fun p z ↦ B.v p.1 z p.2) (s := s)
        hT ht isOpen_ball (LiftBackground.tube_reorder H.tubeSmooth.2.1) hyU i j
      have h' := TerminalTube.time_spatial_jet (f := fun p z ↦ F p.1 z p.2) (s := s)
        hT ht isOpen_ball (LiftBackground.tube_reorder hF) hyU i j
      unfold tubeJet
      rw [iteratedDerivWithin_one,iteratedDerivWithin_one,h₀,h']
      have hu (u : ℝ) : TerminalTube.timeOp B.T (fun p z ↦ F p.1 z p.2) (u,t) =
          TerminalTube.timeOp B.T (fun p z ↦ B.v p.1 z p.2) (u,t) := funext (hEq u)
      simp_rw [hu]
    rw [heq]
    have h₀ := (le_max_left _ _).trans (h₁.trans hsmall)
    have hr : ‖y‖ ≤ 2*max 0 K := hy.trans (mul_le_mul_of_nonneg_left
      (H.scales.2.2.2.2.2.2.1.trans (le_max_right _ _)) (by norm_num))
    have hpow : d^i ≤ M :=
      (pow_le_pow_left₀ (by dsimp only [d]; positivity) (by dsimp only [d]; linarith only [hr]) i).trans
        (pow_le_pow_right₀ (by linarith only [le_max_left (0:ℝ) K]) (by omega))
    exact (mul_le_mul hpow h₀ (norm_nonneg _) hM).trans_eq (mul_one _)
  have hJets (j i : ℕ) (hij : i+j ≤ 3) :
      d^i*‖iteratedDeriv j (fun s ↦ iteratedFDeriv ℝ i (fun z ↦ V (s,z)) y) s‖ ≤ M := by
    have hh := TerminalTube.time_spatial_jet (f := fun p z ↦ B.v p.1 z p.2) (s := s)
      hT ht isOpen_ball (LiftBackground.tube_reorder H.tubeSmooth.2.1) hyU i j
    have heq : tubeJet B.T B.v i j 1 s y t =
        iteratedDeriv j (fun s ↦ iteratedFDeriv ℝ i (fun z ↦ V (s,z)) y) s := by
      unfold tubeJet
      rw [iteratedDerivWithin_one,hh]
      rfl
    rw [← heq]
    exact h i j hij
  obtain ⟨h₀,h₁⟩ := scaled_value_and_normal (s := s) isOpen_ball hyU hM ha hf
    (fun j i hij ↦ hJets j i (by omega))
  exact ⟨h₀,h₁⟩

end GPFilament.LiftRate

end
