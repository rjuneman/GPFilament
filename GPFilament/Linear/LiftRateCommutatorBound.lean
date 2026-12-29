/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRatePairingSplit
import GPFilament.Linear.LiftRateSmallScales
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalAuxiliary

/-! # The mixed and diagonal material rates of the Jacobi commutator -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

set_option maxHeartbeats 1000000 in
theorem commutator_rate_pairings {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ ε₀ →
        ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        let T := fun x ↦ movingDeriv B.T B.Y B.θ (jacobiComm B a) x t
        |∫ x, ⟪T x,B.lift t a x⟫_ℝ| ≤ C*energy B a ∧
          ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → |∫ x, ⟪T x,u x⟫_ℝ| ≤ C*(B.auxEnergy t w u+energy B a) := by
  obtain ⟨dw,hdw,hWeak⟩ := weak_rate_pairings hw K P
  obtain ⟨da,hda,hBasisMix⟩ := inverse_radius_source_mixed hw K
  obtain ⟨A,hA,hBasisDiag⟩ := inverse_radius_source_diagonal hw K P
  obtain ⟨dd,hdd,hFirstMix⟩ := first_source_mixed hw K
  obtain ⟨η,hη,hSmall⟩ := rate_small_scales K
  obtain ⟨m,hm,hmB⟩ := Regional.lower_V_off_core hw
  refine ⟨min (1/4) (min dw (min da dd)),lt_min (by norm_num) (lt_min hdw (lt_min hda hdd)),?_⟩
  intro d hd
  have hd₄ : d ∈ Ioc 0 (1/4) := ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  obtain ⟨W,hW,eW,heW,hWB⟩ := hWeak d ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨J,hJ,eA,heA,hAM⟩ := hBasisMix d ⟨hd.1,hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  obtain ⟨D,hD,eD,heD,hDM⟩ := hFirstMix d ⟨hd.1,hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨X,hX,hXB⟩ := basis_source_pointwise hw K P d hd₄
  obtain ⟨Y,hY,hYB⟩ := first_rate_source_envelope hw K P d hd₄
  obtain ⟨Z,hZ,hZB⟩ := first_rate_source_diagonal hw K P d hd₄
  let C := (A+J)*X+D*Y+Z+W
  let ε₀ := min η (min eW (min eA eD))
  refine ⟨C,by unfold C; positivity,ε₀,lt_min hη (lt_min heW (lt_min heA heD)),?_⟩
  intro B μ H t ht hBd hε a ha hp T
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have he := Ht.scales.2.2.2.1
  have hd' := hBd.trans_le (hd₄.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  let b (s : ℝ) := B.ε • deriv a s
  let F₀ := rateBasisSource B t a
  let F₁ := rateFirstSource B t b
  let F₂ := weakRateSource B t b
  let V := B.lift t a
  let E := energy B a
  have hb : ContDiff ℝ ∞ b := (ha.deriv' (n := ∞)).const_smul _
  obtain ⟨he₄,hc,hl,hs,hm',hpow,hlog⟩ := hSmall he (hε.trans (min_le_left _ _))
  have he₁ := he₄.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hc' : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have ha₀ := Projections.coeffSq_nonneg he.le Ht.scales.1.le a
  have hb₀ := Projections.coeffSq_nonneg he.le Ht.scales.1.le b
  have hE := energy_nonneg Hs a
  have hV := hmB Hs hm'
  have hP (s : ℝ) (y : ℝ²) (hy : ‖y‖ ≤ B.R) := hXB H ht hBd he₁ hc hl hs hm' hpow ha.continuous s y hy
  have hM : 0 ≤ X*B.c := mul_nonneg hX hc'
  have hF₀ : ContinuousOn (uncurry F₀) (univ ×ˢ closedBall 0 B.R) :=
    (coefficientSource_continuous (fun i ↦ (chartRateSource_smooth H ht (a := fun _ ↦ e i) contDiff_const (fun _ ↦ rfl)).continuous)
      ha.continuous).continuousOn
  have hEn := hYB H ht hBd he₁ hc hl hs hm' hpow hb.continuous
  have hSplit {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :=
    commutator_chart_pairing_split hw K P d hd₄ H ht hBd he₁ hc hl hs hm' hpow ha hp hu
  obtain ⟨hWD,hWM⟩ := hWB H ht hBd (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) he₄ hc hl hs hm' hpow ha hp
  have hAD : |sourcePairing B t F₀ V| ≤ (A*X)*E := by
    have h := hBasisDiag Ht hd' he₄ hm' hl hF₀ ha.continuous ha hp hM (fun s y hy ↦ hP s y (mem_ball_zero_iff.mp hy).le)
    rw [mul_assoc (A*(X*B.c)*|Real.log B.ε|), ← pow_two,Real.sq_sqrt ha₀] at h
    have h₀ : B.c*|Real.log B.ε| * B.coeffSq a ≤ E := by
      unfold E energy
      rw [mul_comm B.c,mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb₀) (abs_nonneg _)
    exact h.trans ((by ring : A*(X*B.c)*|Real.log B.ε| * B.coeffSq a =
      (A*X)*(B.c*|Real.log B.ε| * B.coeffSq a)).le.trans (mul_le_mul_of_nonneg_left h₀ (mul_nonneg hA hX)))
  have hDD : |sourcePairing B t F₁ V| ≤ Z*E := by
    refine (hZB H ht hBd he₄ hc hl hs hm' hpow ha hp hb.continuous).trans ?_
    exact ((by ring : Z*B.ε*|Real.log B.ε| * √(B.coeffSq a)*√(B.coeffSq b) =
      Z*(B.ε*|Real.log B.ε| * √(B.coeffSq a)*√(B.coeffSq b))).le.trans
      (mul_le_mul_of_nonneg_left (derivative_diagonal_budget Hs hl a) hZ))
  constructor
  · have hV₀ := slab_smooth_slice Ht.toIsMovingTube.positive.2.1 (lift_slab Ht ha hp) ht
    rw [hSplit hV₀]
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
      ((add_le_add (add_le_add hAD hDD) hWD).trans ?_)
    unfold C
    nlinarith only [mul_nonneg hE (mul_nonneg hJ hX),mul_nonneg hE (mul_nonneg hD hY)]
  · intro u hu
    rw [hSplit hu]
    have hAt := hAM Hs hBd (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hd' he₁ hu hF₀
      ha.continuous hM hP (upper_V_closed_tube hw Ht hd' hm')
    have hAD' : |sourcePairing B t F₀ u| ≤ (J*X)*(B.auxEnergy t w u+E) := by
      refine hAt.trans ?_
      have h := basis_mixed_budget Hs hm hV a hu.1
      exact ((by simp only [div_eq_mul_inv]; ring : J*(X*B.c/B.ε)*√(B.coeffSq a)*√(B.transverseEnergy t w u+B.farForm t u) =
        (J*X)*((B.c/B.ε)*√(B.coeffSq a)*√(B.transverseEnergy t w u+B.farForm t u))).le.trans
        (mul_le_mul_of_nonneg_left h (mul_nonneg hJ hX)))
    have hDt := hDM Hs hBd (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hd' he₄ hl hlog hu
      hb.continuous hY hEn
    have hDD' : |sourcePairing B t F₁ u| ≤ (D*Y)*(B.auxEnergy t w u+E) := by
      rw [mul_assoc (D*Y)] at hDt
      exact hDt.trans (mul_le_mul_of_nonneg_left (derivative_mixed_budget Hs hm hV hl a hu.1) (mul_nonneg hD hY))
    have hE' := add_nonneg (Regional.auxEnergy_nonneg Hs u) hE
    refine ((abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)).trans
      ((add_le_add (add_le_add hAD' hDD') (hWM hu)).trans ?_)
    unfold C
    nlinarith only [mul_nonneg hE' (mul_nonneg hA hX),mul_nonneg hE' hZ]

end GPFilament.LiftRate

end
