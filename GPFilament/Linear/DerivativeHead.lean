/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DerivativeJets
public import GPFilament.Linear.DerivativeTube

/-! # The spatial mass on the fixed core and the adjacent annulus -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff

namespace GPFilament.Derivative

open Regional Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem head_mass_control (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h →
      (∫ x in headSet B t, ‖h x‖^2) ≤ 6*|K| *headDiscMass B t w h := by
  obtain ⟨C,hC,hCore⟩ := core_jet_control hw K
  refine ⟨C,hC,?_⟩
  intro B t H he hsmall h hh
  let z := B.reduced t w h
  let A := ball (0:ℝ²) (4*B.r₁)
  let J (s : ℝ) (y : ℝ²) := jac B t (s,y)*‖h (B.point t s y)‖^2
  let F (s : ℝ) (y : ℝ²) := ‖z s y‖^2
  have hL := H.scales.1.le
  have hr := (scales H).2.2.1
  have hRA : 4*B.r₁ ≤ B.R := by linarith [(scales H).2.2.2.2.2]
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  have hc : Continuous (fun p : ℝ × ℝ² ↦ J p.1 p.2) := (tubeJacobian_continuous H.tube.framed).mul
    ((hh.continuous.comp (point_smooth H).continuous).norm.pow 2)
  have hblock : IntegrableOn (fun p : ℝ × ℝ² ↦ J p.1 p.2) (Ico 0 B.L ×ˢ A) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw he hh
  have hf (s : ℝ) : EqOn (fun y ↦ ‖Z (s,y)‖^2) (F s) A := fun _ hy ↦
    congrArg (fun u : ℂ ↦ ‖u‖^2) (hZZ s (ball_subset_closedBall (ball_subset_ball hRA hy)))
  have hi : IntervalIntegrable (fun s ↦ ∫ y in A, F s y) volume 0 B.L := by
    have hEq (s : ℝ) : (∫ y in A, ‖Z (s,y)‖^2) = ∫ y in A, F s y :=
      setIntegral_congr_fun measurableSet_ball (hf s)
    rw [← funext hEq]
    exact (continuous_ballIntegral (hZ.continuous.norm.pow 2) (4*B.r₁)).intervalIntegrable _ _
  have hJ : IntervalIntegrable (fun s ↦ ∫ y in A, J s y) volume 0 B.L :=
    intervalIntegrable_closed_discs hL hc.continuousOn
  have hlam₀ := H.tube.framed.pos.le
  have hmass (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      (∫ y in A, J s y) ≤ (6*lam B t)*(∫ y in A, F s y) := by
    have hin : IntegrableOn (F s) A := (DiscCoercivity.continuous_integrable_ball
      ((hZ.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2) _).congr_fun
      (hf s) measurableSet_ball
    rw [← integral_const_mul]
    apply setIntegral_mono_on (slice_closed_integrable hs hc.continuousOn) (hin.const_mul _) measurableSet_ball
    intro y hy
    have hy' := (mem_ball_zero_iff.mp hy).trans_le hRA
    have hj := (tubeJacobian_bounds H.tube (s,y) (hy'.le.trans hRR.le)).2
    have hm : ‖h (B.point t s y)‖ ≤ 2*‖z s y‖ := by
      by_cases hyr : ‖y‖ ≤ 2*B.r₁
      · exact (hCore H he hsmall hh s hyr).1
      · exact head_mass_point H hw he s (hy'.trans hRR) (le_of_not_ge hyr)
    have hp := mul_le_mul hj (pow_le_pow_left₀ (norm_nonneg _) hm 2) (sq_nonneg _)
      (mul_nonneg (by norm_num) hlam₀)
    exact hp.trans_eq (by dsimp only [F]; ring)
  have hInt := intervalIntegral.integral_mono_on hL hJ (hi.const_mul _) hmass
  rw [intervalIntegral.integral_const_mul] at hInt
  change (∫ x in {x | axisDist (B.curve t) x < 4*B.r₁}, ‖h x‖^2) ≤ _
  rw [integral_tube_nested H.tube (show 0 < 4*B.r₁ by positivity) (hRA.trans hRR.le) hblock,
    integral_Ico_eq_interval hL]
  refine hInt.trans ?_
  let M := headDiscMass B t w h
  calc
    _ = 6*speed B.γ t*M := by unfold lam M headDiscMass F; ring
    _ ≤ 6*|K| *M := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H.speed_mem.2.trans (le_abs_self K)) (by norm_num)) (headDiscMass_nonneg H h)

end GPFilament.Derivative

end
