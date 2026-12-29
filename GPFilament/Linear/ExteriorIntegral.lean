/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ExteriorAnnulus

/-! # Integrals over one period of a controlled tube -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter Metric
open scoped ContDiff Interval Topology Real InnerProductSpace Matrix

namespace GPFilament.Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {K L ρ lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}

def tubeJacobian (lam : ℝ) (c e₁ e₂ : ℝ → ℝ³) (p : ℝ × ℝ²) : ℝ :=
  lam * tubeFactor lam c e₁ e₂ p.1 p.2

theorem tubeJacobian_continuous (h : IsFramedCurve lam c e₁ e₂) :
    Continuous (tubeJacobian lam c e₁ e₂) := by
  let k := normalCurvature lam c e₁ e₂
  have hc := (h.smooth.deriv' (n := ∞) |>.deriv' (n := ∞)).continuous
  have hk : Continuous k := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact (hc.inner h.smooth_fst.continuous).div_const _
    · exact (hc.inner h.smooth_snd.continuous).div_const _)
  exact continuous_const.mul (continuous_const.sub ((hk.comp continuous_fst).inner continuous_snd))

theorem tubeJacobian_bounds (h : IsControlledTube K L ρ lam c e₁ e₂)
    (p : ℝ × ℝ²) (hp : ‖p.2‖ ≤ ρ) :
    lam/2 ≤ tubeJacobian lam c e₁ e₂ p ∧ tubeJacobian lam c e₁ e₂ p ≤ (3/2)*lam := by
  have H := tubeFactor_bounds h p.1 hp
  constructor
  · simpa only [tubeJacobian,div_eq_mul_inv,mul_one_div,one_mul] using mul_le_mul_of_nonneg_left H.1 h.framed.pos.le
  · rw [mul_comm (3/2:ℝ)]
    exact mul_le_mul_of_nonneg_left H.2 h.framed.pos.le

theorem normBall_measureReal (b : ℝ) (hb : 0 ≤ b) :
    volume.real (ball (0 : ℝ²) b) = π*b^2 := by
  rw [Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hb,ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]

theorem integrableOn_annularBlock {a b : ℝ} {f : (ℝ × ℝ²) → ℝ}
    (hf : ContinuousOn f (Icc 0 L ×ˢ (closedBall 0 b \ ball 0 a))) :
    IntegrableOn f (Ico 0 L ×ˢ annulus a b) := by
  refine (hf.integrableOn_compact (isCompact_Icc.prod ((isCompact_closedBall _ _).diff isOpen_ball))).mono_set ?_
  intro p hp
  exact ⟨Ico_subset_Icc_self hp.1,mem_closedBall_zero_iff.mpr hp.2.2.le,
    fun hb ↦ hp.2.1.not_ge (mem_ball_zero_iff.mp hb).le⟩

theorem integral_tube_nested (h : IsControlledTube K L ρ lam c e₁ e₂)
    {b : ℝ} (hb : 0 < b) (hbr : b ≤ ρ) {f : ℝ³ → ℝ}
    (hi : IntegrableOn (fun p ↦ tubeJacobian lam c e₁ e₂ p * f (tubePoint c e₁ e₂ p.1 p.2))
      (Ico 0 L ×ˢ ball 0 b)) :
    (∫ x in {x | axisDist c x < b}, f x) =
      ∫ s in Ico 0 L, ∫ z in ball 0 b, tubeJacobian lam c e₁ e₂ (s,z) * f (tubePoint c e₁ e₂ s z) := by
  have hr := h.radius.mono hb hbr h.period (h.framed.smooth.of_le (by simp)) h.periodic.1
  change (∫ x in {x | infDist x (range c) < b}, f x) = _
  rw [integral_tube h.framed h.period h.periodic.1 hr f]
  exact setIntegral_prod _ hi

theorem integral_shell_nested (h : IsControlledTube K L ρ lam c e₁ e₂)
    {a b : ℝ} (hb : 0 < b) (hbr : b ≤ ρ) {f : ℝ³ → ℝ}
    (hi : IntegrableOn (fun p ↦ tubeJacobian lam c e₁ e₂ p * f (tubePoint c e₁ e₂ p.1 p.2))
      (Ico 0 L ×ˢ annulus a b)) :
    (∫ x in {x | a < axisDist c x ∧ axisDist c x < b}, f x) =
      ∫ s in Ico 0 L, ∫ z in annulus a b, tubeJacobian lam c e₁ e₂ (s,z) * f (tubePoint c e₁ e₂ s z) := by
  let U := {x | a < axisDist c x}
  let T := {x | axisDist c x < b}
  let V : Set (ℝ × ℝ²) := {p | a < ‖p.2‖}
  let W := (Ico 0 L) ×ˢ ball (0:ℝ²) b
  let g (p : ℝ × ℝ²) := tubeJacobian lam c e₁ e₂ p * f (tubePoint c e₁ e₂ p.1 p.2)
  have hU : MeasurableSet U := (isOpen_lt continuous_const (continuous_axisDist c)).measurableSet
  have hV : MeasurableSet V := (isOpen_lt continuous_const continuous_snd.norm).measurableSet
  have hW : MeasurableSet W := measurableSet_Ico.prod measurableSet_ball
  have he : V ∩ W = Ico 0 L ×ˢ annulus a b := by
    ext p
    change (a < ‖p.2‖ ∧ p.1 ∈ Ico 0 L ∧ p.2 ∈ ball 0 b) ↔
      p.1 ∈ Ico 0 L ∧ a < ‖p.2‖ ∧ ‖p.2‖ < b
    rw [mem_ball_zero_iff]
    tauto
  have H : EqOn (fun p : ℝ × ℝ² ↦
      tubeJacobian lam c e₁ e₂ p * U.indicator f (tubePoint c e₁ e₂ p.1 p.2)) (V.indicator g) W := by
    intro p hp
    have hdz := axisDist_tubePoint h p.1 ((mem_ball_zero_iff.mp hp.2).trans_le hbr)
    change tubeJacobian lam c e₁ e₂ p * U.indicator f (tubePoint c e₁ e₂ p.1 p.2) = V.indicator g p
    by_cases hlt : a < ‖p.2‖
    · rw [indicator_of_mem (show tubePoint c e₁ e₂ p.1 p.2 ∈ U from by simpa only [U,mem_ofPred_eq,hdz] using hlt),
        indicator_of_mem (show p ∈ V from hlt)]
    · rw [indicator_of_notMem (show tubePoint c e₁ e₂ p.1 p.2 ∉ U from by simpa only [U,mem_ofPred_eq,hdz] using hlt),
        indicator_of_notMem (show p ∉ V from hlt),mul_zero]
  have hr := h.radius.mono hb hbr h.period (h.framed.smooth.of_le (by simp)) h.periodic.1
  calc
    _ = ∫ x in T, U.indicator f x := by
      have hTU : T ∩ U = {x | a < axisDist c x ∧ axisDist c x < b} := by
        ext x
        exact and_comm
      rw [setIntegral_indicator hU,hTU]
    _ = ∫ p in W, tubeJacobian lam c e₁ e₂ p * U.indicator f (tubePoint c e₁ e₂ p.1 p.2) :=
      integral_tube h.framed h.period h.periodic.1 hr (U.indicator f)
    _ = ∫ p in W, V.indicator g p := setIntegral_congr_fun hW H
    _ = ∫ p in Ico 0 L ×ˢ annulus a b, g p := by
      rw [setIntegral_indicator hV,inter_comm W V,he]
    _ = _ := setIntegral_prod _ hi

theorem tube_volume_bound (h : IsControlledTube K L ρ lam c e₁ e₂) {b : ℝ}
    (hb : 0 < b) (hbr : b ≤ ρ) :
    volume.real {x | axisDist c x < b} ≤ (3*π/2)*(L*lam*b^2) := by
  let A (p : ℝ × ℝ²) := tubeJacobian lam c e₁ e₂ p
  have hc : Continuous A := tubeJacobian_continuous h.framed
  have hi : IntegrableOn A (Ico 0 L ×ˢ ball 0 b) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  have he := integral_tube_nested h hb hbr (f := fun _ ↦ 1) (by simpa only [mul_one] using hi)
  have hbint (s : ℝ) : IntegrableOn (fun z ↦ A (s,z)) (ball 0 b) :=
    (((hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _))).mono_set ball_subset_closedBall
  have hAint : IntegrableOn (fun s ↦ ∫ z in ball 0 b, A (s,z)) (Ico 0 L) := by
    rw [IntegrableOn, Measure.volume_eq_prod,← Measure.prod_restrict] at hi
    exact hi.integral_prod_left
  rw [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at he
  rw [he]
  simp only [mul_one]
  calc
    _ ≤ ∫ s in Ico 0 L, ((3/2)*lam) * (π*b^2) := by
      apply setIntegral_mono_on hAint (integrable_const _) measurableSet_Ico
      intro s hs
      have hi' : IntegrableOn (fun _ : ℝ² ↦ (3/2)*lam) (ball 0 b) :=
        ((continuousOn_const (c := (3/2)*lam)).integrableOn_compact (isCompact_closedBall (0 : ℝ²) b)).mono_set
          ball_subset_closedBall
      have hh := setIntegral_mono_on (hbint s) hi'
        measurableSet_ball (fun z hz ↦ (tubeJacobian_bounds h (s,z)
          ((mem_ball_zero_iff.mp hz).le.trans hbr)).2)
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,normBall_measureReal b hb.le,mul_comm (π*b^2)] at hh
      exact hh
    _ = _ := by
      rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,Measure.real,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal h.period.le]
      ring

end GPFilament.Exterior
