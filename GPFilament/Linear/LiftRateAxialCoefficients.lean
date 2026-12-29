/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateAxialPhase
import GPFilament.Linear.LiftRateRemainderDecay
public import GPFilament.Linear.StaticLiftTubeJets
public import GPFilament.Linear.StaticLiftChartJets
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.TerminalTubeTimeOps

/-! # Scaled normal and mixed derivatives of the differentiated regular phase -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem normal_time_phase_weighted {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1/4) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) {i j : ℕ} (hi : 1 ≤ i) (hij : i+j ≤ 3) :
    (1+‖y‖)^i*‖tubeJet B.T B.Θ i j 1 s y t‖ ≤ (1+2*max 0 K)^3+8*max 0 K := by
  let r := ‖y‖
  let k := max 0 K
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K H)
  have hk : k = K := max_eq_right hK
  have hk₀ : 0 ≤ k := le_max_left _ _
  have he := H.scales.2.2.2.1
  have hd' := hd.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  by_cases hr : r ≤ 2*B.r₁
  · have hh := H.coreJets i j 1 hij (by decide) s y (mem_closedBall_zero_iff.mpr hr)
    have hm : ‖tubeJet B.T B.Θ i j 1 s y t‖ ≤ 1 := by
      have hh' := (le_max_right _ _).trans hh
      simpa only [show i ≠ 0 by omega,ite_false,le_refl,ite_true] using hh'.trans hsmall
    have hr' : r ≤ 2*k := hr.trans (mul_le_mul_of_nonneg_left
      (H.scales.2.2.2.2.2.2.1.trans (le_max_right _ _)) (by norm_num))
    have hpow : (1+r)^i ≤ (1+2*k)^3 :=
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hr' 1) _).trans
        (pow_le_pow_right₀ (by linarith only [hk₀]) (by omega))
    exact (mul_le_mul hpow hm (norm_nonneg _) (by positivity)).trans (by
      rw [mul_one]; exact le_add_of_nonneg_right (by positivity))
  · have hr' : B.r₁ ≤ r := by linarith only [lt_of_not_ge hr,H.scales.2.2.2.2.2.1]
    have hr₁ := H.scales.2.2.2.2.2.1.trans hr'
    have hr₀ := zero_lt_one.trans_le hr₁
    have hscaled : B.ε*r ≤ 1 := by
      calc
        _ ≤ B.ε*B.R := mul_le_mul_of_nonneg_left hy he.le
        _ = 4*B.d := by rw [FilamentData.R]; field_simp [he.ne']
        _ ≤ 1 := by linarith
    have hh := exterior_phase_rate_jet H hd' hi hij s hr' hy
    have hpow : (1+r)^i ≤ 8*r^i := by
      calc
        _ ≤ (2*r)^i := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by
          rw [mul_pow]
          gcongr
          exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i ≤ 3 by omega)).trans_eq (by norm_num)
    have hbound : r^i*‖tubeJet B.T B.Θ i j 1 s y t‖ ≤ K := by
      by_cases hi₁ : i = 1
      · rw [ite_eq_left hi₁,hi₁] at hh
        rw [hi₁,pow_one]
        have h := StaticLift.weighted_log (mul_pos he hr₀) hscaled
        refine (mul_le_mul_of_nonneg_left hh hr₀.le).trans ?_
        calc
          _ = K*(B.ε*r*(1+|Real.log (B.ε*r)|)) := by ring
          _ ≤ K*1 := mul_le_mul_of_nonneg_left h hK
          _ = _ := mul_one _
      · rw [ite_eq_right hi₁] at hh
        refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hr₀.le _)).trans ?_
        change r^i*((K*B.ε)*r^(1-(i:ℝ))) ≤ K
        rw [← Real.rpow_natCast,mul_left_comm,← Real.rpow_add hr₀]
        have hpow' : (i:ℝ)+(1-i) = 1 := by ring
        rw [hpow',Real.rpow_one,mul_assoc]
        exact (mul_le_mul_of_nonneg_left hscaled hK).trans_eq (mul_one K)
    calc
      _ ≤ (8*r^i)*‖tubeJet B.T B.Θ i j 1 s y t‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ ≤ 8*K := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ ≤ _ := by
        change 8*K ≤ (1+2*k)^3+8*k
        rw [← hk]
        exact le_add_of_nonneg_left (show 0 ≤ (1+2*k)^3 by positivity)

/-- The nonzero normal jets of the time rate under spatial dilation. -/
theorem normal_phase_rate_scaled_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1/4) (hsmall : K*B.ε*|Real.log B.ε| ≤ 1)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) (a : ℝ²) (ha : ‖a‖ ≤ 1) :
    let d := 1+‖y‖
    let M := (1+2*max 0 K)^3+8*max 0 K
    let φ (q : Q) := chartPhaseRate B q.1 q.2 t
    StaticLift.JetAt 2 (StaticLift.normalComponent a φ ∘ StaticLift.dilatedChart d y) (s,0) (4*M/d) := by
  intro d M φ
  have hU : y ∈ ball (0:ℝ²) (8*B.d/B.ε) := mem_ball_zero_iff.mpr
    (gram_scaled_radius H (hd.trans (by norm_num : (1:ℝ)/4 ≤ 1)) hy).2
  have hφ := chartPhaseRate_smooth_slice H
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hd₀ : 0 < d := by dsimp only [d]; positivity
  refine (StaticLift.jetAt_of_normal_mixed isOpen_univ isOpen_ball (mem_univ _) hU hd₀ hM hφ
    (m := 2) (a := a) fun j k hjk ↦ ?_).mono le_rfl ?_
  · change d^(k+1)*‖tubeJet B.T (chartPhaseRate B) (k+1) j 0 s y t‖ ≤ M
    rw [phase_rate_tubeJet H hU]
    exact normal_time_phase_weighted H hd hsmall s hy (by omega) (by omega)
  · exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_of_le_one_right hM ha) hd₀.le) (by positivity)).trans_eq (by ring)

/-- The first material derivative of the logarithmic modulus at exterior points. -/
theorem exterior_modulus_rate_scaled_jet {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : ‖y‖ ≤ B.R) (a : ℝ²) (ha : ‖a‖ ≤ 1) :
    let d := 1+‖y‖
    let M := 8*(max 0 K*(4*(P.factorial:ℝ)*Real.exp 1)+6)*B.ε
    let f (z : Q) := derivWithin (μ z.1 z.2) (Icc 0 B.T) t
    StaticLift.JetAt 2 (f ∘ StaticLift.dilatedChart d y) (s,0) (4*M) ∧
      StaticLift.JetAt 2 (StaticLift.normalComponent a f ∘ StaticLift.dilatedChart d y) (s,0) (4*M/d) := by
  intro d M f
  let U := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hyU : y ∈ U := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],(gram_scaled_radius H hd hy).2⟩
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have he := H.scales.2.2.2.1
  have hK := zero_le_one.trans (gram_background_K H)
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ U) :=
    (LiftBackground.tube_time_jet_smooth hT hU H.tubeSmooth.2.2).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp ↦ ⟨hp,ht⟩)
  refine StaticLift.scaled_value_and_normal hU hyU (by unfold M; positivity) ha hf (fun j i hij ↦ ?_)
  have h := TerminalTube.time_spatial_jet (f := fun p z ↦ μ p.1 z p.2)
    (s := s) hT ht hU (LiftBackground.tube_reorder H.tubeSmooth.2.2) hyU i j
  have heq (u : ℝ) : TerminalTube.timeOp B.T (fun p z ↦ μ p.1 z p.2) (u,t) =
      fun z ↦ f (u,z) := by funext z; rfl
  simp_rw [heq] at h
  rw [← h,← iteratedDerivWithin_one]
  change d^i*‖tubeJet B.T μ i j 1 s y t‖ ≤ M
  have hh := exterior_modulus_rate_jet H hd he₁ hij s hr hy (i := i) (k := j)
  have hpow : d^i ≤ 8*‖y‖^i := by
    calc
      _ ≤ (2*‖y‖)^i := pow_le_pow_left₀ (by dsimp only [d]; positivity) (by dsimp only [d]; linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        gcongr
        exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i ≤ 3 by omega)).trans_eq (by norm_num)
  refine (mul_le_mul hpow hh (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold M
  rw [max_eq_right hK,inv_pow]
  field_simp [hr₀.ne']

end GPFilament.LiftRate

end
