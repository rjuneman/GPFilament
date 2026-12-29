/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscPhaseAnchor

@[expose] public noncomputable section

open MeasureTheory Set Metric Filter Function
open scoped Real ContDiff InnerProductSpace Topology Matrix

namespace GPFilament.DiscPhase

open EuclideanSpace DiscCoercivity

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem radial_diff_inner {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ}
    (hz : ContDiff ℝ 1 z) {c : ℝ} (hc : 0 < c)
    (hwc : ∀ r, 0 < r → r ≤ 1 → c*r ≤ w r) {a R : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hR : 1 ≤ R) :
    |zeroPhase w z 1 - zeroPhase w z a|^2 ≤
      (∫ r in (0:ℝ)..R, phaseMeanDensity w z r) * (c⁻¹^2/(2*a^2)) := by
  have hE : 0 ≤ ∫ r in (0:ℝ)..R, phaseMeanDensity w z r :=
    intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1
  refine (radial_diff hw hz ha ha' hR).trans (mul_le_mul_of_nonneg_left ?_ hE)
  have hw' := hw.continuousOn.mono (show Icc a 1 ⊆ Ici 0 from fun _ hr ↦ ha.le.trans hr.1)
  have hic : ContinuousOn (fun r ↦ (w r^2*r)⁻¹) (Icc a 1) := fun r hr ↦
    (((hw'.pow 2).mul continuousOn_id) r hr).inv₀
      (mul_ne_zero (pow_ne_zero _ (hw.pos (ha.trans_le hr.1)).ne') (ha.trans_le hr.1).ne')
  have hjc : ContinuousOn (fun r : ℝ ↦ (r^3)⁻¹) (Icc a 1) := fun r hr ↦
    (continuousWithinAt_id.pow 3).inv₀ (pow_ne_zero _ (ha.trans_le hr.1).ne')
  have hi := hic.intervalIntegrable_of_Icc (μ := volume) ha'
  have hj := hjc.intervalIntegrable_of_Icc (μ := volume) ha'
  have H := intervalIntegral.integral_mono_on ha' hi (hj.const_mul (c⁻¹^2)) fun r hr ↦ by
    rw [inv_pow,← mul_inv]
    apply inv_anti₀ (by have := ha.trans_le hr.1; positivity)
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg hc.le (ha.trans_le hr.1).le) (hwc r (ha.trans_le hr.1) hr.2) 2)
      (ha.trans_le hr.1).le
    exact (show c^2*r^3 = (c*r)^2*r by ring).trans_le hh
  rw [intervalIntegral.integral_const_mul] at H
  have Hpr (r : ℝ) (hr : r ∈ uIcc a 1) : HasDerivAt (fun t : ℝ ↦ -1/(2*t^2)) ((r^3)⁻¹) r := by
    rw [uIcc_of_le ha'] at hr
    have hr' := ha.trans_le hr.1
    have H := (hasDerivAt_const r (-1:ℝ)).div (((hasDerivAt_id' r).pow 2).const_mul 2)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ hr'.ne'))
    convert H using 1
    norm_num
    field_simp [hr'.ne']
  have HFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt Hpr hj
  rw [HFTC] at H
  refine H.trans ?_
  calc
    _ ≤ c⁻¹^2*(1/(2*a^2)) := mul_le_mul_of_nonneg_left (by
      calc
        _ = 1/(2*a^2)-1/2 := by ring
        _ ≤ _ := sub_le_self _ (by norm_num)) (sq_nonneg _)
    _ = _ := by ring

theorem weighted_zeroPhase_core {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ B ≥ 0, ∀ R ≥ 2, ∀ {z : ℝ² → ℂ}, ContDiff ℝ 1 z → ∀ r ∈ Ioc 0 R,
      (w r*zeroPhase w z r)^2 ≤ B*((1+Real.log R)*splitEnergy w R z + shellMass w R z) := by
  obtain ⟨c,D,hc,h⟩ := hw.toGL.exists_bound_min
  have hwc (r : ℝ) (hr : 1 ≤ r) : c ≤ w r := by
    simpa [min_eq_right hr] using (h r (zero_lt_one.trans_le hr)).1
  have hwc' (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) : c*r ≤ w r := by
    simpa [min_eq_left hr'] using (h r hr).1
  have hD : 0 ≤ D := (hw.pos one_pos).le.trans (by simpa using (h 1 one_pos).2)
  let A := 8/(3*(2*π))
  let C := 2*A+2*c⁻¹^2
  let B := 2*C+D^2*c⁻¹^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,fun R hR z hz r hr ↦ ?_⟩
  let f := zeroPhase w z
  let E := ∫ t in (0:ℝ)..R, phaseMeanDensity w z t
  let M := shellMass w R z
  let l := 1+Real.log R
  let X := l*splitEnergy w R z+M
  have hR₀ : 0 < R := by linarith
  have hl : 1 ≤ l := by dsimp [l]; linarith [Real.log_nonneg (by linarith : 1 ≤ R)]
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg hR₀.le fun t ht ↦
    mul_nonneg (sq_nonneg _) ht.1
  have hM : 0 ≤ M := shellMass_nonneg w R z
  have hEd : E ≤ splitEnergy w R z := by
    unfold E splitEnergy phaseMeanDensity
    apply le_add_of_nonneg_right
    apply integral_nonneg
    intro x
    unfold planarEnergyDensity planarGradSq
    positivity
  have hSN := splitEnergy_nonneg w z hR₀.le
  have hX : 0 ≤ X := add_nonneg (mul_nonneg (zero_le_one.trans hl) hSN) hM
  obtain ⟨s,hs,hS⟩ := choose_anchor hw hz hR
  have hout (r : ℝ) (hr : r ∈ Icc 1 R) : (f r)^2 ≤ C*X := by
    have hdiff : |f r-f s|^2 ≤ E*(c⁻¹^2*l) := by
      have ha (a b : ℝ) (ha : 1 ≤ a) (hb : b ≤ R) (hab : a ≤ b) :
          Real.log (b/a) ≤ l := by
        have ha' := zero_lt_one.trans_le ha
        have hb' := ha'.trans_le hab
        have H : b/a ≤ R := (div_le_iff₀ ha').mpr (hb.trans (le_mul_of_one_le_right hR₀.le ha))
        have := Real.log_le_log (div_pos hb' ha') H
        dsimp [l]
        linarith
      rcases le_total r s with h|h
      · rw [abs_sub_comm]
        exact (radial_diff_outer hw hz hc hwc hr.1 h hs.2).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha r s hr.1 hs.2 h) (sq_nonneg _)) hE)
      · have hs' : 1 ≤ s := by linarith [hs.1]
        exact (radial_diff_outer hw hz hc hwc hs' h hr.2).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha s r hs' hr.2 h) (sq_nonneg _)) hE)
    calc
      _ ≤ 2*(f s)^2 + 2*|f r-f s|^2 := by rw [sq_abs]; nlinarith [sq_nonneg (f r-2*f s)]
      _ ≤ 2*(A*M)+2*(E*(c⁻¹^2*l)) := by gcongr
      _ ≤ _ := by
        have h₁ : M ≤ X := le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hl) hSN)
        have h₂ : E*l ≤ X := (mul_le_mul_of_nonneg_right hEd (zero_le_one.trans hl)).trans
          (by dsimp [X]; rw [mul_comm E] at *; linarith [mul_nonneg (zero_le_one.trans hl) hSN])
        dsimp [C]
        nlinarith [mul_nonneg hA (sub_nonneg.mpr h₁),mul_nonneg (sq_nonneg c⁻¹) (sub_nonneg.mpr h₂)]
  have hw₁ : w r^2 ≤ 1 := by nlinarith [hw.lt_one hr.1,hw.pos hr.1]
  by_cases hr₁ : 1 ≤ r
  · rw [mul_pow]
    refine (mul_le_of_le_one_left (sq_nonneg _) hw₁).trans ((hout r ⟨hr₁,hr.2⟩).trans ?_)
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg c⁻¹)]) hX
  · have hr₁' : r ≤ 1 := le_of_lt (lt_of_not_ge hr₁)
    have hW : w r ≤ D*r := by simpa [min_eq_left hr₁'] using (h r hr.1).2
    have hd := radial_diff_inner hw hz hc hwc' hr.1 hr₁' (show 1 ≤ R by linarith)
    rw [abs_sub_comm] at hd
    have hE' : E ≤ X := hEd.trans (by
      have H := le_mul_of_one_le_left hSN hl
      dsimp [X]
      linarith)
    have hW' := pow_le_pow_left₀ (hw.pos hr.1).le hW 2
    have hdiff : (w r)^2*|f r-f 1|^2 ≤ (D^2*c⁻¹^2/2)*E := by
      refine (mul_le_mul hW' hd (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
      field_simp [hr.1.ne']
      ring
    rw [mul_pow]
    calc
      _ ≤ (w r)^2*(2*(f 1)^2+2*|f r-f 1|^2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [sq_abs]
        nlinarith [sq_nonneg (f r-2*f 1)]
      _ = 2*((w r)^2*(f 1)^2)+2*((w r)^2*|f r-f 1|^2) := by ring
      _ ≤ 2*(f 1)^2+2*((D^2*c⁻¹^2/2)*E) :=
        add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hw₁) (by norm_num))
          (mul_le_mul_of_nonneg_left hdiff (by norm_num))
      _ ≤ 2*(C*X)+2*((D^2*c⁻¹^2/2)*X) := by gcongr; exact hout 1 ⟨le_rfl,by linarith⟩
      _ = _ := by dsimp [B]; ring

theorem coreMass_global {w : ℝ → ℝ} (hw : IsVortexProfile w) {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, ∀ R ≥ 2*p, ∀ {z : ℝ² → ℂ}, ContDiff ℝ 1 z →
      ∫ y in ball (0:ℝ²) p, ‖z y‖^2 ≤
        C*((1+Real.log R)*splitEnergy w R z + shellMass w R z) := by
  obtain ⟨B,hB,h⟩ := weighted_zeroPhase_core hw
  let C := 2*B*π*p^2 + 2*(1+p^2)
  refine ⟨C,fun R hR z hz ↦ ?_⟩
  have hR₂ : 2 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  let E := splitEnergy w R z
  let X := (1+Real.log R)*E+shellMass w R z
  let v := withoutZeroPhase w z
  let W := planarEnergyDensity w v
  have hE : 0 ≤ E := splitEnergy_nonneg w z hR₀.le
  have hX : E ≤ X := by
    have H := le_mul_of_one_le_left hE (show 1 ≤ 1+Real.log R by linarith [Real.log_nonneg (by linarith : 1 ≤ R)])
    exact H.trans (le_add_of_nonneg_right (shellMass_nonneg w R z))
  have hX₀ : 0 ≤ X := hE.trans hX
  have hWi := removed_energy_integrable hw hz hR₀.le
  have hS : ball (0:ℝ²) p ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hWb : ∫ y in ball (0:ℝ²) p,W y ≤ E :=
    (setIntegral_mono_set hWi (.of_forall fun y ↦ by unfold planarEnergyDensity planarGradSq; positivity)
      hS.eventuallySubset).trans (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hR₀.le
        (fun _ hr ↦ mul_nonneg (sq_nonneg _) hr.1)))
  have he (y : ℝ²) (hy : y ∈ ball (0:ℝ²) p) : ‖z y‖^2 ≤ 2*B*X + 2*(1+p^2)*W y := by
    have hy' : ‖y‖ < p := by simpa [mem_ball,dist_zero_right] using hy
    have hW : ‖v y‖^2 ≤ (1+p^2)*W y := by
      have hh : ‖v y‖^2/(1+‖y‖^2) ≤ W y := by
        unfold W planarEnergyDensity planarGradSq
        exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
      have hN : 0 ≤ W y := by unfold W planarEnergyDensity planarGradSq; positivity
      have H := (div_le_iff₀ (by positivity)).mp hh
      rw [mul_comm (1+p^2)]
      exact H.trans (mul_le_mul_of_nonneg_left
        (add_le_add (show (1:ℝ) ≤ 1 from le_rfl) (pow_le_pow_left₀ (norm_nonneg y) hy'.le 2)) hN)
    have hz' : z y = (zeroPhase w z ‖y‖) • phaseField w y + v y := by
      unfold v withoutZeroPhase
      abel
    have H := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ((zeroPhase w z ‖y‖) • phaseField w y) (v y)) 2
    rw [← hz',norm_smul,phaseField,norm_mul,Complex.norm_I,one_mul,← vortex_eq,hw.norm_vortex,Real.norm_eq_abs] at H
    have hx : (w ‖y‖ * zeroPhase w z ‖y‖)^2 ≤ B*X := by
      by_cases h₀ : ‖y‖ = 0
      · simp [h₀,hw.apply_zero,mul_nonneg hB hX₀]
      · exact h R hR₂ hz ‖y‖ ⟨lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀),by linarith⟩
    have hsq : (|zeroPhase w z ‖y‖| * w ‖y‖)^2 = (w ‖y‖ * zeroPhase w z ‖y‖)^2 := by
      rw [mul_pow,sq_abs,mul_comm ((zeroPhase w z ‖y‖)^2),← mul_pow]
    nlinarith only [H,hW,hx,hsq,sq_nonneg (|zeroPhase w z ‖y‖| * w ‖y‖-‖v y‖)]
  have hZi : IntegrableOn (fun y ↦ ‖z y‖^2) (ball (0:ℝ²) p) :=
    continuous_integrable_ball (hz.continuous.norm.pow 2) p
  let : IsFiniteMeasure (volume.restrict (ball (0:ℝ²) p)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have H := setIntegral_mono_on hZi
    ((integrable_const (2*B*X)).add ((hWi.mono_set hS).const_mul (2*(1+p^2)))) isOpen_ball.measurableSet he
  change (∫ y in ball (0:ℝ²) p, ‖z y‖^2) ≤ ∫ y in ball (0:ℝ²) p, 2*B*X+2*(1+p^2)*W y at H
  rw [integral_add (integrable_const _) ((hWi.mono_set hS).const_mul _),integral_const,integral_const_mul,
    smul_eq_mul] at H
  have hVol : volume.real (ball (0:ℝ²) p) = π*p^2 := by
    rw [Measure.real,EuclideanSpace.volume_ball_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hp₀.le,ENNReal.toReal_ofReal Real.pi_pos.le,mul_comm]
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,hVol] at H
  refine H.trans ?_
  change _ ≤ C*X
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hWb.trans hX) (by positivity))).trans_eq (by dsimp [C]; ring)

end GPFilament.DiscPhase
