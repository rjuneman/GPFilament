/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalShell
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.RegionalFormCoercivity
import GPFilament.Linear.RegionalDiscCutoff

/-! # The regional estimates for the moving linearised form -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric
open scoped ContDiff InnerProductSpace Real

namespace GPFilament

open Regional DiscCoercivity DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem small_modulus {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4) : ε^(3/4:ℝ) ≤ 1/2 := by
  refine (Real.rpow_le_rpow_of_exponent_ge hε (hε'.trans (by norm_num)) (by norm_num : (1/2:ℝ) ≤ 3/4)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hε').trans_eq (by norm_num)

set_option maxHeartbeats 1500000 in
/-- L7: the zero phase has at most a logarithmic mass in the core (`linear-eq-phasecoremass`). The derivative along the filament enters only far from the core. -/
theorem core_mass {w : ℝ → ℝ} (hw : IsVortexProfile w) {K : ℝ} : ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t → B.d = d →
    B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in Metric.ball (0 : ℝ²) (4 * B.r₁), ‖B.reduced t w h s y‖ ^ 2 ≤
        C * |Real.log B.ε| * (B.transverseEnergy t w h + B.farForm t h) := by
  let P := 4*max 1 |K|
  have hP : 1 ≤ P := by dsimp [P]; linarith [le_max_left (1:ℝ) |K|]
  obtain ⟨Cm,hMass⟩ := disc_coreMass hw hP
  obtain ⟨R₀,hR₀,hI⟩ := splitEnergy_integrable hw
  refine ⟨1,zero_lt_one,?_⟩
  intro d hd
  obtain ⟨Cs,hCs,hShell⟩ := shell_mass hw K hd.1
  let Ld := 2+|Real.log (4*d)|
  let C := (max Cm 0)*(Ld+Cs)
  let ε₀ := min (Real.exp (-1)) (min (1/4) (4*d/(1+max R₀ (2*P))))
  have hden : 0 < 1+max R₀ (2*P) := by linarith [le_max_left R₀ (2*P)]
  have he₀ : 0 < ε₀ := lt_min (Real.exp_pos _) (lt_min (by norm_num) (div_pos (by positivity [hd.1]) hden))
  refine ⟨C,ε₀,he₀,?_⟩
  intro B t H hdB hε h hh
  have he := (scales H).2.1
  have hR := (scales H).2.2.2.1
  have hL := H.scales.1.le
  have hsmall := small_modulus he (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hb : 1+max R₀ (2*P) ≤ B.R := by
    have Hε := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hden] at Hε
    unfold FilamentData.R
    rw [hdB,le_div_iff₀ he,mul_comm]
    exact Hε
  have hb₀ : max R₀ (2*P) ≤ B.R := (le_add_of_nonneg_left zero_le_one).trans hb
  have hRP : 2*P ≤ B.R := (le_max_right _ _).trans hb₀
  have hR₀' : R₀ ≤ B.R := (le_max_left _ _).trans hb₀
  have hRρ : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw hsmall hh.1
  have hzE (s : ℝ) : splitEnergy w B.R (fun y ↦ Z (s,y)) =
      splitEnergy w B.R (B.reduced t w h s) := splitEnergy_agree hR (hZZ s)
  have hEin : IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L := by
    have HH := hI hR₀' hZ B.L hL
    simpa only [hzE] using HH
  obtain ⟨hSi,hS⟩ := hShell H hdB hsmall hh hEin
  let A (s : ℝ) := ∫ y in ball (0:ℝ²) (4*B.r₁), ‖B.reduced t w h s y‖^2
  have hApr : 4*B.r₁ ≤ P := by
    have h := H.scales.2.2.2.2.2.2.1
    dsimp [P]
    linarith [le_max_right (1:ℝ) |K|,le_abs_self K]
  have hPR : P ≤ B.R := by linarith
  have hAA (s : ℝ) : A s = ∫ y in ball (0:ℝ²) (4*B.r₁), ‖Z (s,y)‖^2 := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    exact congrArg (fun z : ℂ ↦ ‖z‖^2)
      (hZZ s (ball_subset_closedBall (ball_subset_ball (hApr.trans hPR) hy))).symm
  have hAi : IntervalIntegrable A volume 0 B.L := by
    rw [funext hAA]
    exact (continuous_ballIntegral (hZ.continuous.norm.pow 2) _).intervalIntegrable _ _
  have hlogε : Real.log B.ε ≤ -1 :=
    (Real.log_le_log he (hε.trans (min_le_left _ _))).trans_eq (Real.log_exp _)
  have hlogA : 1 ≤ |Real.log B.ε| := by rw [abs_of_nonpos (by linarith : Real.log B.ε ≤ 0)]; linarith
  have hlog : 1 + Real.log B.R ≤ Ld * |Real.log B.ε| := by
    unfold FilamentData.R
    rw [hdB,Real.log_div (by positivity [hd.1]) he.ne']
    have hv := mul_le_mul_of_nonneg_left hlogA (show 0 ≤ |Real.log (4*d)| by positivity)
    dsimp only [Ld]
    rw [abs_of_nonpos (by linarith : Real.log B.ε ≤ 0)] at hlogA hv ⊢
    linarith [le_abs_self (Real.log (4*d))]
  have hC₀ : 0 ≤ max Cm 0 := le_max_right _ _
  have hEst (s : ℝ) : A s ≤ max Cm 0 * ((1+Real.log B.R) * splitEnergy w B.R (B.reduced t w h s) +
      shellMass w B.R (B.reduced t w h s)) := by
    let z := B.reduced t w h s
    have hu : ContDiffOn ℝ ∞ z (ball 0 (radius B)) :=
      contDiff_slice_reduced H hw hsmall hh.1 s
    have hRsub : closedBall (0:ℝ²) B.R ⊆ ball 0 (radius B) :=
      fun y hy ↦ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hRρ)
    have hZc : Continuous (fun y ↦ ‖Z (s,y)‖^2) :=
      (hZ.continuous.comp (continuous_const.prodMk continuous_id)).norm.pow 2
    have hPint : IntegrableOn (fun y ↦ ‖Z (s,y)‖^2) (ball (0:ℝ²) P) :=
      (hZc.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℝ²) P)).mono_set ball_subset_closedBall
    have heq : (∫ y in ball (0:ℝ²) P, ‖Z (s,y)‖^2) = ∫ y in ball (0:ℝ²) P, ‖z y‖^2 := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
      exact congrArg (fun v : ℂ ↦ ‖v‖^2) (hZZ s (ball_subset_closedBall (ball_subset_ball hPR hy)))
    have hA := (setIntegral_mono_set hPint (.of_forall fun _ ↦ by positivity)
      (ball_subset_ball hApr).eventuallySubset)
    rw [← hAA s,heq] at hA
    have hB := hMass _ hRP isOpen_ball hRsub (hu.of_le (by simp))
    exact (hA.trans hB).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (mul_nonneg (by linarith [Real.log_nonneg (by linarith : 1 ≤ B.R)]) (splitEnergy_nonneg w z hR.le))
        (shellMass_nonneg w B.R z)))
  have hInt := intervalIntegral.integral_mono_on hL hAi
    (((hEin.const_mul (1+Real.log B.R)).add hSi).const_mul _) (fun s _ ↦ hEst s)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hEin.const_mul (1+Real.log B.R)) hSi,
    intervalIntegral.integral_const_mul] at hInt
  let E := B.transverseEnergy t w h + B.farForm t h
  have hE := add_nonneg (transverseEnergy_nonneg H h) (farForm_nonneg H h)
  have hN : inEnergy B t w h ≤ E := by
    change _ ≤ B.transverseEnergy t w h + B.farForm t h
    rw [transverseEnergy_eq]
    exact le_add_of_nonneg_right (add_nonneg (outEnergy_nonneg B t h) (farForm_nonneg H h)) |>.trans_eq (by ring)
  have HLd : 0 ≤ Ld := by dsimp [Ld]; positivity
  change B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, A s) ≤ _
  calc
    _ ≤ B.ε⁻¹ * _ := mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr he.le)
    _ = max Cm 0 * ((1+Real.log B.R)*inEnergy B t w h +
        B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, shellMass w B.R (B.reduced t w h s)) := by unfold inEnergy; ring
    _ ≤ max Cm 0 * (Ld * |Real.log B.ε| * E + Cs*E) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hlog hN (inEnergy_nonneg H h) (mul_nonneg HLd (abs_nonneg _))) hS) hC₀
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogA hCs) (mul_nonneg hC₀ hE)
      dsimp only [C]
      linarith only [h,show 0 ≤ max Cm 0 * Cs * E by positivity]

/-- L7: Lemma 8.6. The form without the square of the tangential derivative controls the transverse energy up to the fixed-core measurements, and is bounded by it. -/
theorem regional_estimates {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) :
    ∃ κ > 0, ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
        let N := B.transverseEnergy t w h
        let S := B.longForm t h
        let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h
        κ * N - B.ε ^ (1 / 16 : ℝ) * S - C * (B.ε⁻¹ * ∑ j, ∫ s in (0 : ℝ)..B.L, B.coreMoment t w χ h j s ^ 2) - C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 ≤ b - S ∧
          |b - S| ≤ C * N + B.ε ^ (1 / 16 : ℝ) * S + C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 :=
  regional_bounds_of_comparison hw hχ hχ₀ hχ₁ hχ₂ K
    (tube_comparison hw K (core_mass hw))

/-- L7: Lemma 8.6 (`linear-eq-Xcontinuity`, `linear-eq-fixedcorepositive`). The form is continuous in the auxiliary norm, and coercive up to the fixed-core measurements. -/
theorem regional_form {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) :
    ∃ κ > 0, ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
      (∀ {h k : ℝ³ → ℂ}, IsSobolevSmooth h → IsSobolevSmooth k →
        |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h k| ≤ C * √(B.auxEnergy t w h) * √(B.auxEnergy t w k)) ∧
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
        κ * (B.transverseEnergy t w h + B.longForm t h) - C * (B.ε⁻¹ * ∑ j, ∫ s in (0 : ℝ)..B.L, B.coreMoment t w χ h j s ^ 2) - C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 ≤
          movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h :=
  form_bounds_of_comparison hw hχ hχ₀ hχ₁ hχ₂ K
    (tube_comparison hw K (core_mass hw))

end GPFilament

end
