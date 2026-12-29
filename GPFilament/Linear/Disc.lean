/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DiscMoment
public import GPFilament.Linear.DiscSeries
public import GPFilament.Linear.DiscZero

/-! # Uniform coercivity on normal discs -/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff InnerProductSpace

namespace GPFilament

open DiscCoercivity
open EuclideanSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private def discMode (w : ℝ → ℝ) (u : ℝ × ℝ → ℂ) (R : ℝ) (n : ℤ) : ℝ :=
  (∫ r in (0 : ℝ)..R, modeForm w u n r) - R * logDeriv w R * modeMass u n R

private theorem series_discForm {w : ℝ → ℝ} (hw : IsVortexProfile w) {z : ℝ² → ℂ} (hz : ContDiff ℝ 1 z)
    {R : ℝ} (hR : 0 ≤ R) : HasSum (discMode w (slice z) R) ((2 * Real.pi)⁻¹ * discForm w R z) := by
  have hD := (series_form hw hz hR).2
  have hB := hasSum_mass (slice_smooth hz).continuous R
  have hform := (densities_continuous hw hz).1
  have hd : (2 * Real.pi)⁻¹ * (∫ y in ball (0 : ℝ²) R, planarFormDensity w z y) =
      ∫ r in (0 : ℝ)..R, r * DiscCoercivity.average (polarForm w (slice z) r) := by
    rw [integral_ball_average hR (continuous_integrable_ball hform R),← mul_assoc,inv_mul_cancel₀ period_pos.ne',one_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le hR
    intro r hr
    have h : (∫ t in -Real.pi..Real.pi, planarFormDensity w z (polar r t)) =
        ∫ t in -Real.pi..Real.pi, polarForm w (slice z) r t :=
      intervalIntegral.integral_congr fun t _ ↦ (densities_polar (w := w) (t := t) hr.1 (hz.differentiable (by simp) _)).1
    simp only [DiscCoercivity.average,h]
  have hb : DiscCoercivity.average (fun t ↦ ‖slice z (R,t)‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, ‖z (polar R t)‖ ^ 2 := by
    simp only [DiscCoercivity.average,norm_slice,smul_eq_mul]
    congr 1
    have hper : Function.Periodic (fun t ↦ ‖z (polar R t)‖ ^ 2) (2 * Real.pi) := by
      intro t
      simp [polar,Real.sin_add_two_pi,Real.cos_add_two_pi]
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring,zero_add] at h
  have he : (2 * Real.pi)⁻¹ * discForm w R z =
      (∫ r in (0 : ℝ)..R, r * DiscCoercivity.average (polarForm w (slice z) r)) -
        (R * logDeriv w R) * DiscCoercivity.average (fun t ↦ ‖slice z (R,t)‖ ^ 2) := by
    rw [← hd,hb,discForm]
    ring
  rw [he]
  exact hD.sub (hB.mul_left (R * logDeriv w R))

set_option maxHeartbeats 1300000 in
/-- L2 (Lemmas 8.1 and 8.2): on large discs the form controls the zero phase by its own energy and the rest of the field in the norm of `𝓗_W`, up to
the measurements of the two translations. The constants do not depend on the radius. -/
theorem disc_coercivity {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) :
    ∃ κ > 0, ∃ C R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U → ContDiffOn ℝ 1 z U →
      2 * Real.pi * (∫ r in (0 : ℝ)..R, (w r * deriv (zeroPhase w z) r) ^ 2 * r) +
          κ * ∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y ≤
        discForm w R z + C * ∑ j, cutoffMoment w χ R z j ^ 2 := by
  obtain ⟨κ₁,hκ₁,C,R₁,hR₁,hBlock⟩ := planar_coercivity hw hχ hχ₀ hχ₁ hχ₂
  obtain ⟨C₀,hAmplitude⟩ := amplitude_coercivity hw
  let B := max C₀ 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  let κ := min κ₁ (1 / (2 * B))
  have hκ : 0 < κ := lt_min hκ₁ (by positivity)
  have hκb : κ ≤ κ₁ := min_le_left _ _
  have hκa : κ * (2 * B) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * B)).1 (min_le_right _ _)
  refine ⟨κ,hκ,C / Real.pi,max R₁ 3,hR₁.trans_le (le_max_left _ _),?_⟩
  intro R hR U z hU hball hz
  have hRR : R₁ ≤ R := (le_max_left _ _).trans hR
  have hR₃ : 3 ≤ R := (le_max_right _ _).trans hR
  have hR₀ := hR₁.trans_le hRR
  obtain ⟨Z,hZ,hZZ⟩ := exists_extension hR₀ hU hball hz
  obtain ⟨hZD,hZM,hZE,hZP⟩ := forms_agree (w := w) (χ := χ) hR₀ hZZ
  simp_rw [← hZD,← hZM,← hZE,← hZP]
  let u := slice Z
  let v := removeMean u
  let E (n : ℤ) := ∫ r in (0 : ℝ)..R, modeEnergy w v n r
  let D := discMode w u R
  let P := ∫ r in (0 : ℝ)..R, phaseMeanDensity w Z r
  let A := ∫ r in (0 : ℝ)..R, amplitudeMeanDensity w (meanAmplitude u) r
  let M (j : Fin 2) := blockMoment w χ (alpha u 0 j) (beta u 0 j) R
  have hu : ContDiff ℝ 1 u := slice_smooth hZ
  have hDI (n : ℤ) : IntervalIntegrable (modeForm w u n) volume 0 R := (series_form hw hZ hR₀.le).1 n
  have hEI (n : ℤ) : IntervalIntegrable (modeEnergy w v n) volume 0 R := (series_energy hw hZ hR₀.le).1 n
  have hS_D := hasSum_pairs (series_discForm hw hZ hR₀.le)
  have hS_E := hasSum_pairs (series_energy hw hZ hR₀.le).2
  have hS_M : HasSum (fun n : ℕ ↦ if n = 0 then C * (∑ j, M j ^ 2) / 2 else 0)
      (C * (∑ j, M j ^ 2) / 2) := by
    exact hasSum_ite_eq 0 _
  have hsum : κ * (((2 * Real.pi)⁻¹ * ∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w Z) y) - E 0) ≤
      ((2 * Real.pi)⁻¹ * discForm w R Z - D 0) + C * (∑ j, M j ^ 2) / 2 := by
    have hS_E' := hS_E.mul_left κ
    have hS_D' := hS_D.add hS_M
    rw [← hS_E'.tsum_eq,← hS_D'.tsum_eq]
    refine hS_E'.summable.tsum_le_tsum (fun n ↦ ?_) hS_D'.summable
    have hα (j : Fin 2) := alpha_smooth hu n j
    have hβ (j : Fin 2) := beta_smooth hu n j
    have h₁ (j : Fin 2) : ∃ B, ∀ r ∈ Ioc 0 R, |alpha u n j r - beta u n j r| ≤ B * r :=
      origin_linear_bound ((hα j).sub (hβ j)) (sub_eq_zero.mpr (block_origin Z n j).1)
    have h₂ (j : Fin 2) (hn : n + 1 ≠ 1) : ∃ B, ∀ r ∈ Ioc 0 R, |alpha u n j r| ≤ B * r :=
      origin_linear_bound (hα j) ((block_origin Z n j).2 (by omega))
    have hL (j : Fin 2) := hBlock R hRR (n + 1) (by omega) (hα j) (hβ j) (h₁ j) (h₂ j)
    have hBD (j : Fin 2) : IntervalIntegrable (blockDensity w (n + 1) (alpha u n j) (beta u n j)) volume 0 R := by
      obtain ⟨_,h₁',h₂'⟩ := PlanarCoercivity.origin_bound (h₁ j) (h₂ j)
      exact (planar_kernel hw (show 1 ≤ n + 1 by omega) hR₀ (hα j) (hβ j) h₁' h₂').1
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    have hePair : E ((n : ℤ) + 1) + E (-((n : ℤ) + 1)) =
        ((∫ r in (0 : ℝ)..R, blockEnergy w (n + 1) (alpha u n 0) (beta u n 0) r) +
          ∫ r in (0 : ℝ)..R, blockEnergy w (n + 1) (alpha u n 1) (beta u n 1) r) / 2 := by
      unfold E
      rw [← intervalIntegral.integral_add (hEI _) (hEI _),← intervalIntegral.integral_add (hL 0).1 (hL 1).1,
        ← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      intro r _
      simp only [v,mode_energy_removeMean hn hu.continuous,mode_energy_removeMean (neg_ne_zero.mpr hn) hu.continuous]
      simpa only [Fin.sum_univ_two] using pair_energy hu w n r
    have hdPair : D ((n : ℤ) + 1) + D (-((n : ℤ) + 1)) =
        (discBlock w (n + 1) (alpha u n 0) (beta u n 0) R +
          discBlock w (n + 1) (alpha u n 1) (beta u n 1) R) / 2 := by
      have h := pair_disc hu (hDI ((n : ℤ) + 1)) (hDI (-((n : ℤ) + 1))) hBD
      simp only [D,discMode,Fin.sum_univ_two] at h ⊢
      linarith
    change κ * (E ((n : ℤ) + 1) + E (-((n : ℤ) + 1))) ≤
      D ((n : ℤ) + 1) + D (-((n : ℤ) + 1)) + (if n = 0 then C * (∑ j, M j ^ 2) / 2 else 0)
    have he₀ : 0 ≤ E ((n : ℤ) + 1) + E (-((n : ℤ) + 1)) :=
      add_nonneg (intervalIntegral.integral_nonneg hR₀.le (fun _ hr ↦ mode_energy_nonneg w v _ hr.1))
        (intervalIntegral.integral_nonneg hR₀.le (fun _ hr ↦ mode_energy_nonneg w v _ hr.1))
    refine (mul_le_mul_of_nonneg_right hκb he₀).trans ?_
    rw [hePair,hdPair]
    have hh := add_le_add (hL 0).2 (hL 1).2
    by_cases hn' : n = 0
    · subst n
      simp only [Nat.zero_add,ite_true,Fin.sum_univ_two,M] at hh ⊢
      linarith
    · have hnot : n + 1 ≠ 1 := by omega
      simp only [ite_eq_right hn',ite_eq_right hnot,add_zero] at hh ⊢
      linarith
  obtain ⟨_,hAI,hmean⟩ := mean_disc_identity hw hZ hR₀ (hDI 0)
  have hD0 : D 0 = P + A := hmean
  have ha := meanAmplitude_smooth hu
  have ha₀ : meanAmplitude u 0 = 0 := (mean_origin Z).2
  have hAmp₂ := hAmplitude R hR₃ ha ha₀
  have hAi := amplitude_left_integrable hw ha ha₀ hR₀.le
  have hA₀ : 0 ≤ A := by
    apply intervalIntegral.integral_nonneg hR₀.le
    intro r hr
    have hr₀ := hr.1
    unfold amplitudeMeanDensity
    positivity
  have hE0 : E 0 ≤ (2 * B) * A := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show 2 * C₀ ≤ 2 * B by dsimp [B]; linarith [le_max_left C₀ 1]) hA₀)
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hR₀.le (hEI 0) (hAi.const_mul 2)
      (fun r hr ↦ mean_energy_bound hw hu hr.1)
    rw [intervalIntegral.integral_const_mul] at h
    change E 0 ≤ _ at h
    change _ ≤ C₀ * A at hAmp₂
    linarith
  have hE0' : κ * E 0 ≤ A := (mul_le_mul_of_nonneg_left hE0 hκ.le).trans (by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hA₀ hκa)
  have hMS : (∑ j, cutoffMoment w χ R Z j ^ 2) = Real.pi ^ 2 * (∑ j, M j ^ 2) := by
    obtain ⟨h₀,h₁⟩ := translation_moments hw hχ hZ.continuous hR₀.le
    rw [Fin.sum_univ_two,Fin.sum_univ_two,h₀,h₁]
    dsimp [M,u]
    ring
  rw [hMS]
  let T := ∫ y in ball (0 : ℝ²) R, planarEnergyDensity w (withoutZeroPhase w Z) y
  change 2 * Real.pi * P + κ * T ≤ _
  have hc : (C / Real.pi) * (Real.pi ^ 2 * ∑ j, M j ^ 2) = Real.pi * C * ∑ j, M j ^ 2 := by
    field_simp [Real.pi_pos.ne']
  rw [hc]
  have hn : κ * ((2 * Real.pi)⁻¹ * T) + P ≤
      (2 * Real.pi)⁻¹ * discForm w R Z + (C * ∑ j, M j ^ 2) / 2 := by
    change κ * ((2 * Real.pi)⁻¹ * T - E 0) ≤ (2 * Real.pi)⁻¹ * discForm w R Z - D 0 +
      (C * ∑ j, M j ^ 2) / 2 at hsum
    rw [hD0] at hsum
    linarith only [hsum,hE0']
  calc
    _ = (2 * Real.pi) * (κ * ((2 * Real.pi)⁻¹ * T) + P) := by
      field_simp [Real.pi_pos.ne']
      ring
    _ ≤ (2 * Real.pi) * ((2 * Real.pi)⁻¹ * discForm w R Z + (C * ∑ j, M j ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hn period_pos.le
    _ = _ := by
      field_simp [Real.pi_pos.ne']

end GPFilament
