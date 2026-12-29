/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Integrals
import all GLSolvability.Proof.ModeZero.Real
import GLSolvability.Proof.ModeZero.Kernel

/-! # The phase in mode zero -/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Topology Interval

noncomputable section

namespace GPFilament

open PlanarIntegral
open GLSolvability (modeZeroFlux modeZeroRealSol)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem IsModeSource.nonneg {p q A : ℝ} {f : ℝ → ℝ²} (hf : IsModeSource p q A f) :
    0 ≤ A := by simpa using (norm_nonneg (f 1)).trans (hf.inner 1 ⟨one_pos, le_rfl⟩)

theorem IsModeSource.abs_inner {p q A : ℝ} {f : ℝ → ℝ²} (hf : IsModeSource p q A f)
    (i : Fin 2) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) : |f s i| ≤ A / s :=
  (EuclideanSpace.abs_apply_le_norm _ _).trans (hf.inner s hs)

theorem IsModeSource.continuousOn_component {p q A : ℝ} {f : ℝ → ℝ²} (hf : IsModeSource p q A f)
    (i : Fin 2) : ContinuousOn (fun s => f s i) (Ioi 0) :=
  (EuclideanSpace.proj i).continuous.comp_continuousOn hf.continuousOn

private theorem abs_modeZeroRealSol_le_inner {w f : ℝ → ℝ} (hw : IsVortexProfile w) {A r : ℝ}
    (hA : ∀ s ∈ Ioc (0 : ℝ) 1, |f s| ≤ A / s) (hr : r ∈ Ioc (0 : ℝ) 1) :
    |modeZeroRealSol w f r| ≤ A * r := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := r) (C := A) (f := fun s => (w s ^ 2 * s)⁻¹ * modeZeroFlux w f s) fun s hs => by
      rw [uIoc_of_le hr.1.le] at hs
      rw [Real.norm_eq_abs]
      exact GLSolvability.abs_inv_mul_modeZeroFlux_le hw.toGL hs.1
        (fun t ht => hA t ⟨ht.1, ht.2.trans (hs.2.trans hr.2)⟩)
  simpa only [modeZeroRealSol, Real.norm_eq_abs, sub_zero, abs_of_pos hr.1] using h

/-- Twice-integrated phase estimate at arbitrary nonnegative power, with room for
the two primitives at the zero-power endpoint. -/
theorem zero_phase_estimate {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f u u' : ℝ → ℝ²} {A : ℝ}, IsModeSource p q A f →
      IsRegularMode w 0 1 f u u' → ∃ c : ℝ, ∀ r, 0 < r →
        |u r 0 - c| ≤ C * A * ((1 + r) ^ p * (1 + Real.log (1 + r)) ^ 2) := by
  let k := (w 1 ^ 2)⁻¹
  have hk : 0 ≤ k := by positivity
  refine ⟨1 + k, by positivity, fun {f u u' A} hf hu => ?_⟩
  let F := fun s => f s 0
  let P := modeZeroRealSol w F
  let D := fun s => (w s ^ 2 * s)⁻¹ * modeZeroFlux w F s
  have hA := hf.nonneg
  have hsmall : ∀ s ∈ Ioc (0 : ℝ) 1, |P s| ≤ A * s :=
    fun s hs => abs_modeZeroRealSol_le_inner hw (fun t ht => hf.abs_inner 0 ht) hs
  have hD (s : ℝ) (hs : 0 < s) :=
    hw.toGL.hasDerivAt_modeZeroRealSol (hf.continuousOn_component 0)
      (fun t ht => hf.abs_inner 0 ht) hs
  have hph (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun t => u t 0 - P t) (u' s 0 - D s) s ∧
      HasDerivAt (fun t => u' t 0 - D t)
        (-((s⁻¹ + 2 * (deriv w s / w s)) * (u' s 0 - D s))) s := by
    obtain ⟨hu₁, hu₂⟩ := hu.solution s hs
    obtain ⟨hP, hQ⟩ := hD s hs
    have hu₁' := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hu₁
    have hu₂' := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hu₂
    refine ⟨hu₁'.sub hP, (hu₂'.sub hQ).congr_deriv ?_⟩
    simp [GLSolvability.modeCoupling_apply, F, D]
    ring
  have hproj : (fun r => u r 0) =O[𝓝[>] 0] u :=
    isBigO_of_le _ fun r => by rw [Real.norm_eq_abs]; exact EuclideanSpace.abs_apply_le_norm _ _
  have hP0 : P =O[𝓝[>] 0] (fun r : ℝ => r⁻¹) := by
    refine IsBigO.of_bound A ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    rw [Real.norm_eq_abs, norm_inv, Real.norm_of_nonneg hs.1.le]
    exact (hsmall s ⟨hs.1, hs.2.le⟩).trans
      (mul_le_mul_of_nonneg_left (hs.2.le.trans ((one_le_inv₀ hs.1).mpr hs.2.le)) hA)
  obtain ⟨c, hc⟩ := hw.toGL.exists_const_of_modeZero_phase hph ((hproj.trans hu.origin).sub hP0)
  refine ⟨c, fun r hr => ?_⟩
  have he : u r 0 - c = P r := by
    have := hc (show r ∈ Ioi (0 : ℝ) from hr)
    change u r 0 - P r = c at this
    linarith
  rw [he]
  have hlog (s : ℝ) (hs : 0 ≤ s) : 0 ≤ Real.log (1 + s) := Real.log_nonneg (by linarith)
  have hB (s : ℝ) (hs : 0 ≤ s) : 1 ≤ (1 + s) ^ p * (1 + Real.log (1 + s)) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) hp) (one_le_pow₀ (by linarith [hlog s hs]))
  rcases le_or_gt r 1 with hr1 | hr1
  · refine (hsmall r ⟨hr, hr1⟩).trans ?_
    calc
      A * r ≤ A := mul_le_of_le_one_right hA hr1
      _ ≤ (1 + k) * A := le_mul_of_one_le_left hA (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (hB r hr.le)
  have hcW : ContinuousOn w (Ioi (0 : ℝ)) := hw.continuousOn.mono Ioi_subset_Ici_self
  let G := fun s => w s ^ 2 * s * F s
  have hcG : ContinuousOn G (Ioi 0) := ((hcW.pow 2).mul continuousOn_id).mul (hf.continuousOn_component 0)
  have hG1 : ∀ s, 1 ≤ s → |G s| ≤ A * s ^ (p - 1) := by
    intro s hs
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have hW := pow_le_one₀ (hw.pos hs0).le (hw.lt_one hs0).le (n := 2)
    rw [show G s = w s ^ 2 * s * F s from rfl, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hs0]
    calc
      _ ≤ 1 * s * (A * s ^ (p - 2)) := by gcongr; exact (hf.outer s hs).1
      _ = _ := by
        rw [show p - 2 = p - 1 - 1 by ring, Real.rpow_sub_one hs0.ne']
        field_simp
  have hG0 : ∀ s ∈ Ioc (0 : ℝ) 1, |G s| ≤ A * s ^ (0 : ℝ) := by
    intro s hs
    have hW := pow_le_one₀ (hw.pos hs.1).le (hw.lt_one hs.1).le (n := 2)
    rw [show G s = w s ^ 2 * s * F s from rfl, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hs.1]
    calc
      _ ≤ 1 * s * (A / s) := mul_le_mul
        (mul_le_mul_of_nonneg_right hW hs.1.le) (hf.abs_inner 0 hs) (abs_nonneg _) (by linarith [hs.1])
      _ = _ := by rw [Real.rpow_zero]; field_simp [hs.1.ne']
  have hFlux (s : ℝ) (hs : 1 ≤ s) : |modeZeroFlux w F s| ≤ A * (1 + s ^ p * Real.log s) := by
    change |∫ t in (0 : ℝ)..s, G t| ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_from_zero hcG hA le_rfl one_pos hG0) (intervalIntegrable_of_pos hcG one_pos hs)]
    refine (abs_add_le _ _).trans ?_
    have h₀ := abs_integral_from_zero hA le_rfl ⟨one_pos, le_rfl⟩ hG0
    have h₁ := abs_from_one_power hA hs hG1
    rw [max_eq_left hp] at h₁
    simpa only [Real.one_rpow, mul_one, mul_add] using add_le_add h₀ h₁
  have hDlarge (s : ℝ) (hs : 1 ≤ s) (hsr : s ≤ r) :
      |D s| ≤ A * k * (r ^ p * (1 + Real.log r) * s⁻¹) := by
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have hW : w 1 ≤ w s :=
      hw.toGL.strictMonoOn.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hs0.le) hs
    have hcoeff : (w s ^ 2 * s)⁻¹ ≤ k * s⁻¹ := by
      rw [mul_inv]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by have := hw.pos one_pos; positivity) (pow_le_pow_left₀ (hw.pos one_pos).le hW 2))
        (inv_nonneg.mpr hs0.le)
    have hpow : 1 ≤ r ^ p := Real.one_le_rpow hr1.le hp
    have hterm : 1 + s ^ p * Real.log s ≤ r ^ p * (1 + Real.log r) := by
      rw [mul_add, mul_one]
      exact add_le_add hpow (mul_le_mul (Real.rpow_le_rpow hs0.le hsr hp)
        (Real.log_le_log hs0 hsr) (Real.log_nonneg hs) (Real.rpow_nonneg hr.le _))
    change |(w s ^ 2 * s)⁻¹ * modeZeroFlux w F s| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (w s ^ 2 * s)⁻¹)]
    calc
      _ ≤ (k * s⁻¹) * (A * (1 + s ^ p * Real.log s)) :=
        mul_le_mul hcoeff (hFlux s hs) (abs_nonneg _) (by positivity)
      _ ≤ (k * s⁻¹) * (A * (r ^ p * (1 + Real.log r))) := by gcongr
      _ = _ := by ring
  have hq : ContinuousOn D (Ioi (0 : ℝ)) := fun s hs => (hD s hs).2.continuousAt.continuousWithinAt
  have hq0 : ∀ s ∈ Ioc (0 : ℝ) 1, |D s| ≤ A * s ^ (0 : ℝ) := by
    intro s hs
    rw [Real.rpow_zero, mul_one]
    exact GLSolvability.abs_inv_mul_modeZeroFlux_le hw.toGL hs.1
      (fun t ht => hf.abs_inner 0 ⟨ht.1, ht.2.trans hs.2⟩)
  have hInt : |∫ s in (1 : ℝ)..r, D s| ≤ A * k * (r ^ p * (1 + Real.log r) * Real.log r) := by
    have hi : IntervalIntegrable (fun s : ℝ => s⁻¹) volume 1 r :=
      intervalIntegrable_of_pos (continuousOn_id.inv₀ fun _ hx => hx.ne') one_pos hr1.le
    have he : (∫ s in (1 : ℝ)..r, s⁻¹) = Real.log r := by
      rw [integral_inv (by rw [uIcc_of_le hr1.le]; simp), div_one]
    have hI := norm_integral_le_of_bound hr1.le hi (C := A * k * (r ^ p * (1 + Real.log r)))
      (f := D) fun s hs => by simpa only [mul_assoc] using hDlarge s hs.1.le hs.2
    rw [he] at hI
    exact hI.trans_eq (by ring)
  have hMain : |P r| ≤ A + A * k * (r ^ p * (1 + Real.log r) * Real.log r) := by
    change |∫ s in (0 : ℝ)..r, D s| ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_from_zero hq hA le_rfl one_pos hq0) (intervalIntegrable_of_pos hq one_pos hr1.le)]
    have h₀ := abs_integral_from_zero hA le_rfl ⟨one_pos, le_rfl⟩ hq0
    simp only [Real.one_rpow, mul_one] at h₀
    exact (abs_add_le _ _).trans (add_le_add h₀ hInt)
  have hrp := Real.rpow_le_rpow hr.le (show r ≤ 1 + r by linarith) hp
  have hlogr := Real.log_nonneg hr1.le
  have hlogle := Real.log_le_log hr (show r ≤ 1 + r by linarith)
  have hterms : r ^ p * (1 + Real.log r) * Real.log r ≤ (1 + r) ^ p * (1 + Real.log (1 + r)) ^ 2 := by
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul
      (mul_le_mul hrp (by linarith) (by linarith) (Real.rpow_nonneg (by positivity) _))
      (by linarith) hlogr (by positivity [hlog r hr.le])
  exact hMain.trans (calc
    _ ≤ A * ((1 + r) ^ p * (1 + Real.log (1 + r)) ^ 2)
        + A * k * ((1 + r) ^ p * (1 + Real.log (1 + r)) ^ 2) :=
          add_le_add (le_mul_of_one_le_right hA (hB r hr.le))
            (mul_le_mul_of_nonneg_left hterms (mul_nonneg hA hk))
    _ = _ := by ring)

end GPFilament
