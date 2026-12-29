/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Angular
public import GPFilament.Planar.CoreEstimate
import GLSolvability.Proof.Fourier.ModeODE
import GLSolvability.Proof.Fourier.Reduction
import GLSolvability.Proof.Kernel
import GLSolvability.Proof.Profile.Estimates

/-! # The angular coefficients of a planar solution -/

@[expose] public section

open MeasureTheory Set Asymptotics Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The projection on a single real block, with the circle mean in mode zero. -/
def planarModeCoeff (q : ℝ² → ℂ) (k : ℕ) (l : ModeType) : ℝ → ℝ² :=
  if k = 0 then modeZeroCoeff q else modeCoeff q k l

/-- Uniform circle bounds control the norm of the modal coefficient. -/
theorem norm_planarModeCoeff_le {q : ℝ² → ℂ} {M r : ℝ} (hM : 0 ≤ M)
    (hq : ∀ θ, ‖q (EuclideanSpace.polar r θ)‖ ≤ M) (k : ℕ) (l : ModeType) :
    ‖planarModeCoeff q k l r‖ ≤ 4 * M := by
  by_cases hk : k = 0
  · rw [planarModeCoeff, ite_eq_left hk]
    exact (norm_modeZeroCoeff_le_of_circle hq).trans (by linarith)
  · rw [planarModeCoeff, ite_eq_right hk]
    exact norm_modeCoeff_le_of_circle hq k l

private theorem exists_psi_inner_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {φ : ℝ² → ℂ}
    (hφ : Continuous φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ², 0 < ‖x‖ → ‖x‖ ≤ 1 → ‖psi w φ x‖ ≤ C / ‖x‖ := by
  obtain ⟨c, _, hc, hcw⟩ := hw.toGL.exists_bound_min
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ²) 1).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max B 0 / c, div_nonneg (le_max_right ..) hc.le, fun x hx hx₁ => ?_⟩
  have hw₀ := hw.pos hx
  have hwc := (hcw ‖x‖ hx).1
  rw [min_eq_left hx₁] at hwc
  rw [psi, norm_div, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq (norm_pos_iff.mp hx)]
  calc
    _ ≤ max B 0 / w ‖x‖ := div_le_div_of_nonneg_right
      ((hB x (mem_closedBall_zero_iff.mpr hx₁)).trans (le_max_left ..)) hw₀.le
    _ ≤ max B 0 / (c * ‖x‖) := div_le_div_of_nonneg_left (le_max_right ..) (mul_pos hc hx) hwc
    _ = _ := by rw [div_div]

/-- Every angular block of a smooth low-growth planar solution is a regular mode. -/
theorem isRegularMode_planarModeCoeff {w : ℝ → ℝ} (hw : IsVortexProfile w) {φ h : ℝ² → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (he : ∀ x, linearizedOp w φ x = h x) (hlo : HasLowGrowth w φ)
    (k : ℕ) (l : ModeType) :
    IsRegularMode w k (if k = 0 then 1 else l.sign) (planarModeCoeff (psi w h) k l)
      (planarModeCoeff (psi w φ) k l) (planarModeCoeff (radialDeriv (psi w φ)) k l) := by
  let ψ := psi w φ
  have hψ x (hx : ‖x‖ ∈ Ioi (0 : ℝ)) : ContDiffAt ℝ 2 ψ x :=
    hw.toGL.contDiffAt_psi (norm_pos_iff.mp hx) (hφ.contDiffAt.of_le (by simp))
  have hred x (hx : ‖x‖ ∈ Ioi (0 : ℝ)) :
      reducedOp (fun r => deriv w r / w r) (fun r => w r ^ 2) ψ x = psi w h x :=
    (linearizedOp_eq_iff hw.toGL (norm_pos_iff.mp hx) (hφ.contDiffAt.of_le (by simp))).mp (he x)
  refine ⟨?_, ?_, ?_⟩
  · by_cases hk : k = 0
    · subst k
      simp only [planarModeCoeff, ite_true]
      exact fun _ hr => hasDerivAt_modeZeroCoeff_of_reducedOp isOpen_Ioi subset_rfl hψ hred hr
    · simp only [planarModeCoeff, ite_eq_right hk]
      exact fun _ hr => hasDerivAt_modeCoeff_of_reducedOp isOpen_Ioi subset_rfl hψ hred k l hr
  · obtain ⟨C, hC, hc⟩ := exists_psi_inner_bound hw hφ.continuous
    refine IsBigO.of_bound (4 * C) ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    have hcircle (t : ℝ) : ‖ψ (EuclideanSpace.polar r t)‖ ≤ C / r := by
      have he := EuclideanSpace.norm_polar_of_pos hr.1 t
      have h := hc (EuclideanSpace.polar r t) (he.symm ▸ hr.1) (he.symm ▸ hr.2.le)
      rwa [he] at h
    have h := norm_planarModeCoeff_le (div_nonneg hC hr.1.le) hcircle k l
    rw [norm_inv, Real.norm_of_nonneg hr.1.le]
    exact h.trans_eq (by ring)
  · obtain ⟨M, hM⟩ := hlo
    refine IsBigO.of_bound (8 * |M|) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr₀ := zero_lt_one.trans_le hr
    have hnorm t : ‖ψ (EuclideanSpace.polar r t)‖ ≤ 2 * |M| * r := by
      have ht := hM (EuclideanSpace.polar r t) (by rwa [EuclideanSpace.norm_polar_of_pos hr₀])
      rw [EuclideanSpace.norm_polar_of_pos hr₀] at ht
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
        nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_right (le_abs_self M) hr₀.le,
          mul_le_mul_of_nonneg_left hr (abs_nonneg M), le_abs_self M])
    rw [Real.norm_of_nonneg hr₀.le]
    exact (norm_planarModeCoeff_le (by positivity) hnorm k l).trans_eq (by ring)

theorem continuousOn_planarModeCoeff {q : ℝ² → ℂ} (hq : ContinuousOn q {0}ᶜ)
    (k : ℕ) (l : ModeType) : ContinuousOn (planarModeCoeff q k l) (Ioi 0) := by
  have hp : Continuous (fun z : Ioi (0 : ℝ) × ℝ => EuclideanSpace.polar (z.1 : ℝ) z.2) :=
    EuclideanSpace.continuous_polar.comp (continuous_subtypeVal.comp continuous_fst |>.prodMk continuous_snd)
  have hP (z : Ioi (0 : ℝ) × ℝ) : EuclideanSpace.polar (z.1 : ℝ) z.2 ∈ ({0}ᶜ : Set ℝ²) :=
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rw [EuclideanSpace.norm_polar_of_pos z.1.2]; exact z.1.2))
  have hqp : Continuous (fun z : Ioi (0 : ℝ) × ℝ => q (EuclideanSpace.polar (z.1 : ℝ) z.2)) :=
    continuousOn_univ.mp (hq.comp hp.continuousOn (fun z _ => hP z))
  have hI (p : ℂ → ℝ) (c : ℝ → ℝ) (hp : Continuous p) (hc : Continuous c) (a : ℝ) :
      Continuous (fun r : Ioi (0 : ℝ) =>
        a * ∫ t in -Real.pi..Real.pi, p (q (EuclideanSpace.polar (r : ℝ) t)) * c t) :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (r : Ioi (0 : ℝ)) t => p (q (EuclideanSpace.polar (r : ℝ) t)) * c t)
      ((hp.comp hqp).mul (hc.comp continuous_snd)) (-Real.pi) Real.pi)
  have hpair {a b : Ioi (0 : ℝ) → ℝ} (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun t => (!₂[a t, b t] : ℝ²)) := by
    have h : Continuous (fun t => ![a t, b t]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact ha
      · exact hb
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp h
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  by_cases hk : k = 0
  · rw [planarModeCoeff, ite_eq_left hk]
    exact hpair (by simpa only [mul_one] using hI _ (fun _ => 1) Complex.continuous_re continuous_const _)
      (by simpa only [mul_one] using hI _ (fun _ => 1) Complex.continuous_im continuous_const _)
  · rw [planarModeCoeff, ite_eq_right hk]
    have hcos : Continuous (fun t : ℝ => Real.cos ((k : ℝ) * t)) := by fun_prop
    have hsin : Continuous (fun t : ℝ => Real.sin ((k : ℝ) * t)) := by fun_prop
    cases l
    · exact hpair (hI _ _ Complex.continuous_re hcos _) (hI _ _ Complex.continuous_im hsin _)
    · exact hpair (hI _ _ Complex.continuous_re hsin _) (hI _ _ Complex.continuous_im hcos _)

theorem exists_trig_mode_bound {ψ : ℝ² → ℂ} {n : ℕ} {r : ℝ}
    {M₁ M₂ : ℝ} (h₁ : ContDiff ℝ n (fun t => (ψ (EuclideanSpace.polar r t)).re))
    (h₂ : ContDiff ℝ n (fun t => (ψ (EuclideanSpace.polar r t)).im))
    (hb₁ : ∀ t, |iteratedDeriv n (fun t => (ψ (EuclideanSpace.polar r t)).re) t| ≤ M₁)
    (hb₂ : ∀ t, |iteratedDeriv n (fun t => (ψ (EuclideanSpace.polar r t)).im) t| ≤ M₂)
    {k : ℕ} (hk : 1 ≤ k) (l : ModeType) :
    |planarModeCoeff ψ k l r 0| ≤ 2 * M₁ / (k : ℝ) ^ n ∧
      |planarModeCoeff ψ k l r 1| ≤ 2 * M₂ / (k : ℝ) ^ n := by
  obtain ⟨hc₁, hs₁⟩ := abs_trigCoeff_le_of_iteratedDeriv h₁
    (periodic_comp_polar (fun y => (ψ y).re) r) hk (fun t _ => hb₁ t)
  obtain ⟨hc₂, hs₂⟩ := abs_trigCoeff_le_of_iteratedDeriv h₂
    (periodic_comp_polar (fun y => (ψ y).im) r) hk (fun t _ => hb₂ t)
  have hk₀ : k ≠ 0 := by omega
  cases l
  · exact ⟨by simpa [planarModeCoeff, hk₀, modeCoeff] using hc₁,
      by simpa [planarModeCoeff, hk₀, modeCoeff] using hs₂⟩
  · exact ⟨by simpa [planarModeCoeff, hk₀, modeCoeff] using hs₁,
      by simpa [planarModeCoeff, hk₀, modeCoeff] using hc₂⟩

/-- In the exterior, the two weights on the source yield the corresponding
weights and arbitrary available Fourier decay on each positive mode. -/
theorem exists_exterior_planar_mode_source_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ² → ℂ} {A a b : ℝ}, ContDiff ℝ ∞ h → HasOrder w n A a b 0 h →
      ∀ {k : ℕ}, 1 ≤ k → ∀ (l : ModeType) {r : ℝ}, 1 ≤ r →
        |planarModeCoeff (psi w h) k l r 0| ≤ C * A / (k : ℝ) ^ n * r ^ a ∧
        |planarModeCoeff (psi w h) k l r 1| ≤ C * A / (k : ℝ) ^ n * r ^ b := by
  obtain ⟨D, hD, hpolar⟩ := exists_polar_iteratedDeriv_bound n
  refine ⟨2 * D, by positivity, fun {h A a b} hh ho k hk l r hr => ?_⟩
  let ψ := psi w h
  let U : Set ℝ² := {0}ᶜ
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hψ := contDiffOn_psi_smooth hw hh
  have hr₀ := zero_lt_one.trans_le hr
  have hp (t : ℝ) : EuclideanSpace.polar r t ∈ U :=
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [EuclideanSpace.norm_polar_of_pos hr₀]))
  have hre : ContDiffOn ℝ ∞ (fun x => (ψ x).re) U := Complex.reCLM.contDiff.comp_contDiffOn hψ
  have him : ContDiffOn ℝ ∞ (fun x => (ψ x).im) U := Complex.imCLM.contDiff.comp_contDiffOn hψ
  have hpol := EuclideanSpace.contDiff_polar_angular r
  have hrc : ContDiff ℝ n (fun t => (ψ (EuclideanSpace.polar r t)).re) := by
    rw [← contDiffOn_univ]
    exact (hre.of_le (by simp)).comp (hpol.of_le (by simp)).contDiffOn (fun t _ => hp t)
  have hic : ContDiff ℝ n (fun t => (ψ (EuclideanSpace.polar r t)).im) := by
    rw [← contDiffOn_univ]
    exact (him.of_le (by simp)).comp (hpol.of_le (by simp)).contDiffOn (fun t _ => hp t)
  have hb₁ j (hj : j ≤ n) t : ‖iteratedFDeriv ℝ j (fun x => (ψ x).re) (EuclideanSpace.polar r t)‖ *
      r ^ j ≤ A * r ^ a := by
    have h := ho.phase j hj (EuclideanSpace.polar r t) (by rwa [EuclideanSpace.norm_polar_of_pos hr₀])
    rw [EuclideanSpace.norm_polar_of_pos hr₀, pow_zero, mul_one] at h
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg hr₀.le _)).trans_eq (by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr₀, sub_add_cancel])
  have hb₂ j (hj : j ≤ n) t : ‖iteratedFDeriv ℝ j (fun x => (ψ x).im) (EuclideanSpace.polar r t)‖ *
      r ^ j ≤ A * r ^ b := by
    have h := ho.amplitude j hj (EuclideanSpace.polar r t) (by rwa [EuclideanSpace.norm_polar_of_pos hr₀])
    rw [EuclideanSpace.norm_polar_of_pos hr₀, pow_zero, mul_one] at h
    exact (mul_le_mul_of_nonneg_right h (pow_nonneg hr₀.le _)).trans_eq (by
      rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr₀, sub_add_cancel])
  obtain ⟨h₁, h₂⟩ := exists_trig_mode_bound hrc hic
    (fun t => by simpa only [Real.norm_eq_abs] using hpolar hU (hre.of_le (by simp)) hr₀ hp hb₁ t)
    (fun t => by simpa only [Real.norm_eq_abs] using hpolar hU (him.of_le (by simp)) hr₀ hp hb₂ t) hk l
  exact ⟨h₁.trans_eq (by ring), h₂.trans_eq (by ring)⟩

private theorem angularMode_psi_shift {w : ℝ → ℝ} {h : ℝ² → ℂ} {r : ℝ} (hr : 0 < r) (j : ℤ) :
    angularMode (psi w h) j r = (Complex.I * (w r : ℂ))⁻¹ * angularMode h (j + 1) r := by
  have he (t : ℝ) : frequency (-j) t * psi w h (EuclideanSpace.polar r t) =
      (Complex.I * (w r : ℂ))⁻¹ * (frequency (-(j + 1)) t * h (EuclideanSpace.polar r t)) := by
    rw [psi, vortex_polar w hr, div_eq_mul_inv,
      show Complex.I * (↑(w r) * Complex.exp (↑t * Complex.I)) =
        (Complex.I * ↑(w r)) * Complex.exp (↑t * Complex.I) by ring, mul_inv_rev, ← Complex.exp_neg]
    unfold frequency
    have hfreq : Complex.exp (↑(-j) * ↑t * Complex.I) * Complex.exp (-(↑t * Complex.I)) =
        Complex.exp (↑(-(j + 1)) * ↑t * Complex.I) := by
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    linear_combination (Complex.I * ↑(w r))⁻¹ * h (EuclideanSpace.polar r t) * hfreq
  simp_rw [angularMode, fourierCoeffOn_eq_integral_frequency, he, intervalIntegral.integral_const_mul,
    Complex.real_smul, mul_left_comm]

private theorem norm_modeCoeff_le_angularModes {ψ : ℝ² → ℂ} {k : ℕ} (hk : 1 ≤ k) (l : ModeType)
    {r : ℝ} (hr : 0 < r) (hψ : ContinuousOn ψ (sphere 0 r)) :
    ‖planarModeCoeff ψ k l r‖ ≤ 2 * (‖angularMode ψ k r‖ + ‖angularMode ψ (-k) r‖) := by
  obtain ⟨h₁, h₂⟩ := modeCoeff_eq_angularMode hr hψ hk
  rw [planarModeCoeff, ite_eq_right (by omega : k ≠ 0)]
  refine (EuclideanSpace.norm_le_abs_add_abs _).trans ?_
  cases l
  · rw [h₁]
    exact (add_le_add (by simpa using (Complex.abs_re_le_norm _).trans (norm_add_le ..))
      (by simpa using (Complex.abs_re_le_norm _).trans (norm_sub_le ..))).trans_eq (by ring)
  · rw [h₂]
    exact (add_le_add (by simpa using (Complex.abs_im_le_norm _).trans ((norm_sub_le ..).trans_eq (add_comm _ _)))
      (by simpa using (Complex.abs_im_le_norm _).trans (norm_add_le ..))).trans_eq (by ring)

private theorem exists_inner_planar_mode_source_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ² → ℂ} {A a b : ℝ}, ContDiff ℝ ∞ h → HasOrder w n A a b 0 h →
      ∀ k (l : ModeType) {r : ℝ}, 0 < r → r ≤ 1 →
        ‖planarModeCoeff (psi w h) k l r‖ ≤ (C * A / (max 1 (k : ℝ)) ^ n) / r := by
  obtain ⟨c, _, hc, hcw⟩ := hw.toGL.exists_bound_min
  obtain ⟨D, hD, hderiv⟩ := exists_polar_iteratedDeriv_bound n
  let C := max (4 / c) (4 * (2 : ℝ) ^ n * D / c)
  refine ⟨C, (by positivity : 0 ≤ 4 / c).trans (le_max_left ..), fun {h A a b} hh ho k l r hr hr₁ => ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  have hwr := (hcw r hr).1
  rw [min_eq_left hr₁] at hwr
  have hwr₀ := hw.pos hr
  have hp t : ‖EuclideanSpace.polar r t‖ = r := EuclideanSpace.norm_polar_of_pos hr t
  have hnorm t : ‖psi w h (EuclideanSpace.polar r t)‖ ≤ A / (c * r) := by
    have h := ho.core 0 (Nat.zero_le _) (EuclideanSpace.polar r t) (by rw [hp]; linarith)
    rw [norm_iteratedFDeriv_zero] at h
    have hz : EuclideanSpace.polar r t ≠ 0 := norm_pos_iff.mp (by rwa [hp])
    rw [psi, norm_div, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq hz, hp]
    exact (div_le_div_of_nonneg_right h hwr₀.le).trans (div_le_div_of_nonneg_left hA (mul_pos hc hr) hwr)
  rcases le_or_gt k 1 with hk | hk
  · have hm : max 1 (k : ℝ) = 1 := max_eq_left (by exact_mod_cast hk)
    rw [hm, one_pow, div_one]
    exact (norm_planarModeCoeff_le (div_nonneg hA (by positivity)) hnorm k l).trans (by
      rw [show 4 * (A / (c * r)) = (4 / c) * A / r by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hA) hr.le)
  · have hk₁ : 1 ≤ k := hk.le
    have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk₁
    have hk₀ : (0 : ℝ) < k := one_pos.trans_le hkR
    have hψ := (contDiffOn_psi_smooth hw hh).continuousOn.mono (show sphere (0 : ℝ²) r ⊆ {0}ᶜ by
      intro x hx
      exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hx])))
    have hhn j (hj : j ≤ n) t : ‖iteratedFDeriv ℝ j h (EuclideanSpace.polar r t)‖ * r ^ j ≤ A :=
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr₁)).trans
        (ho.core j hj _ (by rw [hp]; linarith))
    have hpol := EuclideanSpace.contDiff_polar_angular r
    have dh : ContDiff ℝ n (fun t => h (EuclideanSpace.polar r t)) :=
      (hh.comp hpol).of_le (by simp)
    have hb := hderiv isOpen_univ ((hh.of_le (by simp : (n : ℕ∞ω) ≤ ∞)).contDiffOn)
      hr (fun _ => mem_univ _) hhn
    have hmode (j : ℤ) (hj : (k : ℝ) / 2 ≤ |((j + 1 : ℤ) : ℝ)|) :
        ‖angularMode (psi w h) j r‖ ≤ (2 : ℝ) ^ n * D * A / (k : ℝ) ^ n / (c * r) := by
      have hpos : 0 < |((j + 1 : ℤ) : ℝ)| := (half_pos hk₀).trans_le hj
      have hnz : j + 1 ≠ 0 := by intro h; simp [h] at hpos
      have hm := norm_circleFourierCoeff_le_of_iteratedDeriv dh (periodic_comp_polar h r) hnz (fun t _ => hb t)
      change |((j + 1 : ℤ) : ℝ)| ^ n * ‖angularMode h (j + 1) r‖ ≤ D * A at hm
      have hn := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj n)
        (norm_nonneg (angularMode h (j + 1) r))
      have hw : ‖angularMode h (j + 1) r‖ ≤ (2 : ℝ) ^ n * D * A / (k : ℝ) ^ n := by
        have hle := (le_div_iff₀ (pow_pos (half_pos hk₀) n)).mpr (by simpa only [mul_comm] using hn.trans hm)
        refine hle.trans_eq ?_
        rw [div_pow, div_div_eq_mul_div]
        ring
      rw [angularMode_psi_shift hr, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg hwr₀.le, ← div_eq_inv_mul]
      exact (div_le_div_of_nonneg_right hw hwr₀.le).trans
        (div_le_div_of_nonneg_left (by positivity) (mul_pos hc hr) hwr)
    have hplus := hmode (k : ℤ) (by push_cast; rw [abs_of_nonneg (by positivity)]; linarith)
    have hminus := hmode (-(k : ℤ)) (by
      push_cast
      have h : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k from hk)
      rw [abs_of_nonpos (by linarith)]; linarith)
    rw [max_eq_right hkR]
    refine (norm_modeCoeff_le_angularModes hk₁ l hr hψ).trans ?_
    calc
      _ ≤ 2 * (_ + _) := mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (by norm_num)
      _ = ((4 * (2 : ℝ) ^ n * D / c) * A / (k : ℝ) ^ n) / r := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) hA) (by positivity)) hr.le

private theorem planarModeCoeff_support {w : ℝ → ℝ} {h : ℝ² → ℂ} (hh : HasCompactSupport h)
    (k : ℕ) (l : ModeType) : ∃ R : ℝ, ∀ r, R ≤ r → planarModeCoeff (psi w h) k l r = 0 := by
  obtain ⟨R, hR, hbound⟩ := hh.isBounded.exists_pos_norm_lt
  refine ⟨R, fun r hr => ?_⟩
  have hr₀ := hR.trans_le hr
  have hzero t : psi w h (EuclideanSpace.polar r t) = 0 := by
    have hp : h (EuclideanSpace.polar r t) = 0 := by
      by_contra hn
      have h := hbound _ (subset_tsupport _ (mem_support.mpr hn))
      rw [EuclideanSpace.norm_polar_of_pos hr₀] at h
      exact (not_lt_of_ge hr) h
    rw [psi, hp, zero_div]
  have h := norm_planarModeCoeff_le (r := r) (q := psi w h) (M := 0) (le_refl 0) (fun t => by simp [hzero t]) k l
  simpa using h

/-- Compact smooth sources give regular modal sources with rapid decay in the mode number. -/
theorem exists_planar_mode_source {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ² → ℂ} {A p q : ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h →
      HasOrder w n A (p - 2) q 0 h → ∀ (k : ℕ) (l : ModeType),
      IsModeSource p q (C * A / (max 1 (k : ℝ)) ^ n) (planarModeCoeff (psi w h) k l) := by
  obtain ⟨B, hB, hinner⟩ := exists_inner_planar_mode_source_bound hw n
  obtain ⟨D, hD, houter⟩ := exists_exterior_planar_mode_source_bound hw n
  let C := max B (max D 1)
  have hC : 0 ≤ C := hB.trans (le_max_left ..)
  refine ⟨C, hC, fun {h A p q} hh hc ho k l => ⟨?_, ?_, ?_, planarModeCoeff_support hc k l⟩⟩
  · exact continuousOn_planarModeCoeff (contDiffOn_psi_smooth hw hh).continuousOn k l
  · intro r hr
    have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
    exact (hinner hh ho k l hr.1 hr.2).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hA) (by positivity)) hr.1.le)
  · intro r hr
    have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
    have hr₀ := zero_lt_one.trans_le hr
    by_cases hk : k = 0
    · subst k
      simp only [planarModeCoeff, ite_true, Nat.cast_zero, max_eq_left zero_le_one, one_pow, div_one]
      have h₁ t : |(psi w h (EuclideanSpace.polar r t)).re| ≤ A * r ^ (p - 2) := by
        have h := ho.phase 0 (Nat.zero_le _) (EuclideanSpace.polar r t) (by rwa [EuclideanSpace.norm_polar_of_pos hr₀])
        simpa [norm_iteratedFDeriv_zero, EuclideanSpace.norm_polar_of_pos hr₀, Real.norm_eq_abs] using h
      have h₂ t : |(psi w h (EuclideanSpace.polar r t)).im| ≤ A * r ^ q := by
        have h := ho.amplitude 0 (Nat.zero_le _) (EuclideanSpace.polar r t) (by rwa [EuclideanSpace.norm_polar_of_pos hr₀])
        simpa [norm_iteratedFDeriv_zero, EuclideanSpace.norm_polar_of_pos hr₀, Real.norm_eq_abs] using h
      have hint {g : ℝ → ℝ} {M : ℝ} (hg : ∀ t, |g t| ≤ M) :
          |(2 * Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, g t| ≤ M := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := -Real.pi) (b := Real.pi) (C := M) (f := g) (fun t _ => by simpa [Real.norm_eq_abs] using hg t)
        rw [Real.norm_eq_abs, show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos Real.two_pi_pos] at h
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
        exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq (by field_simp [Real.two_pi_pos.ne'])
      have hCA := le_mul_of_one_le_left hA ((le_max_right D 1).trans (le_max_right B _))
      have h₁' : |modeZeroCoeff (psi w h) r 0| ≤ A * r ^ (p - 2) := by simpa [modeZeroCoeff] using hint h₁
      have h₂' : |modeZeroCoeff (psi w h) r 1| ≤ A * r ^ q := by simpa [modeZeroCoeff] using hint h₂
      exact ⟨h₁'.trans (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hr₀.le _)),
        h₂'.trans (mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg hr₀.le _))⟩
    · have hk' : 1 ≤ k := by omega
      rw [max_eq_right (by exact_mod_cast hk')]
      obtain ⟨h₁, h₂⟩ := houter hh ho hk' l hr
      have hDC : D ≤ C := (le_max_left D 1).trans (le_max_right B _)
      have hle := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hDC hA) (by positivity : 0 ≤ (k : ℝ) ^ n)
      exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr₀.le _)),
        h₂.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr₀.le _))⟩

end GPFilament
