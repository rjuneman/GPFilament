/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.ModeSource
import Mathlib.Analysis.PSeries
import GLSolvability.Proof.Kernel

/-! # Reconstructing circle bounds from the real blocks -/

@[expose] public section

open MeasureTheory Set Function Metric
open scoped ContDiff Topology InnerProductSpace Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem planarModeCoeff_eq_add_of_slice {q q₁ q₂ : ℝ² → ℂ} {r : ℝ}
    (h₁ : Continuous fun t => q₁ (EuclideanSpace.polar r t))
    (h₂ : Continuous fun t => q₂ (EuclideanSpace.polar r t))
    (he : ∀ t, q (EuclideanSpace.polar r t) = q₁ (EuclideanSpace.polar r t) + q₂ (EuclideanSpace.polar r t))
    (k : ℕ) (l : ModeType) : planarModeCoeff q k l r = planarModeCoeff q₁ k l r + planarModeCoeff q₂ k l r := by
  by_cases hk : k = 0
  · simpa only [planarModeCoeff, ite_eq_left hk] using modeZeroCoeff_eq_add_of_slice h₁ h₂ he
  · simpa only [planarModeCoeff, ite_eq_right hk] using modeCoeff_eq_add_of_slice h₁ h₂ he k l

theorem planarModeCoeff_eq_smul_of_slice {q u : ℝ² → ℂ} {r c : ℝ}
    (he : ∀ t, q (EuclideanSpace.polar r t) = c • u (EuclideanSpace.polar r t)) (k : ℕ) (l : ModeType) :
    planarModeCoeff q k l r = c • planarModeCoeff u k l r := by
  by_cases hk : k = 0
  · ext j
    fin_cases j <;> simp [planarModeCoeff, hk, modeZeroCoeff, he, intervalIntegral.integral_const_mul] <;> ring
  · cases l <;> ext j <;> fin_cases j <;>
      simp [planarModeCoeff, hk, modeCoeff, he, mul_assoc, intervalIntegral.integral_const_mul] <;> ring

theorem planarModeCoeff_const {q : ℝ² → ℂ} {r : ℝ} {c : ℂ}
    (he : ∀ t, q (EuclideanSpace.polar r t) = c) (k : ℕ) (l : ModeType) :
    planarModeCoeff q k l r = if k = 0 then !₂[c.re, c.im] else 0 := by
  by_cases hk : k = 0
  · rw [planarModeCoeff, ite_eq_left hk, ite_eq_left hk]
    ext j
    fin_cases j <;> simp [modeZeroCoeff, he, intervalIntegral.integral_const, show Real.pi - -Real.pi = 2 * Real.pi by ring] <;>
      field_simp [Real.pi_ne_zero]
  · simpa only [planarModeCoeff, ite_eq_right hk] using modeCoeff_const he (show 1 ≤ k by omega) l

theorem planarModeCoeff_modeProfile {q : ℝ² → ℂ} {r : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {l : ModeType} {v : ℝ²} (he : ∀ t, q (EuclideanSpace.polar r t) = modeProfile k l v t)
    (j : ℕ) (i : ModeType) : planarModeCoeff q j i r = if j = k ∧ i = l then v else 0 := by
  obtain ⟨hp, hz⟩ := modeCoeff_modeProfile hk he
  by_cases hj : j = 0
  · simpa only [planarModeCoeff, ite_eq_left hj, ite_eq_right (show ¬(j = k ∧ i = l) by omega)] using hz
  · simpa only [planarModeCoeff, ite_eq_right hj] using hp j (by omega) i

theorem planarModeCoeff_finsetSum {ι : Type*} (s : Finset ι) {q : ι → ℝ² → ℂ} {r : ℝ}
    (hq : ∀ i ∈ s, Continuous fun t => q i (EuclideanSpace.polar r t)) (k : ℕ) (l : ModeType) :
    planarModeCoeff (fun x => ∑ i ∈ s, q i x) k l r = ∑ i ∈ s, planarModeCoeff (q i) k l r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [planarModeCoeff_const (q := fun _ => 0) (fun _ => rfl) k l]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))]
    exact planarModeCoeff_eq_add_of_slice (hq i (Finset.mem_insert_self _ _))
      (continuous_finsetSum _ (fun j hj => hq j (Finset.mem_insert_of_mem hj)))
      (fun t => Finset.sum_insert hi) k l

private theorem norm_angularMode_le {ψ : ℝ² → ℂ} {r : ℝ} (hr : 0 < r)
    (hψ : ContinuousOn ψ (sphere 0 r)) {B : ℝ} (j : ℤ)
    (hB : ∀ l i, |planarModeCoeff ψ j.natAbs l r i| ≤ B) : ‖angularMode ψ j r‖ ≤ 2 * B := by
  by_cases hj : j = 0
  · subst j
    have h := modeZeroCoeff_eq_angularMode hr hψ
    have h₀ := hB .one 0
    have h₁ := hB .one 1
    simp [planarModeCoeff, h] at h₀ h₁
    exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h₀ h₁).trans_eq (by ring))
  · let k := j.natAbs
    change ∀ l i, |planarModeCoeff ψ k l r i| ≤ B at hB
    let a := angularMode ψ (k : ℤ) r
    let b := angularMode ψ (-(k : ℤ)) r
    have hk₀ : k ≠ 0 := Int.natAbs_ne_zero.mpr hj
    have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk₀
    obtain ⟨h₁, h₂⟩ := modeCoeff_eq_angularMode hr hψ hk
    change modeCoeff ψ k .one r = !₂[(a + b).re, (a - b).re] at h₁
    change modeCoeff ψ k .two r = !₂[(b - a).im, (a + b).im] at h₂
    simp only [planarModeCoeff, ite_eq_right hk₀] at hB
    have hsumre : |(a + b).re| ≤ B := by simpa [h₁] using hB .one 0
    have hdiffre : |(a - b).re| ≤ B := by simpa [h₁] using hB .one 1
    have hsumim : |(a + b).im| ≤ B := by simpa [h₂] using hB .two 1
    have hdiffim : |(b - a).im| ≤ B := by simpa [h₂] using hB .two 0
    simp only [Complex.add_re, Complex.sub_re] at hsumre hdiffre
    simp only [Complex.add_im, Complex.sub_im] at hsumim hdiffim
    have har : |a.re| ≤ B := by
      rw [show a.re = ((a.re + b.re) + (a.re - b.re)) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (div_le_iff₀ (by norm_num)).mpr ((abs_add_le ..).trans (by linarith))
    have hbr : |b.re| ≤ B := by
      rw [show b.re = ((a.re + b.re) - (a.re - b.re)) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (div_le_iff₀ (by norm_num)).mpr ((abs_sub ..).trans (by linarith))
    have hai : |a.im| ≤ B := by
      rw [show a.im = ((a.im + b.im) - (b.im - a.im)) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (div_le_iff₀ (by norm_num)).mpr ((abs_sub ..).trans (by linarith))
    have hbi : |b.im| ≤ B := by
      rw [show b.im = ((a.im + b.im) + (b.im - a.im)) / 2 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (div_le_iff₀ (by norm_num)).mpr ((abs_add_le ..).trans (by linarith))
    rcases Int.natAbs_eq j with hj' | hj'
    · change j = (k : ℤ) at hj'
      rw [hj']
      exact (Complex.norm_le_abs_re_add_abs_im a).trans ((add_le_add har hai).trans_eq (by ring))
    · change j = -(k : ℤ) at hj'
      rw [hj']
      exact (Complex.norm_le_abs_re_add_abs_im b).trans ((add_le_add hbr hbi).trans_eq (by ring))

/-- Separate phase and amplitude bounds for a slice follow from summable bounds on its blocks. -/
theorem abs_re_im_le_of_planarModeCoeff {ψ : ℝ² → ℂ} {r : ℝ} (hr : 0 < r)
    (hψ : ContinuousOn ψ (sphere 0 r)) {B₁ B₂ : ℕ → ℝ}
    (h₁ : ∀ k l, |planarModeCoeff ψ k l r 0| ≤ B₁ k) (h₂ : ∀ k l, |planarModeCoeff ψ k l r 1| ≤ B₂ k)
    (hs₁ : Summable (fun j : ℤ => B₁ j.natAbs)) (hs₂ : Summable (fun j : ℤ => B₂ j.natAbs)) :
    ∀ t, |(ψ (EuclideanSpace.polar r t)).re| ≤ 2 * ∑' j : ℤ, B₁ j.natAbs ∧
      |(ψ (EuclideanSpace.polar r t)).im| ≤ 2 * ∑' j : ℤ, B₂ j.natAbs := by
  have hs {u : ℝ² → ℂ} {B : ℕ → ℝ} (hu : ContinuousOn u (sphere 0 r))
      (hub : ∀ k l i, |planarModeCoeff u k l r i| ≤ B k) (hbs : Summable (fun j : ℤ => B j.natAbs))
      (t : ℝ) : ‖u (EuclideanSpace.polar r t)‖ ≤ 2 * ∑' j : ℤ, B j.natAbs := by
    have h (j : ℤ) := norm_angularMode_le hr hu j (hub j.natAbs)
    have hbs' := hbs.mul_left (2 : ℝ)
    have hsum : Summable (fun j : ℤ => ‖angularMode u j r‖) := hbs'.of_nonneg_of_le (fun _ => norm_nonneg _) h
    exact (norm_le_tsum_circleFourierCoeff (ContinuousOn.continuous_comp_polar hr hu)
      (periodic_comp_polar u r) hsum t).trans ((hsum.tsum_le_tsum h hbs').trans_eq (tsum_mul_left))
  let ψ₁ x := ((ψ x).re : ℂ)
  let ψ₂ x := ((ψ x).im : ℂ) * Complex.I
  have hψ₁ : ContinuousOn ψ₁ (sphere 0 r) := Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_re.comp_continuousOn hψ)
  have hψ₂ : ContinuousOn ψ₂ (sphere 0 r) :=
    (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_im.comp_continuousOn hψ)).mul continuousOn_const
  have hb₁ k l (i : Fin 2) : |planarModeCoeff ψ₁ k l r i| ≤ B₁ k := by
    have hn := (abs_nonneg _).trans (h₁ k .one)
    by_cases hk : k = 0 <;> cases l <;> fin_cases i <;>
      first | simpa [planarModeCoeff, hk, ψ₁, modeZeroCoeff, modeCoeff] using h₁ k .one
            | simpa [planarModeCoeff, hk, ψ₁, modeZeroCoeff, modeCoeff] using h₁ k .two
            | simpa [planarModeCoeff, hk, ψ₁, modeZeroCoeff, modeCoeff] using hn
  have hb₂ k l (i : Fin 2) : |planarModeCoeff ψ₂ k l r i| ≤ B₂ k := by
    have hn := (abs_nonneg _).trans (h₂ k .one)
    by_cases hk : k = 0 <;> cases l <;> fin_cases i <;>
      first | simpa [planarModeCoeff, hk, ψ₂, Complex.mul_re, Complex.mul_im, modeZeroCoeff, modeCoeff] using h₂ k .one
            | simpa [planarModeCoeff, hk, ψ₂, Complex.mul_re, Complex.mul_im, modeZeroCoeff, modeCoeff] using h₂ k .two
            | simpa [planarModeCoeff, hk, ψ₂, Complex.mul_re, Complex.mul_im, modeZeroCoeff, modeCoeff] using hn
  intro t
  exact ⟨by simpa [ψ₁, Real.norm_eq_abs] using hs hψ₁ hb₁ hs₁ t,
    by simpa [ψ₂, Real.norm_eq_abs] using hs hψ₂ hb₂ hs₂ t⟩

/-- The angular derivative of order `d` is controlled by the blocks with `d` frequency factors. -/
theorem abs_iteratedDeriv_re_im_le_of_planarModeCoeff {ψ : ℝ² → ℂ} {r : ℝ} (hr : 0 < r)
    (hψ : ContDiffOn ℝ ∞ ψ {0}ᶜ) (d : ℕ) {B₁ B₂ : ℕ → ℝ}
    (h₁ : ∀ k l, |planarModeCoeff ψ k l r 0| ≤ B₁ k) (h₂ : ∀ k l, |planarModeCoeff ψ k l r 1| ≤ B₂ k)
    (hs₁ : Summable (fun j : ℤ => (j.natAbs : ℝ) ^ d * B₁ j.natAbs))
    (hs₂ : Summable (fun j : ℤ => (j.natAbs : ℝ) ^ d * B₂ j.natAbs)) :
    ∀ t, |iteratedDeriv d (fun t => (ψ (EuclideanSpace.polar r t)).re) t| ≤
        2 * ∑' j : ℤ, (j.natAbs : ℝ) ^ d * B₁ j.natAbs ∧
      |iteratedDeriv d (fun t => (ψ (EuclideanSpace.polar r t)).im) t| ≤
        2 * ∑' j : ℤ, (j.natAbs : ℝ) ^ d * B₂ j.natAbs := by
  have hs {u : ℝ² → ℂ} {B : ℕ → ℝ} (hu : ContDiffOn ℝ ∞ u {0}ᶜ)
      (hub : ∀ k l i, |planarModeCoeff u k l r i| ≤ B k)
      (hbs : Summable (fun j : ℤ => (j.natAbs : ℝ) ^ d * B j.natAbs)) (t : ℝ) :
      ‖iteratedDeriv d (fun t => u (EuclideanSpace.polar r t)) t‖ ≤ 2 * ∑' j : ℤ, (j.natAbs : ℝ) ^ d * B j.natAbs := by
    have hpol (t : ℝ) : EuclideanSpace.polar r t ∈ ({0}ᶜ : Set ℝ²) :=
      mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [EuclideanSpace.norm_polar_of_pos hr]))
    have hcont : ContinuousOn u (sphere 0 r) := hu.continuousOn.mono (by
      intro x hx
      exact mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hx])))
    let f := fun t => u (EuclideanSpace.polar r t)
    have hf : ContDiff ℝ ∞ f := contDiffOn_univ.mp
      (hu.comp (EuclideanSpace.contDiff_polar_angular r).contDiffOn (fun t _ => hpol t))
    have hp : Periodic f (2 * Real.pi) := periodic_comp_polar u r
    have hp' := periodic_iteratedDeriv hp d
    have hc (j : ℤ) : ‖AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) (iteratedDeriv d f) j‖ ≤
        2 * ((j.natAbs : ℝ) ^ d * B j.natAbs) := by
      rw [circleFourierCoeff_iteratedDeriv (hf.of_le (by simp)) hp, norm_mul, norm_pow, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
      exact (mul_le_mul_of_nonneg_left (norm_angularMode_le hr hcont j (hub j.natAbs)) (by positivity)).trans_eq (by ring)
    have hbs' := hbs.mul_left (2 : ℝ)
    have hsum := hbs'.of_nonneg_of_le (fun _ => norm_nonneg _) hc
    exact (norm_le_tsum_circleFourierCoeff (hf.continuous_iteratedDeriv d (by simp)) hp' hsum t).trans
      ((hsum.tsum_le_tsum hc hbs').trans_eq tsum_mul_left)
  let ψ₁ x := ((ψ x).re : ℂ)
  let ψ₂ x := ((ψ x).im : ℂ) * Complex.I
  have hψ₁ : ContDiffOn ℝ ∞ ψ₁ {0}ᶜ := Complex.ofRealCLM.contDiff.comp_contDiffOn
    (Complex.reCLM.contDiff.comp_contDiffOn hψ)
  have hψ₂ : ContDiffOn ℝ ∞ ψ₂ {0}ᶜ :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (Complex.imCLM.contDiff.comp_contDiffOn hψ)).mul contDiffOn_const
  have hb₁ k l (i : Fin 2) : |planarModeCoeff ψ₁ k l r i| ≤ B₁ k := by
    have hn := (abs_nonneg _).trans (h₁ k .one)
    by_cases hk : k = 0 <;> cases l <;> fin_cases i <;>
      first | simpa [planarModeCoeff, hk, ψ₁, modeZeroCoeff, modeCoeff] using h₁ k .one
            | simpa [planarModeCoeff, hk, ψ₁, modeZeroCoeff, modeCoeff] using h₁ k .two
            | simpa [planarModeCoeff, hk, ψ₁, modeZeroCoeff, modeCoeff] using hn
  have hb₂ k l (i : Fin 2) : |planarModeCoeff ψ₂ k l r i| ≤ B₂ k := by
    have hn := (abs_nonneg _).trans (h₂ k .one)
    by_cases hk : k = 0 <;> cases l <;> fin_cases i <;>
      first | simpa [planarModeCoeff, hk, ψ₂, Complex.mul_re, Complex.mul_im, modeZeroCoeff, modeCoeff] using h₂ k .one
            | simpa [planarModeCoeff, hk, ψ₂, Complex.mul_re, Complex.mul_im, modeZeroCoeff, modeCoeff] using h₂ k .two
            | simpa [planarModeCoeff, hk, ψ₂, Complex.mul_re, Complex.mul_im, modeZeroCoeff, modeCoeff] using hn
  have hpol (t : ℝ) : EuclideanSpace.polar r t ∈ ({0}ᶜ : Set ℝ²) :=
    mem_compl_singleton_iff.mpr (norm_pos_iff.mp (by rwa [EuclideanSpace.norm_polar_of_pos hr]))
  have hf : ContDiff ℝ ∞ (fun t => ψ (EuclideanSpace.polar r t)) := contDiffOn_univ.mp
    (hψ.comp (EuclideanSpace.contDiff_polar_angular r).contDiffOn (fun t _ => hpol t))
  have hre : ContDiff ℝ d (fun t => (ψ (EuclideanSpace.polar r t)).re) :=
    (Complex.reCLM.contDiff.comp hf).of_le (by simp)
  have him : ContDiff ℝ d (fun t => (ψ (EuclideanSpace.polar r t)).im) :=
    (Complex.imCLM.contDiff.comp hf).of_le (by simp)
  intro t
  have hr' := hs hψ₁ hb₁ hs₁ t
  have hi' := hs hψ₂ hb₂ hs₂ t
  change ‖iteratedDeriv d (Complex.ofRealCLM ∘ (fun t => (ψ (EuclideanSpace.polar r t)).re)) t‖ ≤ _ at hr'
  have he : (fun t => ψ₂ (EuclideanSpace.polar r t)) =
      (Complex.I • Complex.ofRealCLM) ∘ (fun t => (ψ (EuclideanSpace.polar r t)).im) := by
    funext t
    simp [ψ₂, mul_comm, smul_eq_mul]
  rw [he] at hi'
  rw [iteratedDeriv_eq_iteratedFDeriv, Complex.ofRealCLM.iteratedFDeriv_comp_left hre.contDiffAt le_rfl] at hr'
  rw [iteratedDeriv_eq_iteratedFDeriv, (Complex.I • Complex.ofRealCLM).iteratedFDeriv_comp_left him.contDiffAt le_rfl] at hi'
  change ‖((iteratedDeriv d (fun t => (ψ (EuclideanSpace.polar r t)).re) t : ℝ) : ℂ)‖ ≤ _ at hr'
  change ‖(Complex.I • Complex.ofRealCLM) (iteratedDeriv d (fun t => (ψ (EuclideanSpace.polar r t)).im) t)‖ ≤ _ at hi'
  exact ⟨by simpa [Real.norm_eq_abs] using hr', by simpa [Real.norm_eq_abs] using hi'⟩

end GPFilament
