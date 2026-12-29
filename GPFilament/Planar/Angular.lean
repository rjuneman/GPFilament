/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Source
public import GLSolvability.Proof.Fourier.Modes
import GLSolvability.Proof.Annulus.AngularDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Angular coefficient estimates for the planar inverse -/

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology InnerProductSpace Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem norm_circleFourierCoeff_le {f : ℝ → ℂ} {M : ℝ}
    (hM : ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖f θ‖ ≤ M) (k : ℤ) :
    ‖AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f k‖ ≤ M := by
  rw [fourierCoeffOn_eq_integral_frequency, norm_smul]
  have hP : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hP.le)]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -Real.pi) (b := Real.pi) (C := M) (f := fun t => frequency (-k) t * f t) (fun t ht => by
      rw [norm_mul, norm_frequency, one_mul]
      rw [uIoc_of_le (neg_le_self Real.pi_pos.le)] at ht
      exact hM t (Ioc_subset_Icc_self ht))
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos hP] at hi
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hP.le)).trans_eq (by field_simp [hP.ne'])

/-- Differentiation preserves the period of a real-parameter function. -/
theorem periodic_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {T : ℝ} (hf : Periodic f T) :
    Periodic (deriv f) T := by
  intro t
  have he := congrArg (fun g : ℝ → F => deriv g t) (funext hf)
  simpa only [deriv_comp_add_const] using he

theorem periodic_iteratedDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {T : ℝ} (hf : Periodic f T) (n : ℕ) : Periodic (iteratedDeriv n f) T := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact periodic_deriv ih

private theorem circleFourierCoeff_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hp : Periodic f (2 * Real.pi)) {k : ℤ} (hk : k ≠ 0) :
    AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) (deriv f) k =
      (k : ℂ) * Complex.I * AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f k := by
  have hd := AddCircle.fourierCoeffOn_of_hasDerivAt (neg_lt_self Real.pi_pos) hk
    (fun θ _ => (hf.differentiable (by simp) θ).hasDerivAt)
    (hf.continuous_deriv_one.intervalIntegrable _ _)
  have he : f Real.pi = f (-Real.pi) := by
    simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hp (-Real.pi)
  rw [he, sub_self, mul_zero, zero_sub] at hd
  push_cast at hd
  have hp₀ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hk₀ : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp [hp₀, hk₀, Complex.I_ne_zero] at hd
  linear_combination -(1 / 2 : ℂ) * hd

/-- Differentiating a periodic slice multiplies its Fourier coefficient by the frequency. -/
theorem circleFourierCoeff_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hp : Periodic f (2 * Real.pi)) (k : ℤ) :
    AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) (iteratedDeriv n f) k =
      ((k : ℂ) * Complex.I) ^ n * AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f k := by
  have hderiv {f : ℝ → ℂ} (h : ContDiff ℝ 1 f) (hper : Periodic f (2 * Real.pi)) (j : ℤ) :
      AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) (deriv f) j =
        (j : ℂ) * Complex.I * AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f j := by
    by_cases hj : j = 0
    · subst j
      have he : f Real.pi = f (-Real.pi) := by
        simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hper (-Real.pi)
      rw [fourierCoeffOn_eq_integral_frequency]
      simp only [neg_zero, frequency, Int.cast_zero, zero_mul, Complex.exp_zero, one_mul]
      rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => h.differentiable (by simp) t)
        (h.continuous_deriv_one.intervalIntegrable _ _), he, sub_self, smul_zero]
    · exact circleFourierCoeff_deriv h hper hj
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have hfn : ContDiff ℝ ((n : ℕ∞ω) + 1) f := by exact_mod_cast hf
    rw [iteratedDeriv_succ', ih hfn.deriv' (periodic_deriv hp), hderiv (hf.of_le (by exact_mod_cast Nat.succ_pos n)) hp,
      pow_succ]
    ring

/-- A bound for the (n)-th angular derivative gives (n) powers of Fourier decay. -/
theorem norm_circleFourierCoeff_le_of_iteratedDeriv {f : ℝ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f)
    (hp : Periodic f (2 * Real.pi)) {k : ℤ} (hk : k ≠ 0) {M : ℝ}
    (hM : ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖iteratedDeriv n f θ‖ ≤ M) :
    (|k| : ℝ) ^ n * ‖AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f k‖ ≤ M := by
  induction n generalizing f with
  | zero =>
    simp only [pow_zero, one_mul, iteratedDeriv_zero] at hM ⊢
    exact norm_circleFourierCoeff_le hM k
  | succ n ih =>
    have hfn : ContDiff ℝ ((n : ℕ∞ω) + 1) f := by exact_mod_cast hf
    have hfd : ContDiff ℝ n (deriv f) := hfn.deriv'
    have h := ih hfd (periodic_deriv hp) (fun θ hθ => by
      simpa only [iteratedDeriv_succ'] using hM θ hθ)
    rw [circleFourierCoeff_deriv (hf.of_le (by exact_mod_cast Nat.succ_pos n)) hp hk, norm_mul,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast] at h
    simpa [pow_succ, mul_assoc] using h

/-- A uniform bound for the sum of an absolutely convergent angular series. -/
theorem norm_le_tsum_circleFourierCoeff {f : ℝ → ℂ} (hf : Continuous f)
    (hp : Periodic f (2 * Real.pi))
    (hs : Summable (fun k : ℤ => ‖AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f k‖))
    (θ : ℝ) :
    ‖f θ‖ ≤ ∑' k : ℤ, ‖AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f k‖ := by
  let T := 2 * Real.pi
  let _ : Fact (0 < T) := ⟨Real.two_pi_pos⟩
  let g : C(AddCircle T, ℂ) := ⟨hp.lift, by unfold Periodic.lift; exact hf.quotient_lift _⟩
  have hg (k : ℤ) : AddCircle.fourierCoeff g k =
      AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f k := by
    rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-Real.pi), AddCircle.fourierCoeffOn_eq_integral]
    have he : -Real.pi + T = Real.pi := by dsimp [T]; ring
    simp only [he]
    change _ = (1 / (Real.pi - -Real.pi)) • _
    rw [show Real.pi - -Real.pi = T by dsimp [T]; ring]
    rfl
  have hsum : Summable (AddCircle.fourierCoeff g) := Summable.of_norm (by simpa only [hg] using hs)
  have hv := AddCircle.hasSum_fourier_series_apply_of_summable hsum (θ : AddCircle T)
  change HasSum _ (f θ) at hv
  calc
    ‖f θ‖ = ‖∑' k : ℤ, AddCircle.fourierCoeff g k • AddCircle.fourier k (θ : AddCircle T)‖ := by
      rw [hv.tsum_eq]
    _ ≤ _ := by
      have hterm (k : ℤ) :
          ‖AddCircle.fourierCoeff g k • AddCircle.fourier k (θ : AddCircle T)‖ =
            ‖AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f k‖ := by
        rw [norm_smul, hg, show ‖AddCircle.fourier k (θ : AddCircle T)‖ = 1 from Circle.norm_coe _, mul_one]
      simpa only [hterm] using (norm_tsum_le_tsum_norm (by simpa only [hterm] using hs :
        Summable (fun k : ℤ => ‖AddCircle.fourierCoeff g k • AddCircle.fourier k (θ : AddCircle T)‖)))

/-- Angular slices are periodic for every radius. -/
theorem periodic_comp_polar {F : Type*} (f : ℝ² → F) (r : ℝ) :
    Periodic (fun θ => f (EuclideanSpace.polar r θ)) (2 * Real.pi) := by
  intro θ
  simp only [EuclideanSpace.polar, Real.sin_add_two_pi, Real.cos_add_two_pi]

private theorem polar_angle_smooth (r : ℝ) :
    ContDiff ℝ ∞ (fun θ => EuclideanSpace.polar r θ) := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have h : ContDiff ℝ ∞ (fun θ => ![r * Real.cos θ, r * Real.sin θ]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · change ContDiff ℝ ∞ (fun θ => r * Real.cos θ)
      fun_prop
    · change ContDiff ℝ ∞ (fun θ => r * Real.sin θ)
      fun_prop
  exact e.contDiff.comp h

private theorem exists_polar_unit_deriv_bound (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ n, ∀ θ,
      ‖iteratedFDeriv ℝ j (fun t => EuclideanSpace.polar 1 t) θ‖ ≤ B := by
  let f := fun t => EuclideanSpace.polar 1 t
  have hp : Periodic f (2 * Real.pi) := periodic_comp_polar id 1
  have hperiodic := periodic_iteratedDeriv hp
  have hbound (j : Fin (n + 1)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖iteratedDeriv (j : ℕ) f t‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hperiodic j).isBounded_of_continuous Real.two_pi_pos.ne'
      ((polar_angle_smooth 1).continuous_iteratedDeriv j (by simp)) |>.exists_norm_le
    exact ⟨max C 0, le_max_right .., fun t => (hC _ ⟨t, rfl⟩).trans (le_max_left ..)⟩
  choose C hC hbound using hbound
  refine ⟨max 1 (∑ j, C j), le_max_left .., fun j hj θ => ?_⟩
  let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hbound i θ).trans ((Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)).trans (le_max_right ..))

/-- Cartesian derivatives on a circle control its angular derivatives, with the
(r^i) factor on the (i)-th Cartesian derivative. -/
theorem exists_polar_iteratedDeriv_bound (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {g : ℝ² → F} {U : Set ℝ²}, IsOpen U → ContDiffOn ℝ n g U →
      ∀ {r A : ℝ}, 0 < r → (∀ t, EuclideanSpace.polar r t ∈ U) →
      (∀ j ≤ n, ∀ t, ‖iteratedFDeriv ℝ j g (EuclideanSpace.polar r t)‖ * r ^ j ≤ A) →
      ∀ t, ‖iteratedDeriv n (fun θ => g (EuclideanSpace.polar r θ)) t‖ ≤ B * A := by
  obtain ⟨D, hD, hPolar⟩ := exists_polar_unit_deriv_bound n
  refine ⟨n.factorial * D ^ n, by positivity, ?_⟩
  intro F _ _ g U hU hg r A hr hp hbound t
  let L : ℝ² →L[ℝ] ℝ² := r • ContinuousLinearMap.id ℝ ℝ²
  let q := fun t => EuclideanSpace.polar 1 t
  have hL s : L (q s) = EuclideanSpace.polar r s := by
    ext i
    fin_cases i <;> simp [L, q, EuclideanSpace.polar]
  have hLnorm : ‖L‖ ≤ r := by
    unfold L
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hgL : ContDiffOn ℝ n (g ∘ L) (L ⁻¹' U) := hg.comp_continuousLinearMap L
  have hbound' j (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j (g ∘ L) (L ⁻¹' U) (q t)‖ ≤ A := by
    have ht : L (q t) ∈ U := hL t ▸ hp t
    rw [L.iteratedFDerivWithin_comp_right hg hU.uniqueDiffOn hpre.uniqueDiffOn ht (by exact_mod_cast hj),
      iteratedFDerivWithin_of_isOpen j hU ht, hL t]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hLnorm j)
      (norm_nonneg _)).trans (hbound j hj t)
  have hupper j (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDeriv ℝ j q t‖ ≤ D ^ j := (hPolar j hjn t).trans
      (by simpa only [pow_one] using (pow_le_pow_right₀ hD hj))
  have h := norm_iteratedFDeriv_comp_le'
      (fun x ⟨s, hs⟩ => hs ▸ (show L (q s) ∈ U from by rw [hL]; exact hp s))
      hpre.uniqueDiffOn hgL ((polar_angle_smooth 1).of_le (by simp)) le_rfl t hbound' hupper
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  have he : ((g ∘ L) ∘ q) = fun θ => g (EuclideanSpace.polar r θ) :=
    funext fun θ => congrArg g (hL θ)
  rw [he] at h
  exact h.trans_eq (by ring)

/-- Angular derivative bounds give separate decay estimates for the real coefficients. -/
theorem abs_trigCoeff_le_of_iteratedDeriv {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g)
    (hp : Periodic g (2 * Real.pi)) {k : ℕ} (hk : 1 ≤ k) {M : ℝ}
    (hM : ∀ t ∈ Icc (-Real.pi) Real.pi, |iteratedDeriv n g t| ≤ M) :
    |Real.pi⁻¹ * ∫ t in -Real.pi..Real.pi, g t * Real.cos (k * t)| ≤ 2 * M / (k : ℝ) ^ n ∧
      |Real.pi⁻¹ * ∫ t in -Real.pi..Real.pi, g t * Real.sin (k * t)| ≤ 2 * M / (k : ℝ) ^ n := by
  let f : ℝ → ℂ := Complex.ofRealCLM ∘ g
  let a := AddCircle.fourierCoeffOn (neg_lt_self Real.pi_pos) f (k : ℤ)
  have hf : ContDiff ℝ n f := Complex.ofRealCLM.contDiff.comp hg
  have hfn t : ‖iteratedDeriv n f t‖ = |iteratedDeriv n g t| := by
    have he := Complex.ofRealCLM.iteratedFDeriv_comp_left (hg.contDiffAt (x := t)) (show (n : ℕ∞ω) ≤ n from le_rfl)
    rw [iteratedDeriv_eq_iteratedFDeriv, show f = Complex.ofRealCLM ∘ g from rfl, he]
    change ‖((iteratedDeriv n g t : ℝ) : ℂ)‖ = _
    simp only [Complex.norm_real, Real.norm_eq_abs]
  have hb := norm_circleFourierCoeff_le_of_iteratedDeriv hf (fun t => congrArg Complex.ofReal (hp t))
    (show (k : ℤ) ≠ 0 by omega) (fun t ht => by rw [hfn]; exact hM t ht)
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hb' : ‖a‖ ≤ M / (k : ℝ) ^ n := (le_div_iff₀ (pow_pos hk₀ n)).mpr (by
    simpa [a, abs_of_nonneg (show (0 : ℤ) ≤ k by positivity), mul_comm] using hb)
  have htrig t : frequency (-(k : ℤ)) t =
      (Real.cos (k * t) : ℂ) - (Real.sin (k * t) : ℂ) * Complex.I := by
    rw [frequency, show (↑(-(k : ℤ)) : ℂ) * (t : ℂ) = ((-(k * t) : ℝ) : ℂ) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]
  have hi : IntervalIntegrable (fun t => frequency (-(k : ℤ)) t * f t) volume (-Real.pi) Real.pi :=
    ((continuous_frequency (-(k : ℤ))).mul hf.continuous).intervalIntegrable (-Real.pi) Real.pi
  have he₁ : a.re = (2 * Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, g t * Real.cos (k * t) := by
    dsimp only [a]
    rw [fourierCoeffOn_eq_integral_frequency, Complex.smul_re]
    change _ * Complex.reCLM (∫ t in -Real.pi..Real.pi, frequency (-(k : ℤ)) t * f t) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    change (frequency (-(k : ℤ)) t * f t).re = _
    rw [htrig]
    simp only [Complex.mul_re, f, Function.comp_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, mul_comm]
  have he₂ : a.im = -((2 * Real.pi)⁻¹ * ∫ t in -Real.pi..Real.pi, g t * Real.sin (k * t)) := by
    dsimp only [a]
    rw [fourierCoeffOn_eq_integral_frequency, Complex.smul_im]
    change _ * Complex.imCLM (∫ t in -Real.pi..Real.pi, frequency (-(k : ℤ)) t * f t) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm hi, ← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    change (frequency (-(k : ℤ)) t * f t).im = _
    rw [htrig]
    simp only [Complex.mul_im, f, Function.comp_apply, Complex.ofRealCLM_apply,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, one_mul, add_zero, zero_add, zero_sub, mul_neg, mul_comm]
  have hcoef : Real.pi⁻¹ = 2 * (2 * Real.pi)⁻¹ := by field_simp [Real.pi_ne_zero]
  rw [hcoef, mul_assoc, mul_assoc, ← he₁, ← neg_eq_iff_eq_neg.mpr he₂]
  simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg]
  rw [mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm a).trans hb') (by norm_num),
    mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm a).trans hb') (by norm_num)⟩

end GPFilament
