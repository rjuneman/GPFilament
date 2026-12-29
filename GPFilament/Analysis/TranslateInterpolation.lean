/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Averages

/-! # Interpolation of parabolic jets between the sup norm and a high seminorm -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped ContDiff Interval

noncomputable section

namespace GPFilament

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {L T : ℝ}

omit [CompleteSpace E] in
private theorem norm_intervalAverage_le {w : ℝ → ℝ} {f : ℝ → E} {A B : ℝ}
    (hA : 0 ≤ A) (hw : ∀ x ∈ Icc 0 1, |w x| ≤ A) (hf : ∀ x ∈ Icc 0 1, ‖f x‖ ≤ B) :
    ‖intervalAverage 0 1 w f‖ ≤ A * B := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (C := A * B) (f := fun x => w x • f x) fun x hx => by
      have hx' : x ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc hx
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hw x hx') (hf x hx') (norm_nonneg _) hA
  simpa only [intervalAverage, sub_zero, abs_one, mul_one] using h

private theorem trajectoryEstimate {G : ℕ} (K : MomentKernel G) {n k : ℕ} (hn : n ≤ k)
    (hk : k - n ≤ G + 1) {h : ℝ} (hh : h ≠ 0) (g : ℕ → ℝ → E)
    (hc : ∀ i, ContinuousOn (g i) (Icc 0 1))
    (hd : ∀ i x, x ∈ Icc 0 1 → HasDerivWithinAt (g i) (h • g (i + 1) x) (Icc 0 1) x)
    {A D B H : ℝ} (hA : 0 ≤ A) (hD : 1 ≤ D)
    (hw : ∀ x ∈ Icc 0 1, |iteratedDeriv n K.toFun x| ≤ A)
    (hp : ∀ x ∈ Icc 0 1, |K.primitive (k - n) x| ≤ D)
    (hB : ∀ x ∈ Icc 0 1, ‖g 0 x‖ ≤ B) (hH : ∀ x ∈ Icc 0 1, ‖g k x‖ ≤ H) :
    ‖g n 0‖ ≤ |h|⁻¹ ^ n * (A * B) + |h| ^ (k - n) * (D * H) := by
  have he := K.average_gain_eq 0 n hh g hc hd
  rw [zero_add] at he
  have hgain : ‖intervalAverage 0 1 K.toFun (g n)‖ ≤ |h|⁻¹ ^ n * (A * B) := by
    rw [he, norm_smul, norm_pow, Real.norm_eq_abs, abs_neg, abs_inv]
    exact mul_le_mul_of_nonneg_left (norm_intervalAverage_le hA hw hB) (by positivity)
  by_cases hn' : n = k
  · subst k
    rw [Nat.sub_self, pow_zero, one_mul]
    have hB0 := (norm_nonneg _).trans (hB 0 (by simp))
    exact ((hH 0 (by simp)).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (hH 0 (by simp))) hD)).trans
      (le_add_of_nonneg_left (by positivity))
  · have herr := K.average_sub_eq (show 0 < k - n by omega) hk (h := h)
      (fun i => g (n + i)) (fun i => hc (n + i)) (fun i x hx => by
        simpa only [Nat.add_assoc] using hd (n + i) x hx)
    rw [add_zero, Nat.add_sub_of_le hn] at herr
    calc
      _ = ‖intervalAverage 0 1 K.toFun (g n) - (intervalAverage 0 1 K.toFun (g n) - g n 0)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖intervalAverage 0 1 K.toFun (g n)‖ + ‖intervalAverage 0 1 K.toFun (g n) - g n 0‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [herr, norm_smul, norm_pow, Real.norm_eq_abs, abs_neg]
        exact add_le_add hgain (mul_le_mul_of_nonneg_left
          (norm_intervalAverage_le (zero_le_one.trans hD) hp hH) (by positivity))

private theorem pow_inv_mul_le {r : ℝ} (hr : 1 ≤ r) {a b c : ℕ} (h : c ≤ a + b) :
    r⁻¹ ^ a * r ^ c ≤ r ^ b := by
  have hp := pow_pos (zero_lt_one.trans_le hr) a
  rw [inv_pow, inv_mul_eq_div, div_le_iff₀ hp, ← pow_add]
  exact pow_le_pow_right₀ hr (by omega)

/-- Supremum interpolation for parabolic jets with a bounded zeroth-order factor.
The space and time interpolation steps use intervals of size `κ⁻¹` and `κ⁻²`. -/
theorem mixedDeriv_sup_of_scaled_norm (hL : 0 < L) (hT : 0 < T) (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : pathSpace L T E) κ, 1 ≤ κ →
      (∀ s t, t ∈ Icc 0 T → ‖(z : ℝ → ℝ → E) s t‖ ≤ B) →
      (m ≠ 0 → pathSeminorm hL hT (m + 2) z ≤ κ ^ m) →
      ∀ j p, 2 * j + p ≤ m → ∀ s t, t ∈ Icc 0 T →
        ‖mixedDeriv T j p (z : ℝ → ℝ → E) s t‖ ≤ C * κ ^ (2 * j + p) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨B, hB, fun z κ _ hz _ j p hjp s t ht => ?_⟩
    have hj : j = 0 := by omega
    have hp : p = 0 := by omega
    subst j p
    simpa only [mixedDeriv_zero_zero, mul_zero, add_zero, pow_zero, mul_one] using hz s t ht
  obtain ⟨K⟩ := momentKernel_exists (m + 1)
  obtain ⟨A, hA, hder⟩ := exists_uniformOn_derivative_bound (a := 0) (b := 1)
    (fun n => iteratedDeriv n K.toFun) (fun n => (smooth_iteratedDeriv K.smooth n).continuous)
  obtain ⟨D, hD, hprim⟩ := exists_uniformOn_derivative_bound (a := 0) (b := 1) K.primitive K.continuous_primitive
  obtain ⟨C, hC, hsup⟩ := norm_mixedDeriv_le_pathNorm (E := E) hL hT
  let M := A (m + 1)
  let P := max 1 (D (m + 1))
  let c := min 1 (T / 2)
  have hc : 0 < c := lt_min zero_lt_one (half_pos hT)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hcT : c ≤ T / 2 := min_le_right _ _
  have hM : 0 ≤ M := hA _
  have hP : 1 ≤ P := le_max_left _ _
  let Cs := M * B + P * C
  have hCs : 0 ≤ Cs := by positivity
  let Ct := (max 1 c⁻¹) ^ m * (M * Cs) + P * C
  refine ⟨Ct, by positivity, fun z κ hκ hz hhigh j p hjp s t ht => ?_⟩
  have hκp : 0 < κ := zero_lt_one.trans_le hκ
  have hκi : 0 < κ⁻¹ := inv_pos.mpr hκp
  have hsmall i q (hiq : 2 * i + q ≤ m + 1) x τ :
      ‖mixedDeriv T i q (z : ℝ → ℝ → E) x τ‖ ≤ C * κ ^ m :=
    (hsup i q z x τ).trans (mul_le_mul_of_nonneg_left
      (((isGraded_path (E := E) hL hT).mono (show 2 * i + q + 1 ≤ m + 2 by omega) z).trans (hhigh hm)) hC.le)
  have hspace (x τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      ‖iteratedDeriv p ((z : ℝ → ℝ → E) · τ) x‖ ≤ Cs * κ ^ p := by
    let f := fun a => (z : ℝ → ℝ → E) a τ
    let g i (σ : ℝ) := iteratedDeriv i f (x + σ * κ⁻¹)
    have hf : ContDiff ℝ ∞ f := (pathSpace.smooth_space z τ).smooth
    have hgc i : ContinuousOn (g i) (Icc 0 1) := by
      exact ((hf.continuous_iteratedDeriv i (by simp)).comp
        (show Continuous (fun σ : ℝ => x + σ * κ⁻¹) by fun_prop)).continuousOn
    have hgd i σ (_ : σ ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (g i) (κ⁻¹ • g (i + 1) σ) (Icc 0 1) σ := by
      have hlin : HasDerivAt (fun σ : ℝ => x + σ * κ⁻¹) κ⁻¹ σ := by
        simpa only [id_eq, one_mul] using ((hasDerivAt_id σ).mul_const κ⁻¹).const_add x
      have hi := (hf.differentiable_iteratedDeriv i (by simp) (x + σ * κ⁻¹)).hasDerivAt
      simpa only [g, iteratedDeriv_succ, Function.comp_def] using (hi.scomp σ hlin).hasDerivWithinAt
    have hH σ (_ : σ ∈ Icc (0 : ℝ) 1) : ‖g (m + 1) σ‖ ≤ C * κ ^ m := by
      simpa only [g, f, mixedDeriv, iteratedDerivWithin_zero] using
        hsmall 0 (m + 1) (by omega) (x + σ * κ⁻¹) τ
    have he := trajectoryEstimate K (n := p) (k := m + 1) (by omega) (by omega) hκi.ne'
      g hgc hgd hM hP (hder _ _ (by omega)) (fun σ hσ => (hprim _ _ (by omega) σ hσ).trans (le_max_right _ _))
      (fun σ _ => by simpa only [g, f, iteratedDeriv_zero] using hz (x + σ * κ⁻¹) τ hτ) hH
    simp only [g, f, zero_mul, add_zero, abs_of_pos hκi, inv_inv] at he
    refine he.trans ?_
    have hle : κ⁻¹ ^ (m + 1 - p) * κ ^ m ≤ κ ^ p := pow_inv_mul_le hκ (by omega)
    calc
      _ = (M * B) * κ ^ p + (P * C) * (κ⁻¹ ^ (m + 1 - p) * κ ^ m) := by ring
      _ ≤ _ := by
        change _ ≤ (M * B + P * C) * κ ^ p
        rw [add_mul]
        gcongr
  let k := (m - p + 1) / 2
  have hjk : j ≤ k := by dsimp [k]; omega
  have hkp : 2 * k + p ≤ m + 1 := by dsimp [k]; omega
  have hkpm : m ≤ 2 * k + p := by dsimp [k]; omega
  let δ := c * κ⁻¹ ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδc : δ ≤ c := mul_le_of_le_one_right hc.le (pow_le_one₀ hκi.le (inv_le_one_of_one_le₀ hκ))
  let h := if t ≤ T / 2 then δ else -δ
  have habs : |h| = δ := by dsimp [h]; split_ifs <;> simp [abs_of_pos hδ]
  have hh : h ≠ 0 := by
    intro hz'
    rw [hz', abs_zero] at habs
    exact hδ.ne' habs.symm
  have hmap : MapsTo (fun σ : ℝ => t + σ * h) (Icc 0 1) (Icc 0 T) := by
    intro σ hσ
    have hσδ : σ * δ ≤ c := (mul_le_of_le_one_left hδ.le hσ.2).trans hδc
    have hσδ0 : 0 ≤ σ * δ := mul_nonneg hσ.1 hδ.le
    dsimp [h]
    split_ifs <;> constructor <;> nlinarith [ht.1, ht.2]
  let g i (σ : ℝ) := mixedDeriv T i p (z : ℝ → ℝ → E) s (t + σ * h)
  have hgc i : ContinuousOn (g i) (Icc 0 1) :=
    (pathSpace.smooth_time (⟨_, mixedDeriv_path hT i p z⟩ : pathSpace L T E) s).continuousOn.comp
      (by fun_prop) hmap
  have hgd i σ (hσ : σ ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (g i) (h • g (i + 1) σ) (Icc 0 1) σ := by
    let f := mixedDeriv T i p (z : ℝ → ℝ → E) s
    have hf := pathSpace.smooth_time (⟨_, mixedDeriv_path hT i p z⟩ : pathSpace L T E) s
    have hF : HasDerivWithinAt f (mixedDeriv T (i + 1) p (z : ℝ → ℝ → E) s (t + σ * h))
        (Icc 0 T) (t + σ * h) := by
      rw [mixedDeriv_succ_time]
      exact ((hf _ (hmap hσ)).differentiableWithinAt (by simp)).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun σ : ℝ => t + σ * h) h (Icc 0 1) σ := by
      simpa only [id_eq, one_mul] using (((hasDerivAt_id σ).mul_const h).const_add t).hasDerivWithinAt
    exact hF.scomp σ hlin hmap
  have he := trajectoryEstimate K hjk (show k - j ≤ m + 2 by dsimp [k]; omega) hh g hgc hgd hM hP
    (hder _ _ (by omega)) (fun σ hσ => (hprim _ _ (by dsimp [k]; omega) σ hσ).trans (le_max_right _ _))
    (fun σ hσ => by simpa only [g, mixedDeriv, iteratedDerivWithin_zero] using hspace s _ (hmap hσ))
    (fun σ _ => hsmall k p hkp s _)
  simp only [g, zero_mul, add_zero, habs] at he
  refine he.trans ?_
  have hcj : c⁻¹ ^ j ≤ (max 1 c⁻¹) ^ m :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  have hck : c ^ (k - j) ≤ 1 := pow_le_one₀ hc.le hc₁
  have hle : κ⁻¹ ^ (2 * (k - j)) * κ ^ m ≤ κ ^ (2 * j + p) := pow_inv_mul_le hκ (by omega)
  calc
    _ = (c⁻¹ ^ j * (M * Cs)) * κ ^ (2 * j + p) +
        (c ^ (k - j) * (P * C)) * (κ⁻¹ ^ (2 * (k - j)) * κ ^ m) := by
      simp only [δ, mul_inv, inv_pow, inv_inv, mul_pow, pow_add, pow_mul]; ring
    _ ≤ _ := by
      change _ ≤ ((max 1 c⁻¹) ^ m * (M * Cs) + P * C) * κ ^ (2 * j + p)
      rw [add_mul]
      have hPC : 0 ≤ P * C := mul_nonneg (zero_le_one.trans hP) hC.le
      exact add_le_add (by gcongr) (mul_le_mul
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hck hPC) hle (by positivity) hPC)

end GPFilament
