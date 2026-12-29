/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Sequences
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Energy bounds for the Fourier system -/

@[expose] public section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The diagonal, transport, logarithmic and order-zero Fourier coefficients. -/
structure CurveSystem (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  P : ℝ → ℤ → F →L[ℂ] F
  A : ℝ → ℤ → F →L[ℂ] F
  M : ℝ → ℤ → F →L[ℂ] F
  Q : ℝ → ℤ → ℤ → F →L[ℂ] F

namespace CurveSystem

/-- The right side at the frequency `n`. -/
def apply (𝒮 : CurveSystem F) (Λ : ℝ) (t : ℝ) (V : ℤ → F) (n : ℤ) : F := 𝒮.P t n (V n) + ∑' k, (𝒮.A t (n - k) ((2 * Real.pi * Complex.I * k) • V k)
    + (Λ⁻¹ * Real.log (freqWeight k)) • 𝒮.M t (n - k) (V k) + 𝒮.Q t (n - k) k (V k))

/-- The principal symbol is skew, the transport coefficient is Hermitian, and the kernels have
rapidly decreasing majorants uniform in time. -/
structure IsAdmissible (𝒮 : CurveSystem F) (T K B : ℝ) (c κ : ℤ → ℝ) : Prop where
  continuous_P : ∀ n, ContinuousOn (𝒮.P · n) (Icc 0 T)
  continuous_A : ∀ j, ContinuousOn (𝒮.A · j) (Icc 0 T)
  continuous_M : ∀ j, ContinuousOn (𝒮.M · j) (Icc 0 T)
  continuous_Q : ∀ j k, ContinuousOn (𝒮.Q · j k) (Icc 0 T)
  skew : ∀ t ∈ Icc 0 T, ∀ n x y, ⟪𝒮.P t n x, y⟫_ℂ = -⟪x, 𝒮.P t n y⟫_ℂ
  order : ∃ p : ℝ, ∀ t ∈ Icc 0 T, ∀ n, ‖𝒮.P t n‖ ≤ p * freqWeight n ^ 3
  hermitian : ∀ t ∈ Icc 0 T, ∀ j x y, ⟪𝒮.A t j x, y⟫_ℂ = ⟪x, 𝒮.A t (-j) y⟫_ℂ
  bound_A : ∀ t ∈ Icc 0 T, ∀ j, ‖𝒮.A t j‖ ≤ c j
  bound_M : ∀ t ∈ Icc 0 T, ∀ j, ‖𝒮.M t j‖ ≤ κ j
  bound_Q : ∀ t ∈ Icc 0 T, ∀ j k, ‖𝒮.Q t j k‖ ≤ c j
  le_c : ∀ j, κ j ≤ c j
  rapid : IsRapid c
  sum_κ : ∑' j, κ j ≤ K
  sum_c : ∑' j, freqWeight j ^ (2 : ℝ) * c j ≤ B

/-- A solution on the closed interval, with uniform bounds in all spatial norms. -/
structure IsSolution (𝒮 : CurveSystem F) (Λ T : ℝ) (h : ℝ → ℤ → F) (V₀ : ℤ → F) (V : ℝ → ℤ → F) : Prop where
  bounded : ∀ s : ℝ, ∃ R, ∀ t ∈ Icc 0 T, seqNorm s (V t) ≤ R ∧ IsRapid (V t)
  initial : V 0 = V₀
  equation : ∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (V · n) (𝒮.apply Λ t (V t) n + h t n) (Icc 0 T) t

variable {𝒮 : CurveSystem F} {T Λ K B : ℝ} {c κ : ℤ → ℝ} {h : ℝ → ℤ → F}

/-- The weighted mass of a scalar majorant. -/
def mass (c : ℤ → ℝ) (s : ℝ) : ℝ := ∑' j, freqWeight j ^ s * c j

theorem IsAdmissible.nonneg_c (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) (j : ℤ) :
    0 ≤ c j := (norm_nonneg _).trans (H.bound_A t ht j)

theorem IsAdmissible.nonneg_κ (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) (j : ℤ) :
    0 ≤ κ j := (norm_nonneg _).trans (H.bound_M t ht j)

theorem IsAdmissible.summable_c (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    Summable fun j ↦ freqWeight j ^ s * c j := by
  simpa only [Real.norm_eq_abs, abs_of_nonneg (H.nonneg_c ht _)] using H.rapid s

theorem IsAdmissible.summable_κ (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Summable κ := by
  have hc : Summable c := by simpa using H.summable_c ht 0
  exact hc.of_nonneg_of_le (H.nonneg_κ ht) H.le_c

theorem IsAdmissible.mass_mono (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) {r s : ℝ} (hrs : r ≤ s) : mass c r ≤ mass c s :=
  (H.summable_c ht r).tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight j) hrs) (H.nonneg_c ht j)) (H.summable_c ht s)

theorem IsAdmissible.nonneg_B (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ B :=
  (tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (H.nonneg_c ht j)).trans H.sum_c

theorem IsAdmissible.nonneg_K (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) : 0 ≤ K := (tsum_nonneg (H.nonneg_κ ht)).trans H.sum_κ

/-- Zero extension from a finite set of modes. -/
def restrict (S : Finset ℤ) (a : ℤ → F) (n : ℤ) : F := if n ∈ S then a n else 0

/-- The convolution kernel, with the time and both frequency indices displayed. -/
def entry (𝒮 : CurveSystem F) (Λ t : ℝ) (j k : ℤ) (v : F) : F := 𝒮.A t j ((2 * Real.pi * Complex.I * k) • v) +
    (Λ⁻¹ * Real.log (freqWeight k)) • 𝒮.M t j v + 𝒮.Q t j k v

theorem norm_symbol (k : ℤ) :
    ‖(2 * Real.pi * Complex.I * k : ℂ)‖ = |2 * Real.pi * (k : ℝ)| := by
  have hh : (2 * Real.pi * Complex.I * k : ℂ) = ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hh, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem entry_sub (𝒮 : CurveSystem F) (Λ t : ℝ) (j k : ℤ) (v w : F) :
    𝒮.entry Λ t j k (v - w) = 𝒮.entry Λ t j k v - 𝒮.entry Λ t j k w := by
  simp only [entry, smul_sub, map_sub]
  abel

@[simp] theorem entry_zero (𝒮 : CurveSystem F) (Λ t : ℝ) (j k : ℤ) :
    𝒮.entry Λ t j k 0 = 0 := by simp [entry]

theorem IsAdmissible.norm_entry_le (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) (hΛ : 2 ≤ Λ) (j k : ℤ) (v : F) :
    ‖𝒮.entry Λ t j k v‖ ≤ (3 * c j) * (freqWeight k * ‖v‖) := by
  have hc := H.nonneg_c ht j
  have hl := freqWeight_log_nonneg k
  have hw := (freqWeight_pos k).le
  have hΛ' : 0 ≤ Λ⁻¹ ∧ Λ⁻¹ ≤ 1 := ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  have h₁ : ‖𝒮.A t j ((2 * Real.pi * Complex.I * k) • v)‖ ≤ c j * (freqWeight k * ‖v‖) := by
    refine ((𝒮.A t j).le_opNorm _).trans ?_
    rw [norm_smul, norm_symbol]
    gcongr
    · exact H.bound_A t ht j
    · exact abs_symbol_le_freqWeight k
  have h₂ : ‖(Λ⁻¹ * Real.log (freqWeight k)) • 𝒮.M t j v‖ ≤ c j * (freqWeight k * ‖v‖) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΛ'.1 (freqWeight_log_nonneg k))]
    calc
      _ ≤ (1 * freqWeight k) * (c j * ‖v‖) := by
        gcongr
        · exact hΛ'.2
        · exact freqWeight_log_le k
        · exact ((𝒮.M t j).le_opNorm v).trans (mul_le_mul_of_nonneg_right
            ((H.bound_M t ht j).trans (H.le_c j)) (norm_nonneg _))
      _ = _ := by ring
  have h₃ : ‖𝒮.Q t j k v‖ ≤ c j * (freqWeight k * ‖v‖) := by
    calc
      _ ≤ c j * ‖v‖ := ((𝒮.Q t j k).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (H.bound_Q t ht j k) (norm_nonneg _))
      _ ≤ _ := by exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) (one_le_freqWeight k)) hc
  exact (norm_add_le _ _).trans (by
    linarith [norm_add_le (𝒮.A t j ((2 * Real.pi * Complex.I * k) • v))
      ((Λ⁻¹ * Real.log (freqWeight k)) • 𝒮.M t j v)])

private theorem re_inner_bound (v w : F) : (⟪v, w⟫_ℂ).re ≤ ‖v‖ * ‖w‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

private theorem transport_symm (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T) (S : Finset ℤ) (v : ℤ → F) :
    2 * (∑ n ∈ S, ∑ k ∈ S, (⟪𝒮.A t (n - k) ((2 * Real.pi * Complex.I * k) • v k), v n⟫_ℂ).re) = ∑ n ∈ S, ∑ k ∈ S,
        (⟪𝒮.A t (n - k) ((2 * Real.pi * Complex.I * (k - n : ℤ)) • v k), v n⟫_ℂ).re := by
  rw [two_mul]
  nth_rw 2 [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro k hk
  let z (j : ℤ) : ℂ := 2 * Real.pi * Complex.I * j
  have hadd : z k - z n = z (k - n) := by simp [z, Int.cast_sub, mul_sub]
  have hconj : star (z n) = -z n := by apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im]
  have he : (⟪𝒮.A t (k - n) (z n • v n), v k⟫_ℂ).re = (⟪𝒮.A t (n - k) ((-z n) • v k), v n⟫_ℂ).re := by
    rw [H.hermitian t ht, neg_sub, ← Complex.conj_re ⟪z n • v n, 𝒮.A t (n - k) (v k)⟫_ℂ,
      inner_conj_symm, map_smul, inner_smul_left, inner_smul_right, ← hconj]
    rw [show (starRingEnd ℂ) (star (z n)) = z n from star_star _]
  change (⟪𝒮.A t (n - k) (z k • v k), v n⟫_ℂ).re + (⟪𝒮.A t (k - n) (z n • v n), v k⟫_ℂ).re = (⟪𝒮.A t (n - k) (z (k - n) • v k), v n⟫_ℂ).re
  rw [he, ← hadd, show z k - z n = z k + -z n from sub_eq_add_neg _ _, add_smul, map_add, inner_add_left, Complex.add_re]

private theorem entry_smul_real (𝒮 : CurveSystem F) (Λ t : ℝ) (j k : ℤ) (r : ℝ) (v : F) :
    𝒮.entry Λ t j k (r • v) = r • 𝒮.entry Λ t j k v := by
  let A := (𝒮.A t j).restrictScalars ℝ
  let M := (𝒮.M t j).restrictScalars ℝ
  let Q := (𝒮.Q t j k).restrictScalars ℝ
  change A (_ • (r • v)) + _ • M (r • v) + Q (r • v) = r • (A (_ • v) + _ • M v + Q v)
  rw [smul_comm (2 * Real.pi * Complex.I * k : ℂ) r v]
  simp only [map_smul, smul_add, smul_smul]
  rw [mul_comm (Λ⁻¹ * Real.log (freqWeight k)) r]

/-- The order-zero coefficient in the weighted energy bound. -/
def energyConst (m : ℕ) : ℝ := 3 * ((m : ℝ) + 1) * 2 ^ m + 3

/-- The spatial quadratic form, before subtracting the time derivative of the weights. -/
theorem IsAdmissible.spatial_energy (H : 𝒮.IsAdmissible T K B c κ) {t : ℝ} (ht : t ∈ Icc 0 T)
    (hΛ : 2 ≤ Λ) {m : ℕ} {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ (m : ℝ) + 1)
    (S : Finset ℤ) (V : ℤ → F) :
    let w (n : ℤ) := freqWeight n ^ q
    let v (n : ℤ) := w n • V n
    let x := finiteNorm S (fun n ↦ ‖v n‖)
    let y := finiteNorm S (fun n ↦ freqWeight n * ‖V n‖)
    (∑ n ∈ S, ∑ k ∈ S, (⟪w n • 𝒮.entry Λ t (n - k) k (V k), v n⟫_ℂ).re) ≤ Λ⁻¹ * K * (∑ n ∈ S, Real.log (freqWeight n) * ‖v n‖ ^ 2) +
        energyConst m * (B * x + mass c ((m : ℝ) + 1) * y) * x := by
  intro w v x y
  let U (k : ℤ) := ‖v k‖
  let Y (k : ℤ) := freqWeight k * ‖V k‖
  let Z (k : ℤ) := Real.sqrt (Real.log (freqWeight k)) * U k
  let C₀ : ℝ := ((m : ℝ) + 1) * 2 ^ m
  let a (j : ℤ) := freqWeight j * c j
  let b (j : ℤ) := freqWeight j ^ ((m : ℝ) + 1) * c j
  have ha : Summable a := by simpa [a] using H.summable_c ht 1
  have hb : Summable b := H.summable_c ht _
  have haB : ∑' j, a j ≤ B := by simpa [a, mass] using (H.mass_mono ht (show (1 : ℝ) ≤ 2 by norm_num)).trans H.sum_c
  have hbM : ∑' j, b j = mass c ((m : ℝ) + 1) := rfl
  have hΛ₀ : 0 ≤ Λ⁻¹ := inv_nonneg.mpr (by linarith)
  have hΛ₁ : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hU (n : ℤ) : 0 ≤ U n := norm_nonneg _
  have hY (n : ℤ) : 0 ≤ Y n := mul_nonneg (freqWeight_pos n).le (norm_nonneg _)
  have hZ (n : ℤ) : 0 ≤ Z n := mul_nonneg (Real.sqrt_nonneg _) (hU n)
  have hw (n : ℤ) : 0 ≤ w n := Real.rpow_nonneg (freqWeight_pos n).le _
  have hv (n : ℤ) : U n = w n * ‖V n‖ := by rw [show U n = ‖w n • V n‖ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
  have hc := H.nonneg_c ht
  have hk := H.nonneg_κ ht
  have ha₀ (j : ℤ) : 0 ≤ a j := mul_nonneg (freqWeight_pos j).le (hc j)
  have hb₀ (j : ℤ) : 0 ≤ b j := mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (hc j)
  have hX₀ : 0 ≤ finiteNorm S U := Real.sqrt_nonneg _
  have hXY : ∑ n ∈ S, ∑ k ∈ S, (a (n - k) * U k + b (n - k) * Y k) * U n ≤ (B * x + mass c ((m : ℝ) + 1) * y) * x :=
    (finite_pair_add ha hb ha₀ hb₀ hU hU hY).trans (by rw [hbM]; gcongr)
  have hXX : ∑ n ∈ S, ∑ k ∈ S, a (n - k) * U k * U n ≤ B * x * x := (finite_pair ha ha₀ hU hU).trans (by gcongr)
  have hZZ : ∑ n ∈ S, ∑ k ∈ S, κ (n - k) * Z k * Z n ≤ K * ∑ n ∈ S, Real.log (freqWeight n) * ‖v n‖ ^ 2 := by
    refine (finite_pair (H.summable_κ ht) hk hZ hZ).trans ?_
    have hZN : finiteNorm S Z * finiteNorm S Z = ∑ n ∈ S, Real.log (freqWeight n) * ‖v n‖ ^ 2 := by
      rw [← sq, finiteNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      simp [Z, U, mul_pow, norm_sqrt_log]
    rw [mul_assoc, hZN]
    exact mul_le_mul_of_nonneg_right H.sum_κ (Finset.sum_nonneg fun n _ ↦ by
      have := freqWeight_log_nonneg n
      positivity)
  have hbase (n k : ℤ) :
      ‖𝒮.A t (n - k) ((2 * Real.pi * Complex.I * (k - n : ℤ)) • v k)‖ ≤ a (n - k) * U k := by
    refine ((𝒮.A t (n - k)).le_opNorm _).trans ?_
    rw [norm_smul, norm_symbol, show k - n = -(n-k) by omega]
    calc
      _ ≤ c (n - k) * (freqWeight (-(n - k)) * U k) := by
        exact mul_le_mul (H.bound_A t ht _)
          (mul_le_mul_of_nonneg_right (abs_symbol_le_freqWeight _) (hU k)) (by positivity) (hc _)
      _ = _ := by rw [freqWeight_neg]; unfold a; ring
  have htransport : (∑ n ∈ S, ∑ k ∈ S, (⟪𝒮.A t (n - k) ((2 * Real.pi * Complex.I * k) • v k), v n⟫_ℂ).re) ≤ B * x * x := by
    have Hsum := Finset.sum_le_sum (s := S) fun n _ ↦ Finset.sum_le_sum (s := S) fun k _ ↦
      (re_inner_bound _ _).trans (mul_le_mul_of_nonneg_right (hbase n k) (hU n))
    rw [← transport_symm H ht S v] at Hsum
    have hp : 0 ≤ B * x * x := by
      have := H.nonneg_B ht
      have : 0 ≤ x := Real.sqrt_nonneg _
      positivity
    linarith [Hsum.trans hXX]
  have hmajor (n k : ℤ) :
      c (n-k) * (|w n - w k| * freqWeight k * ‖V k‖) ≤ C₀ * (a (n-k) * U k + b (n-k) * Y k) := by
    rw [hv]
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (weighted_commutator hq hq' n k) (norm_nonneg (V k))) (hc (n-k))
    convert hm using 1
    unfold a b Y C₀ w
    ring

  have hterm (n k : ℤ) :
      (⟪w n • 𝒮.entry Λ t (n-k) k (V k), v n⟫_ℂ).re ≤ (⟪𝒮.A t (n-k) ((2 * Real.pi * Complex.I * k) • v k), v n⟫_ℂ).re +
          (3 * C₀) * ((a (n-k) * U k + b (n-k) * Y k) * U n) +
          2 * (a (n-k) * U k * U n) + Λ⁻¹ * (κ (n-k) * Z k * Z n) := by
    let l := Real.log (freqWeight k)
    -- Apply the unweighted operator to the weighted sequence and bound the commutator.
    have hsplit : w n • 𝒮.entry Λ t (n-k) k (V k) = 𝒮.entry Λ t (n-k) k (v k) + (w n - w k) • 𝒮.entry Λ t (n-k) k (V k) := by
      change _ = 𝒮.entry Λ t (n-k) k (w k • V k) + _
      rw [entry_smul_real, sub_smul]; abel
    rw [hsplit, entry]
    simp only [inner_add_left, Complex.add_re]
    have hD : (⟪(w n-w k) • 𝒮.entry Λ t (n-k) k (V k), v n⟫_ℂ).re ≤ 3 * C₀ * (a (n-k)*U k + b (n-k)*Y k) * U n := by
      refine (re_inner_bound _ _).trans (mul_le_mul_of_nonneg_right ?_ (hU n))
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ |w n-w k| * ((3 * c (n-k)) * (freqWeight k * ‖V k‖)) := mul_le_mul_of_nonneg_left (H.norm_entry_le ht hΛ _ _ _) (abs_nonneg _)
        _ = 3 * (c (n-k) * (|w n-w k| * freqWeight k * ‖V k‖)) := by ring
        _ ≤ _ := by
          convert mul_le_mul_of_nonneg_left (hmajor n k) (by norm_num : (0 : ℝ) ≤ 3) using 1
          ring
    have hQ : (⟪𝒮.Q t (n-k) k (v k), v n⟫_ℂ).re ≤ a (n-k)*U k*U n := by
      refine (re_inner_bound _ _).trans (mul_le_mul_of_nonneg_right
        (((𝒮.Q t (n-k) k).le_opNorm _).trans ?_) (hU n))
      exact mul_le_mul_of_nonneg_right ((H.bound_Q t ht _ _).trans
        (le_mul_of_one_le_left (hc _) (one_le_freqWeight _))) (hU k)
    have hl : 0 ≤ l := freqWeight_log_nonneg _
    -- The product of square roots places one logarithmic weight on each sequence.
    have hM : (⟪(Λ⁻¹ * l) • 𝒮.M t (n-k) (v k), v n⟫_ℂ).re ≤ a (n-k)*U k*U n + Λ⁻¹ * (κ (n-k) * Z k * Z n) := by
      refine (re_inner_bound _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΛ₀ hl)]
      have hlog := (le_abs_self (l - Real.sqrt (Real.log (freqWeight n)) * Real.sqrt l)).trans (log_split n k)
      have hMc : ‖𝒮.M t (n-k) (v k)‖ ≤ κ (n-k) * U k := ((𝒮.M t (n-k)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (H.bound_M t ht _) (hU k))
      have hκ : Λ⁻¹ * κ (n-k) ≤ c (n-k) := (mul_le_mul hΛ₁ (H.le_c _) (hk _) (by norm_num)).trans_eq (one_mul _)
      calc
        _ ≤ Λ⁻¹ * l * (κ (n-k) * U k) * U n := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMc (mul_nonneg hΛ₀ hl)) (hU n)
        _ ≤ Λ⁻¹ * (Real.sqrt (Real.log (freqWeight n)) * Real.sqrt l + freqWeight (n-k)) *
            (κ (n-k) * U k) * U n := by
          have := hk (n-k)
          gcongr
          linarith
        _ = (Λ⁻¹ * κ (n-k)) * freqWeight (n-k) * U k * U n + Λ⁻¹ * (κ (n-k) * Z k * Z n) := by dsimp [l,Z]; ring
        _ ≤ _ := by
          have := (freqWeight_pos (n-k)).le
          unfold a
          rw [mul_comm (freqWeight (n-k))]
          gcongr
    have hh := add_le_add (add_le_add hM hQ) hD
    linarith
  have hsum := Finset.sum_le_sum (s := S) fun n _ ↦ Finset.sum_le_sum (s := S) fun k _ ↦ hterm n k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  let R := (B*x + mass c ((m : ℝ)+1)*y)*x
  have hR : B*x*x ≤ R := by
    have hm₀ : 0 ≤ mass c ((m : ℝ)+1) := tsum_nonneg hb₀
    have hy₀ : 0 ≤ y := Real.sqrt_nonneg _
    have hx₀ : 0 ≤ x := Real.sqrt_nonneg _
    dsimp [R]
    nlinarith [mul_nonneg (mul_nonneg hm₀ hy₀) hx₀]
  have hp := mul_le_mul_of_nonneg_left hXY (show 0 ≤ 3 * C₀ by positivity)
  have hz := mul_le_mul_of_nonneg_left hZZ hΛ₀
  refine hsum.trans ((add_le_add (add_le_add (add_le_add (htransport.trans hR) hp)
    (mul_le_mul_of_nonneg_left (hXX.trans hR) (by norm_num : (0 : ℝ) ≤ 2))) hz).trans ?_)
  dsimp only [R, C₀, energyConst]
  ring_nf
  exact le_rfl

/-- The Galerkin equation on the zero extension of a trajectory. -/
def IsGalerkin (𝒮 : CurveSystem F) (Λ T : ℝ) (S : Finset ℤ) (h V : ℝ → ℤ → F) : Prop := (∀ t ∈ Icc 0 T, ∀ n ∉ S, V t n = 0) ∧ ∀ t ∈ Icc 0 T, ∀ n,
    HasDerivWithinAt (V · n) (restrict S (fun k ↦ 𝒮.apply Λ t (V t) k + h t k) n) (Icc 0 T) t

theorem apply_finite (S : Finset ℤ) {V : ℤ → F} (hV : ∀ n ∉ S, V n = 0) (t : ℝ) (n : ℤ) :
    𝒮.apply Λ t V n = 𝒮.P t n (V n) + ∑ k ∈ S, 𝒮.entry Λ t (n-k) k (V k) := by
  unfold apply
  change _ + (∑' k, 𝒮.entry Λ t (n-k) k (V k)) = _
  rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [hV k hk])]

theorem galerkin_energy_step (hT : 0 < T) (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ) (hKT : (K+1)*T ≤ Λ) {m : ℕ} (hm : 1 ≤ m)
    {S : Finset ℤ} {V : ℝ → ℤ → F} (hV : 𝒮.IsGalerkin Λ T S h V) {d b α β : ℝ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hin : seqNorm ((m : ℝ)+1) (V 0) ≤ d)
    (hforc : ∀ t ∈ Icc 0 T, SeqSquare ((m : ℝ)+1) (h t) ∧ seqNorm ((m : ℝ)+1) (h t) ≤ b)
    (hlow : ∀ t ∈ Icc 0 T, seqNorm 1 (V t) ≤ α * seqNorm (exponent m K Λ t) (V t) + β) :
    ∀ t ∈ Icc 0 T, seqNorm m (V t) ≤ Real.exp ((2 * energyConst m * (B + mass c ((m : ℝ)+1) * α) + 1) * T) *
          (d + (b + energyConst m * mass c ((m : ℝ)+1) * β)) := by
  let q := exponent m K Λ
  let w (t : ℝ) (n : ℤ) := freqWeight n ^ q t
  let v (t : ℝ) (n : ℤ) := w t n • V t n
  let E (t : ℝ) := ∑ n ∈ S, ‖v t n‖ ^ 2
  let r := (K+1)/Λ
  let M := mass c ((m : ℝ)+1)
  let G := energyConst m
  let A := 2*G*(B+M*α)+1
  let C := b+G*M*β
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hK := H.nonneg_K h0
  have hB := H.nonneg_B h0
  have hM : 0 ≤ M := tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (H.nonneg_c h0 j)
  have hG : 0 ≤ G := by dsimp [G, energyConst]; positivity
  have hA : 1 ≤ A := le_add_of_nonneg_left (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hw (t : ℝ) (n : ℤ) : 0 ≤ w t n := Real.rpow_nonneg (freqWeight_pos n).le _
  have hn (t : ℝ) (n : ℤ) : ‖v t n‖ = w t n * ‖V t n‖ := by
    rw [show v t n = w t n • V t n from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw t n)]
  have heN (t : ℝ) (ht : t ∈ Icc 0 T) : √(E t) = seqNorm (q t) (V t) := by
    rw [seqNorm_finite _ S (hV.1 t ht), show E t = ∑ n ∈ S, ‖v t n‖ ^ 2 from rfl]
    simp only [hn, w]
  let e (t : ℝ) (n : ℤ) := -(r * Real.log (freqWeight n)) • v t n + w t n • (𝒮.apply Λ t (V t) n + h t n)
  let E' (t : ℝ) := ∑ n ∈ S, 2 * (⟪e t n, v t n⟫_ℂ).re
  have he (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivWithinAt E (E' t) (Icc 0 T) t := by
    have hq : HasDerivAt q (-r) t := by
      have hh := ((hasDerivAt_id t).const_mul r).const_sub ((m : ℝ)+1)
      exact hh.congr_deriv (by rw [mul_one])
    refine HasDerivWithinAt.fun_sum fun n hn' ↦ ?_
    have hw' : HasDerivWithinAt (fun u ↦ w u n)
        (-(r * Real.log (freqWeight n)) * w t n) (Icc 0 T) t := by
      convert (hq.const_rpow (freqWeight_pos n)).hasDerivWithinAt using 1
      ring
    have hV' := hV.2 t ht n
    simp only [restrict, ite_eq_left hn'] at hV'
    have hV'' : HasDerivWithinAt (v · n) (e t n) (Icc 0 T) t := by
      convert hw'.smul hV' using 1
      simp only [e, v, mul_smul]
      abel
    let := InnerProductSpace.rclikeToReal ℂ F
    simpa [real_inner_comm (e t n) (v t n), real_inner_eq_re_inner ℂ] using hV''.norm_sq
  have hdiff (t : ℝ) (ht : t ∈ Icc 0 T) : E' t ≤ A * E t + C ^ 2 := by
    let x := √(E t)
    let y := seqNorm 1 (V t)
    let z := ∑ n ∈ S, Real.log (freqWeight n) * ‖v t n‖ ^ 2
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hz : 0 ≤ z := Finset.sum_nonneg fun n _ ↦ mul_nonneg (freqWeight_log_nonneg n) (sq_nonneg _)
    have hq' := exponent_bounds hΛ hKT hK ht m
    have hsp := H.spatial_energy ht hΛ (show 1 ≤ q t from (by exact_mod_cast hm : (1 : ℝ) ≤ m).trans hq'.1)
      hq'.2 S (V t)
    change (∑ n ∈ S, ∑ k ∈ S, (⟪w t n • 𝒮.entry Λ t (n-k) k (V t k), v t n⟫_ℂ).re) ≤
      Λ⁻¹*K*z + G*(B*x + M*finiteNorm S (fun n ↦ freqWeight n * ‖V t n‖))*x at hsp
    have hy : finiteNorm S (fun n ↦ freqWeight n * ‖V t n‖) = y := by
      rw [show y = seqNorm 1 (V t) from rfl, seqNorm_finite 1 S (hV.1 t ht)]
      simp [finiteNorm]
    rw [hy] at hsp
    have hforce : (∑ n ∈ S, (⟪w t n • h t n, v t n⟫_ℂ).re) ≤ b*x := by
      refine (Finset.sum_le_sum fun n _ ↦ (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw t _)]
      refine (Real.sum_mul_le_sqrt_mul_sqrt S (fun n ↦ w t n * ‖h t n‖) (fun n ↦ ‖v t n‖)).trans ?_
      exact mul_le_mul_of_nonneg_right ((finiteNorm_le_seqNorm S ((hforc t ht).1.mono hq'.2)).trans
        ((((hforc t ht).1).norm_mono hq'.2).trans (hforc t ht).2)) hx
    have hzero (n : ℤ) : (⟪w t n • 𝒮.P t n (V t n), v t n⟫_ℂ).re = 0 := by
      have hh := H.skew t ht n (v t n) (v t n)
      have hr := congrArg Complex.re hh
      rw [Complex.neg_re, ← Complex.conj_re ⟪v t n, 𝒮.P t n (v t n)⟫_ℂ, inner_conj_symm] at hr
      have heq : w t n • 𝒮.P t n (V t n) = 𝒮.P t n (v t n) := (((𝒮.P t n).restrictScalars ℝ).map_smul (w t n) (V t n)).symm
      rw [heq]
      linarith
    have heq : E' t = 2 * (-(r*z) + (∑ n ∈ S, ∑ k ∈ S, (⟪w t n • 𝒮.entry Λ t (n-k) k (V t k), v t n⟫_ℂ).re) +
        ∑ n ∈ S, (⟪w t n • h t n, v t n⟫_ℂ).re) := by
      have hlog (n : ℤ) : (⟪-(r * Real.log (freqWeight n)) • v t n, v t n⟫_ℂ).re = -r * (Real.log (freqWeight n) * ‖v t n‖ ^ 2) := by
        change (⟪((-(r * Real.log (freqWeight n)) : ℝ) : ℂ) • v t n, v t n⟫_ℂ).re = _
        have hscalar : ⟪((-(r * Real.log (freqWeight n)) : ℝ) : ℂ) • v t n, v t n⟫_ℂ = -(r * Real.log (freqWeight n)) • ⟪v t n, v t n⟫_ℂ :=
          inner_smul_real_left (𝕜 := ℂ) _ _ _
        have hre : (⟪v t n, v t n⟫_ℂ).re = ‖v t n‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (v t n)).symm
        rw [hscalar, Complex.real_smul, Complex.re_ofReal_mul, hre]
        ring
      dsimp [E', e]
      simp only [apply_finite S (hV.1 t ht), smul_add, Finset.smul_sum, inner_add_left,
        sum_inner, Complex.add_re, Complex.re_sum, hzero, zero_add, hlog, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [z]
      ring
    rw [heq]
    have hyl : y ≤ α*x+β := by dsimp [x]; rw [heN t ht]; exact hlow t ht
    have hsub : Λ⁻¹*K*z ≤ r*z := by
      dsimp [r]
      rw [div_eq_mul_inv]
      have hΛ₀ : 0 ≤ Λ⁻¹ := inv_nonneg.mpr (by linarith)
      nlinarith [mul_nonneg hΛ₀ hz]
    have hE : x^2 = E t := Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hl := mul_le_mul_of_nonneg_right hyl (show 0 ≤ G*M*x by positivity)
    dsimp [A, C]
    nlinarith [sq_nonneg (x-C)]
  have he0 : E 0 ≤ d^2 := by
    have h := heN 0 h0
    have eq : q 0 = (m : ℝ)+1 := by simp [q, exponent]
    rw [eq] at h
    have hE₀ : 0 ≤ E 0 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [← Real.sq_sqrt hE₀, h]
    exact pow_le_pow_left₀ (seqNorm_nonneg _ _) hin _
  intro t ht
  exact (((SeqSquare.of_finite S (hV.1 t ht) (s := q t)).norm_mono (exponent_bounds hΛ hKT hK ht m).1).trans_eq
    (heN t ht).symm).trans (energy_gronwall hT hA hC hd he he0 hdiff t ht)

def lowConst (T B : ℝ) : ℝ := 2 * Real.exp ((2 * energyConst 1 * (B+B) + 1) * T)

def tameConst (T B : ℝ) (m : ℕ) : ℝ := Real.exp ((2 * energyConst m * B + 1) * T) * (2 + energyConst m * lowConst T B)

theorem galerkin_tame (hT : 0 < T) (H : 𝒮.IsAdmissible T K B c κ) (hΛ : 2 ≤ Λ) (hKT : (K+1)*T ≤ Λ)
    {S : Finset ℤ} {V : ℝ → ℤ → F} (hV : 𝒮.IsGalerkin Λ T S h V) {D : ℕ → ℝ}
    (hd : ∀ m : ℕ, seqNorm m (V 0) ≤ D m)
    (hh : ∀ m : ℕ, ∀ t ∈ Icc 0 T, SeqSquare m (h t) ∧ seqNorm m (h t) ≤ D m)
    (m : ℕ) (hm : 1 ≤ m) (t : ℝ) (ht : t ∈ Icc 0 T) :
    seqNorm m (V t) ≤ tameConst T B m * (D (m+1) + mass c ((m : ℝ)+1) * D 2) := by
  have hd₀ (j : ℕ) : 0 ≤ D j := (seqNorm_nonneg _ _).trans (hd j)
  have hc : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hK := H.nonneg_K hc
  have hmass (s : ℝ) : 0 ≤ mass c s := tsum_nonneg fun j ↦ mul_nonneg (Real.rpow_nonneg (freqWeight_pos j).le _) (H.nonneg_c hc j)
  have hEC (k : ℕ) : 0 ≤ energyConst k := by unfold energyConst; positivity
  have hforc (k : ℕ) (u : ℝ) (hu : u ∈ Icc 0 T) :
      SeqSquare ((k : ℝ)+1) (h u) ∧ seqNorm ((k : ℝ)+1) (h u) ≤ D (k+1) := by
    simpa using hh (k+1) u hu
  have hlow (u : ℝ) (hu : u ∈ Icc 0 T) : seqNorm 1 (V u) ≤ lowConst T B * D 2 := by
    have H₁ := galerkin_energy_step hT H hΛ hKT (m := 1) le_rfl hV
      (hd₀ 2) (hd₀ 2) zero_le_one (show (0 : ℝ) ≤ 0 from le_rfl) (by norm_num; exact hd 2)
      (fun u hu ↦ by norm_num only [Nat.cast_one, one_add_one_eq_two]; exact_mod_cast hh 2 u hu) (fun u hu ↦ by
        simpa using (SeqSquare.of_finite S (hV.1 u hu)).norm_mono (exponent_bounds hΛ hKT hK hu 1).1) u hu
    simp only [Nat.cast_one, one_add_one_eq_two, mul_one, mul_zero, add_zero] at H₁
    refine H₁.trans ?_
    have hb : mass c 2 ≤ B := H.sum_c
    norm_num [lowConst]
    rw [← two_mul (D 2)]
    have hhB := H.nonneg_B hc
    have hT₀ := hT.le
    have hD₀ := hd₀ 2
    have he := hEC 1
    have hh : Real.exp ((2 * energyConst 1 * (B + mass c 2) + 1) * T) ≤ Real.exp ((2 * energyConst 1 * (B+B) + 1) * T) := by
      apply Real.exp_le_exp.mpr
      gcongr
    nlinarith [mul_le_mul_of_nonneg_right hh hD₀]
  have hL : 0 ≤ lowConst T B := by unfold lowConst; positivity
  have hβ := mul_nonneg hL (hd₀ 2)
  refine (galerkin_energy_step hT H hΛ hKT hm hV (hd₀ _) (hd₀ _) (le_refl 0) hβ
    (by simpa using hd (m+1)) (hforc m) (fun u hu ↦ by simpa using hlow u hu) t ht).trans ?_
  simp only [mul_zero, add_zero, tameConst]
  rw [mul_assoc (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  nlinarith [mul_nonneg (mul_nonneg (hEC m) hL) (hd₀ (m+1)), mul_nonneg (hmass ((m : ℝ)+1)) (hd₀ 2)]

end CurveSystem

end GPFilament

end
