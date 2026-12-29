/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.TimeScaledBasic
public import Mathlib.Analysis.MeanInequalities

/-! # Interpolation for matrix masses and sequence norms -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace

namespace GPFilament

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

private theorem weightedMass_interpolate {u : ℤ → ℝ} (hu : ∀ l, 0 ≤ u l)
    {a b θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (ha : Summable fun l ↦ freqWeight l ^ a * u l)
    (hb : Summable fun l ↦ freqWeight l ^ b * u l) :
    (∑' l, freqWeight l ^ ((1-θ)*a+θ*b) * u l) ≤
      (∑' l, freqWeight l ^ a * u l) ^ (1-θ) *
        (∑' l, freqWeight l ^ b * u l) ^ θ := by
  by_cases h0 : θ = 0
  · subst θ; simp
  by_cases h1 : θ = 1
  · subst θ; simp
  have ht : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
  have ht' : 0 < 1-θ := sub_pos.mpr (lt_of_le_of_ne hθ.2 h1)
  let A (l : ℤ) := freqWeight l ^ a * u l
  let B (l : ℤ) := freqWeight l ^ b * u l
  have hA (l : ℤ) : 0 ≤ A l := mul_nonneg (Real.rpow_nonneg (freqWeight_pos l).le _) (hu l)
  have hB (l : ℤ) : 0 ≤ B l := mul_nonneg (Real.rpow_nonneg (freqWeight_pos l).le _) (hu l)
  have hpq : Real.HolderConjugate (1-θ)⁻¹ θ⁻¹ := by
    apply Real.holderConjugate_iff.mpr
    refine ⟨(one_lt_inv₀ ht').mpr (by linarith),?_⟩
    simp
  have hAp (l : ℤ) : (A l ^ (1-θ)) ^ ((1-θ)⁻¹) = A l := by
    rw [← Real.rpow_mul (hA l),mul_inv_cancel₀ ht'.ne',Real.rpow_one]
  have hBq (l : ℤ) : (B l ^ θ) ^ θ⁻¹ = B l := by
    rw [← Real.rpow_mul (hB l),mul_inv_cancel₀ ht.ne',Real.rpow_one]
  have he (l : ℤ) : A l ^ (1-θ) * B l ^ θ = freqWeight l ^ ((1-θ)*a+θ*b) * u l := by
    by_cases hz : u l = 0
    · simp [A,B,hz,Real.zero_rpow ht.ne',Real.zero_rpow ht'.ne']
    have hx : 0 < u l := lt_of_le_of_ne (hu l) (Ne.symm hz)
    change (freqWeight l ^ a * u l) ^ (1-θ) * (freqWeight l ^ b * u l) ^ θ = _
    rw [Real.mul_rpow (Real.rpow_nonneg (freqWeight_pos l).le _) (hu l),
      Real.mul_rpow (Real.rpow_nonneg (freqWeight_pos l).le _) (hu l),
      ← Real.rpow_mul (freqWeight_pos l).le,← Real.rpow_mul (freqWeight_pos l).le]
    calc
      _ = (freqWeight l ^ (a*(1-θ)) * freqWeight l ^ (b*θ)) * (u l ^ (1-θ) * u l ^ θ) := by ring
      _ = _ := by
        rw [← Real.rpow_add (freqWeight_pos l),← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
        congr 2; ring
  have H := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg
    (f := fun l ↦ A l ^ (1-θ)) (g := fun l ↦ B l ^ θ) hpq
    (fun l ↦ Real.rpow_nonneg (hA l) _) (fun l ↦ Real.rpow_nonneg (hB l) _)
    (by simpa only [hAp] using ha) (by simpa only [hBq] using hb)
  simpa only [he,hAp,hBq,one_div,inv_inv] using H

omit [FiniteDimensional ℂ F] in
/-- C17, interpolation of masses and of Sobolev norms. -/
theorem mass_interpolate {R : OpMatrix F} (hR : IsRapid fun l ↦ R l) {a b θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    R.mass ((1 - θ) * a + θ * b) ≤ R.mass a ^ (1 - θ) * R.mass b ^ θ
    := weightedMass_interpolate (fun l ↦ norm_nonneg (R l)) hθ (hR a) (hR b)

omit [FiniteDimensional ℂ F] [NormedSpace ℂ F] in
theorem seqNorm_interpolate {V : ℤ → F} (hV : IsRapid V) {a b θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    seqNorm ((1 - θ) * a + θ * b) V ≤ seqNorm a V ^ (1 - θ) * seqNorm b V ^ θ := by
  have H (s : ℝ) (l : ℤ) : (freqWeight l ^ s * ‖V l‖) ^ 2 = freqWeight l ^ (2*s) * ‖V l‖ ^ 2 := by
    rw [mul_pow,← Real.rpow_natCast,← Real.rpow_mul (freqWeight_pos l).le]
    norm_num [mul_comm s]
  have ha : Summable fun l ↦ freqWeight l ^ (2*a) * ‖V l‖^2 := by
    simpa only [SeqSquare,H] using hV.square a
  have hb : Summable fun l ↦ freqWeight l ^ (2*b) * ‖V l‖^2 := by
    simpa only [SeqSquare,H] using hV.square b
  have h := weightedMass_interpolate (fun l ↦ sq_nonneg ‖V l‖) hθ ha hb
  have he : (1-θ)*(2*a)+θ*(2*b) = 2*((1-θ)*a+θ*b) := by ring
  rw [he] at h
  simp only [← H] at h
  have hroot := Real.sqrt_le_sqrt h
  unfold seqNorm
  rw [Real.sqrt_mul (Real.rpow_nonneg (tsum_nonneg fun _ ↦ sq_nonneg _) _)] at hroot
  simpa only [Real.sqrt_eq_rpow,← Real.rpow_mul (tsum_nonneg fun _ ↦ sq_nonneg _),mul_comm (1-θ) (1/2),mul_comm θ (1/2)] using hroot

end GPFilament

end
