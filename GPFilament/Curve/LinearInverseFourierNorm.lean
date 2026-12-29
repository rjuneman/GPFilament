/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseFourierSeries
public import GPFilament.Curve.KernelFourier

/-! # The norm of a synthesized Fourier path -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace Interval

namespace GPFilament.LinearInverse

open TimeScaled CurveMap KernelFourier

variable {L T : ℝ} [Fact (0 < L)]

private theorem scalar_parseval (u : C(AddCircle L,ℂ)) :
    HasSum (fun n ↦ ‖AddCircle.fourierCoeff u n‖^2)
      (∫ x, ‖u x‖^2 ∂AddCircle.haarAddCircle) := by
  let v := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := L)) ℂ u
  have hv : (v : AddCircle L → ℂ) =ᵐ[AddCircle.haarAddCircle] u := ContinuousMap.coeFn_toLp _ _
  have H := AddCircle.hasSum_sq_fourierCoeff v
  rwa [AddCircle.fourierCoeff_congr_ae hv,integral_congr_ae (hv.mono (fun x h ↦ by rw [h]))] at H

/-- Parseval for a finite-dimensional Euclidean field. -/
theorem vector_parseval {ι : Type*} [Fintype ι] (u : C(AddCircle L,EuclideanSpace ℂ ι)) :
    HasSum (fun n ↦ ‖AddCircle.fourierCoeff u n‖^2)
      (∫ x, ‖u x‖^2 ∂AddCircle.haarAddCircle) := by
  classical
  let A (i : ι) : EuclideanSpace ℂ ι →L[ℂ] ℂ := EuclideanSpace.proj i
  let U (i : ι) : C(AddCircle L,ℂ) := ⟨A i ∘ u,(A i).continuous.comp u.continuous⟩
  have he (n : ℤ) (i : ι) :
      AddCircle.fourierCoeff (U i) n = AddCircle.fourierCoeff u n i := coefficient_map (A i) u n
  have H := hasSum_sum (s := Finset.univ) (fun i _ ↦ scalar_parseval (U i))
  have hi (i : ι) : Integrable (fun x ↦ ‖U i x‖^2) (AddCircle.haarAddCircle (T := L)) :=
    ((U i).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ (fun i _ ↦ hi i)] at H
  rw [show (fun n ↦ ‖AddCircle.fourierCoeff u n‖^2) =
      fun n ↦ ∑ i, ‖AddCircle.fourierCoeff (U i) n‖^2 from funext fun n ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp_rw [he] ]
  convert H using 2
  exact funext fun x ↦ EuclideanSpace.norm_sq_eq (u x)

theorem circleL2_parseval {ι : Type*} [Fintype ι] {f : ℝ → EuclideanSpace ℂ ι}
    (hf : Continuous f) (hp : Periodic f L) :
    circleL2 L f = Real.sqrt L * seqNorm 0 (AddCircle.fourierCoeff (toCircle L f)) := by
  have hL : 0 < L := Fact.out
  have H := (vector_parseval (toCircle L f)).tsum_eq
  rw [AddCircle.integral_haarAddCircle,← AddCircle.integral_preimage L 0,
    zero_add,← intervalIntegral.integral_of_le hL.le] at H
  simp_rw [toCircle_apply hf hp] at H
  unfold circleL2 seqNorm
  simp only [Real.rpow_zero,one_mul]
  rw [H,← Real.sqrt_mul hL.le,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hL.ne',one_mul]

/-- The circle coefficients of a synthesized mixed derivative. -/
theorem synthesized_coeff {ι : Type*} [Fintype ι] {V : ℝ → ℤ → EuclideanSpace ℂ ι}
    (hV : IsSmoothSeq T V) {f : pathSpace L T (EuclideanSpace ℂ ι)}
    (hf : ∀ j q s t, t ∈ Icc 0 T →
      mixedDeriv T j q (f : ℝ → ℝ → EuclideanSpace ℂ ι) s t =
        ∑' n, fourierJet L T V j q s t n)
    (hT : 0 < T) (j q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AddCircle.fourierCoeff (toCircle L (mixedDeriv T j q (f : ℝ → ℝ → EuclideanSpace ℂ ι) · t)) =
      fun n ↦ angularFrequency L n ^ q • seqJet T V j t n := by
  let H : pathSpace L T (EuclideanSpace ℂ ι) := ⟨_,mixedDeriv_path hT j q f⟩
  let c (n : ℤ) := angularFrequency L n ^ q • seqJet T V j t n
  have hc : Summable (fun n ↦ ‖c n‖) := by
    have H := fourierJet_summable (L := L) hV j q 0 t ht
    simpa only [fourierJet,wave,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,c] using H
  apply AddCircle.fourierCoeff_eq_of_hasSum_of_summable_norm _ hc
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [toCircle_apply (pathSpace.smooth_space H t).smooth.continuous (pathSpace.periodic H t)]
  change HasSum _ (mixedDeriv T j q (f : ℝ → ℝ → EuclideanSpace ℂ ι) s t)
  rw [hf j q s t ht]
  have HS := (fourierJet_summable (L := L) hV j q s t ht).of_norm.hasSum
  have he (n : ℤ) : fourierJet L T V j q s t n = AddCircle.fourier n (s : AddCircle L) • c n := by
    rw [← wave_eq,fourierJet,show c n = _ from rfl,smul_smul,mul_comm (wave L n s)]
  rw [show (fun n ↦ AddCircle.fourier n (s : AddCircle L) • c n) = fourierJet L T V j q s t from
    (funext he).symm]
  exact HS

theorem synthesized_mixed_bound {ι : Type*} [Fintype ι] {V : ℝ → ℤ → EuclideanSpace ℂ ι}
    (hV : IsSmoothSeq T V) {f : pathSpace L T (EuclideanSpace ℂ ι)}
    (hf : ∀ j q s t, t ∈ Icc 0 T →
      mixedDeriv T j q (f : ℝ → ℝ → EuclideanSpace ℂ ι) s t =
        ∑' n, fourierJet L T V j q s t n)
    (hT : 0 < T) (j q : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    circleL2 L (mixedDeriv T j q (f : ℝ → ℝ → EuclideanSpace ℂ ι) · t) ≤
      Real.sqrt L * (L⁻¹)^q * seqNorm q (seqJet T V j t) := by
  let H : pathSpace L T (EuclideanSpace ℂ ι) := ⟨_,mixedDeriv_path hT j q f⟩
  have hH := pathSpace.smooth_space H t
  have hL : 0 < L := Fact.out
  rw [circleL2_parseval hH.smooth.continuous hH.periodic,synthesized_coeff hV hf hT j q ht]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  let A := (L⁻¹)^q
  have hA : 0 ≤ A := pow_nonneg (inv_nonneg.mpr hL.le) _
  have hV' : IsRapid (seqJet T V j t) := ((hV.2 j 0).choose_spec t ht).1
  have hS := (hV'.square (q : ℝ))
  have hdom (n : ℤ) : ‖angularFrequency L n ^ q • seqJet T V j t n‖ ≤
      A * (freqWeight n ^ (q:ℝ) * ‖seqJet T V j t n‖) := by
    rw [norm_smul,norm_pow,Real.rpow_natCast]
    have hl : ‖angularFrequency L n‖ ≤ L⁻¹ * freqWeight n := by
      have hh : ‖angularFrequency L n‖ = |2*Real.pi*(n:ℝ)| / L := by
        unfold angularFrequency
        simp [Real.norm_eq_abs,abs_mul,abs_of_pos hL]
      rw [hh,div_eq_mul_inv,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
      exact nonneg_le_nonneg_of_sq_le_sq (freqWeight_pos n).le (by
        simpa only [← pow_two,sq_abs,freqWeight_sq] using
          (le_add_of_nonneg_left (a := (2 * Real.pi * n) ^ 2) zero_le_one))
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hl q) (norm_nonneg _)).trans_eq
      (by dsimp only [A]; rw [mul_pow,mul_assoc])
  unfold seqNorm
  simp only [Real.rpow_zero,one_mul]
  change _ ≤ A * _
  rw [← Real.sqrt_sq hA,← Real.sqrt_mul (sq_nonneg A)]
  apply Real.sqrt_le_sqrt
  change Summable (fun n ↦ (freqWeight n ^ (q:ℝ) * ‖seqJet T V j t n‖)^2) at hS
  have Hsum := hS.mul_left (A^2)
  have Hle (n : ℤ) :
      ‖angularFrequency L n ^ q • seqJet T V j t n‖^2 ≤
        A^2 * (freqWeight n ^ (q:ℝ) * ‖seqJet T V j t n‖)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdom n) 2
  rw [← hS.tsum_mul_left]
  exact (Hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) Hle).tsum_le_tsum Hle Hsum

end GPFilament.LinearInverse

end
