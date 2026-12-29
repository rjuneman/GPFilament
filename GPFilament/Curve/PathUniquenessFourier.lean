/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseData

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.PathUniqueness

open CurveMap LinearInverse TimeScaled KernelFourier

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

local instance : InnerProductSpace ℝ ℂ³ := InnerProductSpace.complexToReal

variable {L T : ℝ} [Fact (0 < L)]

private theorem coeff_iterated {f : ℝ → ℂ³} (hf : IsSmoothPeriodic L f) (p : ℕ) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L (iteratedDeriv p f)) n =
      angularFrequency L n ^ p • AddCircle.fourierCoeff (toCircle L f) n := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ,fourierCoeff_derivative (hf.iteratedDeriv p),ih,
      ← smul_assoc,pow_succ',smul_eq_mul]
    rfl

/-- The order-`q` spatial derivative of a smooth real state is controlled by its
order-`q` Fourier norm. -/
theorem state_deriv_L2_le {f : ℝ → StateValue} (hf : IsSmoothPeriodic L f) (q : ℕ) :
    circleL2 L (iteratedDeriv q f) ≤
      Real.sqrt L * (L⁻¹)^q * seqNorm q (stateFourier L f) := by
  have hL : 0 < L := Fact.out
  let g := complexState ∘ f
  have hg : IsSmoothPeriodic L g := ⟨complexState.contDiff.comp hf.smooth,hf.periodic.comp complexState⟩
  have hn : circleL2 L (iteratedDeriv q g) = circleL2 L (iteratedDeriv q f) := by
    unfold circleL2
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    have H := complexState.iteratedFDeriv_comp_left (hf.smooth.contDiffAt (x := s))
      (by simp : (q:ℕ∞ω) ≤ ∞)
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [H]
    exact congrArg (·^2) (norm_complexState _)
  let V := stateFourier L f
  have hV : IsRapid V := fourier_pointwise_rapid hg
  rw [← hn,circleL2_parseval (hg.iteratedDeriv q).smooth.continuous (hg.iteratedDeriv q).periodic,
    show AddCircle.fourierCoeff (toCircle L (iteratedDeriv q g)) =
      (fun n ↦ angularFrequency L n ^ q • V n) from funext (coeff_iterated hg q)]
  change _ ≤ Real.sqrt L * (L⁻¹)^q * seqNorm q V
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  let A := (L⁻¹)^q
  have hA : 0 ≤ A := pow_nonneg (inv_nonneg.mpr hL.le) _
  have hS := (hV.square (q : ℝ))
  have hdom (n : ℤ) : ‖angularFrequency L n ^ q • V n‖ ≤
      A * (freqWeight n ^ (q:ℝ) * ‖V n‖) := by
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
  change Summable (fun n ↦ (freqWeight n ^ (q:ℝ) * ‖V n‖)^2) at hS
  have Hsum := hS.mul_left (A^2)
  have Hle (n : ℤ) :
      ‖angularFrequency L n ^ q • V n‖^2 ≤
        A^2 * (freqWeight n ^ (q:ℝ) * ‖V n‖)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hdom n) 2
  rw [← hS.tsum_mul_left]
  exact (Hsum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) Hle).tsum_le_tsum Hle Hsum

/-- The converse estimate for a smooth periodic state with spatially constant
last component. -/
theorem state_fourier_le_circleNorm (f : initialSpace L) (q : ℕ) :
    seqNorm q (stateFourier L f.1) ≤
      ((2:ℝ)^q * (Real.sqrt L)⁻¹ * (1+L^q)) * circleNorm L q f.1 :=
  initialCoeff_bound f q

end GPFilament.PathUniqueness
