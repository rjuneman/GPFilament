/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.PathUniquenessFourier

/-! # Spatial Sobolev norms for the time jets of real curve paths -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.MotionLinear

open CurveMap LinearInverse TimeScaled PathUniqueness

variable {L T : ℝ} [Fact (0 < L)]

theorem graphCoeff_jet (hT : 0 < T) (w : graphSpace L T) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    seqJet T (graphCoeff w) j t =
      stateFourier L (mixedDeriv T j 0 (w.1 : ℝ → ℝ → StateValue) · t) := by
  let v := mapPath complexState w.1
  have he (τ : ℝ) : graphCoeff w τ = AddCircle.fourierCoeff (circleAt v τ) :=
    (graphCoeff_eq w τ).symm
  have hmap : (mixedDeriv T j 0 (v : ℝ → ℝ → EuclideanSpace ℂ (Fin 3)) · t) =
      complexState ∘ (mixedDeriv T j 0 (w.1 : ℝ → ℝ → StateValue) · t) :=
    funext fun s ↦ mixedDeriv_mapPath hT complexState j 0 w.1 s t
  change _ = AddCircle.fourierCoeff (toCircle L _)
  rw [← hmap]
  funext n
  unfold seqJet
  rw [show (fun τ ↦ graphCoeff w τ n) = fun τ ↦ AddCircle.fourierCoeff (circleAt v τ) n from
    funext fun τ ↦ congrFun (he τ) n]
  exact fourier_time_jet hT v j n ht

omit [Fact (0 < L)] in
private theorem circleL2_complexState {f : ℝ → StateValue} (hf : IsSmoothPeriodic L f) (p : ℕ) :
    circleL2 L (iteratedDeriv p (complexState ∘ f)) = circleL2 L (iteratedDeriv p f) := by
  unfold circleL2
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  have H := complexState.iteratedFDeriv_comp_left (hf.smooth.contDiffAt (x := s))
    (by simp : (p : ℕ∞ω) ≤ ∞)
  simp only [iteratedDeriv_eq_iteratedFDeriv]
  rw [H]
  exact congrArg (· ^ 2) (norm_complexState _)

/-- The Fourier norm of a smooth real state is bounded by the circle Sobolev norm. -/
theorem stateFourier_bound {f : ℝ → StateValue} (hf : IsSmoothPeriodic L f) (p : ℕ) :
    seqNorm p (stateFourier L f) ≤
      ((2 : ℝ)^p * (Real.sqrt L)⁻¹ * (1 + L^p)) * circleNorm L p f := by
  have hL : 0 < L := Fact.out
  have hg : IsSmoothPeriodic L (complexState ∘ f) :=
    ⟨complexState.contDiff.comp hf.smooth,hf.periodic.comp complexState⟩
  refine (coeff_L2_bound p hg).trans ?_
  have hzero := circleL2_complexState hf 0
  rw [iteratedDeriv_zero,iteratedDeriv_zero] at hzero
  rw [hzero,circleL2_complexState hf p,mul_assoc ((2 : ℝ)^p * (Real.sqrt L)⁻¹),add_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (by simpa using circleL2_iteratedDeriv_le (f := f) hL.le (Nat.zero_le p))
    (mul_le_mul_of_nonneg_left (circleL2_iteratedDeriv_le hL.le le_rfl) (by positivity))

theorem graphCoeff_spatial_jet_le (hT : 0 < T) (w : graphSpace L T) (j p : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    seqNorm p (seqJet T (graphCoeff w) j t) ≤
      ((2 : ℝ)^p * (Real.sqrt L)⁻¹ * (1 + L^p)) *
        circleNorm L p (mixedDeriv T j 0 (w.1 : ℝ → ℝ → StateValue) · t) := by
  rw [graphCoeff_jet hT w j ht]
  exact stateFourier_bound
    (pathSpace.smooth_space (⟨_,mixedDeriv_path hT j 0 w.1⟩ : pathSpace L T StateValue) t) p

/-- Conversion back to the circle with constants uniform over orders at most `m`. -/
theorem circleNorm_le_graphCoeff_jet (hT : 0 < T) (w : graphSpace L T) {m p : ℕ} (hp : p ≤ m)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    circleNorm L p (mixedDeriv T j 0 (w.1 : ℝ → ℝ → StateValue) · t) ≤
      (Real.sqrt (m + 1 : ℝ) * (Real.sqrt L * (max 1 L⁻¹)^m)) *
        seqNorm p (seqJet T (graphCoeff w) j t) := by
  have hL : 0 < L := Fact.out
  rw [graphCoeff_jet hT w j ht]
  let f := fun s ↦ mixedDeriv T j 0 (w.1 : ℝ → ℝ → StateValue) s t
  have hf : IsSmoothPeriodic L f :=
    pathSpace.smooth_space (⟨_,mixedDeriv_path hT j 0 w.1⟩ : pathSpace L T StateValue) t
  have hB : 0 ≤ Real.sqrt L * (max 1 L⁻¹)^m := by positivity
  have hLp (q : ℕ) (hq : q ≤ p) : (L⁻¹)^q ≤ (max 1 L⁻¹)^m :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hL.le) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (hq.trans hp))
  have hsqrt : Real.sqrt (p + 1 : ℝ) ≤ Real.sqrt (m + 1 : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hp)
  have hq (q : ℕ) (hq : q ≤ p) : circleL2 L (iteratedDeriv q f) ≤
      (Real.sqrt L * (max 1 L⁻¹)^m) * seqNorm p (stateFourier L f) :=
    (state_deriv_L2_le hf q).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hLp q hq) (Real.sqrt_nonneg _))
      (((stateFourier_rapid hf).square p).norm_mono (by exact_mod_cast hq))
      (seqNorm_nonneg _ _) hB)
  exact (circleNorm_le_of_L2_bound hL.le (mul_nonneg hB (seqNorm_nonneg _ _)) hq).trans
    ((mul_le_mul_of_nonneg_right hsqrt (mul_nonneg hB (seqNorm_nonneg _ _))).trans_eq (by ring))

end GPFilament.MotionLinear

end
