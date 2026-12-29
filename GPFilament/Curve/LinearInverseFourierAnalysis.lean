/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.LinearInverseSynthesis
public import GPFilament.Curve.NormalConvolution
public import GPFilament.Curve.CurveMapSegment
import all GPFilament.Curve.TimeScaledTranslate

/-! # Fourier analysis of the input paths -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff ENNReal

namespace GPFilament.LinearInverse

open CurveMap TimeScaled KernelFourier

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

theorem fourier_pointwise_rapid {f : ℝ → ℂ³} (hf : IsSmoothPeriodic L f) :
    IsRapid (AddCircle.fourierCoeff (toCircle L f)) := by
  refine isRapid_of_pointwise fun q ↦ ?_
  obtain ⟨p,hp⟩ := exists_nat_ge q
  let V := AddCircle.fourierCoeff (toCircle L f)
  refine ⟨2^p * (‖toCircle L f‖ + L^p * ‖toCircle L (iteratedDeriv p f)‖),fun n ↦ ?_⟩
  have H := congrArg norm (coeff_iterated hf p n)
  rw [norm_smul,norm_pow,show ‖angularFrequency L n‖ = _ from phase_norm Fact.out n,div_pow] at H
  have hL : 0 < L := Fact.out
  have He : |2 * Real.pi * n|^p * ‖V n‖ = L^p * ‖AddCircle.fourierCoeff (toCircle L (iteratedDeriv p f)) n‖ := by
    rw [H]
    dsimp only [V]
    field_simp [hL.ne']
  change freqWeight n ^ q * ‖V n‖ ≤ _
  calc
    _ ≤ freqWeight n ^ p * ‖V n‖ := mul_le_mul_of_nonneg_right
      (by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (one_le_freqWeight n) hp) (norm_nonneg _)
    _ ≤ (2^p * (1+|2*Real.pi*n|^p)) * ‖V n‖ :=
      mul_le_mul_of_nonneg_right (weight_pow n p) (norm_nonneg _)
    _ = 2^p * (‖V n‖ + L^p * ‖AddCircle.fourierCoeff (toCircle L (iteratedDeriv p f)) n‖) := by
      rw [mul_assoc,add_mul,one_mul,He]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (norm_coefficient_le _ _)
      (mul_le_mul_of_nonneg_left (norm_coefficient_le _ _) (by positivity))) (by positivity)

theorem norm_complexState (x : StateValue) : ‖complexState x‖ = ‖x‖ := by
  apply le_antisymm <;> apply nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
  all_goals
    simp only [← pow_two,EuclideanSpace.norm_sq_eq,complexState,coordinateMap_apply,
      Complex.ofRealCLM_apply,Complex.norm_real,le_refl]

theorem stateFourier_rapid {f : ℝ → StateValue} (hf : IsSmoothPeriodic L f) :
    IsRapid (stateFourier L f) :=
  fourier_pointwise_rapid ⟨complexState.contDiff.comp hf.smooth,hf.periodic.comp complexState⟩

private theorem angularFrequency_weight (n : ℤ) (p : ℕ) :
    freqWeight n^p ≤ (2:ℝ)^p * (1+L^p*‖angularFrequency L n‖^p) := by
  rw [show ‖angularFrequency L n‖ = _ from phase_norm Fact.out n,div_pow,
    show L^p * (|2*Real.pi*n|^p/L^p) = |2*Real.pi*n|^p from mul_div_cancel₀ _ (pow_ne_zero _ (Fact.out : 0 < L).ne')]
  exact weight_pow n p

theorem coeff_L2_bound (p : ℕ) {f : ℝ → ℂ³} (hf : IsSmoothPeriodic L f) :
    seqNorm p (AddCircle.fourierCoeff (toCircle L f)) ≤
      (2:ℝ)^p * (Real.sqrt L)⁻¹ *
        (circleL2 L f + L^p * circleL2 L (iteratedDeriv p f)) := by
  let v := AddCircle.fourierCoeff (toCircle L f)
  let w := AddCircle.fourierCoeff (toCircle L (iteratedDeriv p f))
  let a (n : ℤ) := (‖v n‖ : ℝ)
  let b (n : ℤ) := L^p * ‖w n‖
  have hL : 0 < L := Fact.out
  have hL' := Real.sqrt_pos.mpr hL
  have ha : IsRapid a := fun q ↦ ((fourier_pointwise_rapid hf) q).congr fun n ↦
    by simp [a,v]
  have hb : IsRapid b := by
    intro q
    have H := ((fourier_pointwise_rapid (hf.iteratedDeriv p)) q).mul_left (L^p)
    refine H.congr fun n ↦ ?_
    dsimp [b,w]
    rw [abs_of_nonneg (by positivity : 0 ≤ L^p * ‖AddCircle.fourierCoeff (toCircle L (iteratedDeriv p f)) n‖)]
    ring
  have hv := (fourier_pointwise_rapid hf).square (p:ℝ)
  have he (n : ℤ) : ‖weighted p v hv n‖ ≤ (2:ℝ)^p * ‖weighted 0 (a+b) ((rapid_add ha hb).square 0) n‖ := by
    change ‖freqWeight n ^ (p:ℝ) • v n‖ ≤ (2:ℝ)^p * ‖freqWeight n ^ (0:ℝ) • (a n+b n)‖
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (freqWeight_pos n).le _),Real.rpow_natCast,
      Real.rpow_zero,one_smul,Real.norm_of_nonneg (by dsimp [a,b]; positivity)]
    calc
      _ ≤ ((2:ℝ)^p * (1+L^p*‖angularFrequency L n‖^p)) * ‖v n‖ :=
        mul_le_mul_of_nonneg_right (angularFrequency_weight n p) (norm_nonneg _)
      _ = _ := by
        dsimp [a,b,w,v]
        rw [coeff_iterated hf p n,norm_smul,norm_pow]
        ring
  have Hnorm : ‖weighted p v hv‖ ≤ (2:ℝ)^p * ‖weighted 0 (a+b) ((rapid_add ha hb).square 0)‖ := by
    let x := weighted p v hv
    let y := weighted 0 (a+b) ((rapid_add ha hb).square 0)
    apply lp.norm_le_of_tsum_le (by norm_num : 0 < (2:ℝ≥0∞).toReal) (by positivity)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,mul_pow]
    have hy := (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) y).tsum_eq
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at hy
    rw [← hy]
    have hxS : Summable (fun n ↦ ‖x n‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) x).summable
    have hyS : Summable (fun n ↦ ‖y n‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) y).summable
    rw [← hyS.tsum_mul_left]
    apply hxS.tsum_le_tsum _ (hyS.mul_left _)
    intro n
    simpa only [x,y,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (he n) 2
  rw [norm_weighted,norm_weighted] at Hnorm
  have hA : seqNorm 0 a = seqNorm 0 v := by simp [seqNorm,a]
  have hB : seqNorm 0 b = L^p * seqNorm 0 w := by
    unfold seqNorm
    simp only [Real.rpow_zero,one_mul,b,Real.norm_of_nonneg (by positivity : 0 ≤ L^p * ‖w _‖)]
    have hw := (fourier_pointwise_rapid (hf.iteratedDeriv p)).square 0
    simp only [SeqSquare,Real.rpow_zero,one_mul] at hw
    simp_rw [mul_pow]
    rw [hw.tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg hL.le _)]
  have hP₀ := circleL2_parseval hf.smooth.continuous hf.periodic
  have hP₁ := circleL2_parseval (hf.iteratedDeriv p).smooth.continuous (hf.iteratedDeriv p).periodic
  change _ ≤ (2:ℝ)^p * (Real.sqrt L)⁻¹ * (circleL2 L f + L^p * circleL2 L (iteratedDeriv p f))
  rw [hP₀,hP₁]
  calc
    _ ≤ (2:ℝ)^p * seqNorm 0 (a+b) := Hnorm
    _ ≤ (2:ℝ)^p * (seqNorm 0 v + L^p * seqNorm 0 w) :=
      mul_le_mul_of_nonneg_left (by simpa only [hA,hB] using seqNorm_add 0 ha hb) (by positivity)
    _ = _ := by field_simp [hL'.ne']; ring

omit [Fact (0 < L)] in
private theorem translate_zero {v : C(AddCircle L,ℂ³)} : translateCircle 0 v = v := by
  ext x
  simp [translateCircle_apply]

private theorem circleSlice_deriv (hT : 0 < T) (v : pathSpace L T ℂ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ circleAt v t) (circleAt (pathSpace.derivTime hT v) t) (Icc 0 T) t := by
  have h := hasFDerivWithinAt_translatedPath hT v (x := (0,t)) ht
  have H := h.comp_hasDerivWithinAt t ((hasDerivAt_const t (0:ℝ)).prodMk
    (hasDerivAt_id' t)).hasDerivWithinAt (fun τ hτ ↦ show ((0:ℝ),τ) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hτ⟩)
  have hcomp : translatedPath v ∘ Prod.mk 0 = fun t ↦ circleAt v t :=
    funext fun _ ↦ by simp [translatedPath,circleAt,translate_zero]
  rw [hcomp] at H
  simpa [translatedPath,translateDifferential_apply,circleAt,translate_zero] using H

theorem fourier_time_smooth (hT : 0 < T) (v : pathSpace L T ℂ³) (n : ℤ) :
    ContDiffOn ℝ ∞ (fun t ↦ AddCircle.fourierCoeff (circleAt v t) n) (Icc 0 T) := by
  have H := (contDiffOn_translatedPath hT v).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun τ hτ ↦ show ((0:ℝ),τ) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hτ⟩)
  refine (((coefficient (L := L) (E := ℂ³) n).restrictScalars ℝ).contDiff.comp_contDiffOn H).congr ?_
  intro t _
  change coefficient n (circleAt v t) = coefficient n (translatedPath v (0,t))
  simp [translatedPath,circleAt,translate_zero]

theorem fourier_time_jet (hT : 0 < T) (v : pathSpace L T ℂ³) (j : ℕ) (n : ℤ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    iteratedDerivWithin j (fun τ ↦ AddCircle.fourierCoeff (circleAt v τ) n) (Icc 0 T) t =
      AddCircle.fourierCoeff (toCircle L (mixedDeriv T j 0 (v : ℝ → ℝ → ℂ³) · t)) n := by
  induction j generalizing v t with
  | zero => simp [mixedDeriv_zero_zero,circleAt]
  | succ j ih =>
    rw [iteratedDerivWithin_succ']
    have H (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
        derivWithin (fun τ ↦ AddCircle.fourierCoeff (circleAt v τ) n) (Icc 0 T) τ =
          AddCircle.fourierCoeff (circleAt (pathSpace.derivTime hT v) τ) n :=
      by
        let A : C(AddCircle L,ℂ³) →L[ℝ] ℂ³ := (coefficient n).restrictScalars ℝ
        change derivWithin (A ∘ fun τ ↦ circleAt v τ) (Icc 0 T) τ = A (circleAt (pathSpace.derivTime hT v) τ)
        exact (A.hasFDerivAt.comp_hasDerivWithinAt τ (circleSlice_deriv hT v hτ)).derivWithin
          (uniqueDiffOn_Icc hT τ hτ)
    rw [iteratedDerivWithin_congr H ht,ih _ ht,mixedDeriv_derivTime hT]

/-- Jointly smooth periodic input paths have uniformly rapid time derivatives, with
a Sobolev bound using the grade (2j+p) of the path. -/
theorem fourier_path_tame (hT : 0 < T) :
    ∃ C : ℕ → ℝ, (∀ p, 0 ≤ C p) ∧ ∀ v : pathSpace L T ℂ³,
      let V := fun t ↦ AddCircle.fourierCoeff (circleAt v t)
      IsSmoothSeq T V ∧ ∀ j p : ℕ, ∀ t ∈ Icc 0 T,
        seqNorm p (seqJet T V j t) ≤ C p * pathSeminorm Fact.out hT (2*j+p) v := by
  have hL : 0 < L := Fact.out
  let C (p : ℕ) := (2:ℝ)^p * (Real.sqrt L)⁻¹ * (1+L^p)
  have hC (p : ℕ) : 0 ≤ C p := by dsimp [C]; positivity
  refine ⟨C,hC,fun v ↦ ?_⟩
  let V := fun t ↦ AddCircle.fourierCoeff (circleAt v t)
  change IsSmoothSeq T V ∧ _
  have hjet (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqJet T V j t = AddCircle.fourierCoeff (toCircle L (mixedDeriv T j 0 (v : ℝ → ℝ → ℂ³) · t)) :=
    funext fun n ↦ fourier_time_jet hT v j n ht
  have hv (j : ℕ) (t : ℝ) :
      IsSmoothPeriodic L (mixedDeriv T j 0 (v : ℝ → ℝ → ℂ³) · t) :=
    pathSpace.smooth_space (⟨_,mixedDeriv_path hT j 0 v⟩ : pathSpace L T ℂ³) t
  have hb (j p : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      seqNorm p (seqJet T V j t) ≤ C p * pathSeminorm hL hT (2*j+p) v := by
    rw [hjet j t ht]
    refine (coeff_L2_bound p (hv j t)).trans ?_
    have he : iteratedDeriv p (mixedDeriv T j 0 (v : ℝ → ℝ → ℂ³) · t) =
        (mixedDeriv T j p (v : ℝ → ℝ → ℂ³) · t) := by
      induction p with
      | zero => simp
      | succ p ih => rw [iteratedDeriv_succ,ih]; exact funext fun s ↦ (mixedDeriv_succ_space hT j p v s t).symm
    dsimp only [C]
    rw [he,mul_assoc ((2:ℝ)^p * (Real.sqrt L)⁻¹),show (1+L^p) * pathSeminorm hL hT (2*j+p) v =
        pathSeminorm hL hT (2*j+p) v + L^p * pathSeminorm hL hT (2*j+p) v by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pathSeminorm_apply]
    exact add_le_add (circleL2_mixedDeriv_le_pathNorm hL hT (by omega) v ht)
      (mul_le_mul_of_nonneg_left (circleL2_mixedDeriv_le_pathNorm hL hT le_rfl v ht) (by positivity))
  refine ⟨⟨fourier_time_smooth hT v,fun j q ↦ ?_⟩,hb⟩
  obtain ⟨p,hp⟩ := exists_nat_ge q
  refine ⟨C p * pathSeminorm hL hT (2*j+p) v,fun t ht ↦ ?_⟩
  have hr : IsRapid (seqJet T V j t) := hjet j t ht ▸ fourier_pointwise_rapid (hv j t)
  exact ⟨hr,((hr.square p).norm_mono hp).trans (hb j p t ht)⟩

end GPFilament.LinearInverse

end
