/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.OpMatrix
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Fourier coefficients used in the bounded kernel constructions -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal Interval

noncomputable section

namespace GPFilament

namespace KernelFourier

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G] {L : ℝ} [Fact (0 < L)]

omit [CompleteSpace E] [NormedSpace ℂ E] in
theorem circleIntegrable {f : AddCircle L → E} (hf : Continuous f) :
    Integrable f (AddCircle.haarAddCircle (T := L)) :=
  hf.integrable_of_hasCompactSupport (isClosed_closure.isCompact)

omit [CompleteSpace E] in
private theorem coefficient_bound (j : ℤ) (u : C(AddCircle L, E)) :
    ‖AddCircle.fourierCoeff u j‖ ≤ ‖u‖ := by
  rw [AddCircle.fourierCoeff]
  have h (x : AddCircle L) : ‖AddCircle.fourier (-j) x • u x‖ ≤ ‖u‖ := by
    simpa [norm_smul, AddCircle.fourier_apply] using u.norm_coe_le_norm x
  simpa using norm_integral_le_of_norm_le_const
    (μ := AddCircle.haarAddCircle (T := L)) (ae_of_all _ h)

/-- Evaluation of one Fourier coefficient as a continuous linear map. -/
def coefficient (j : ℤ) : C(AddCircle L, E) →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ AddCircle.fourierCoeff u j
      map_add' := fun u v ↦ congrFun (AddCircle.fourierCoeff_add (circleIntegrable u.continuous)
        (circleIntegrable v.continuous)) j
      map_smul' := fun a u ↦ AddCircle.fourierCoeff_const_smul u a j } 1 fun u ↦ by
    change ‖AddCircle.fourierCoeff u j‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using coefficient_bound j u

omit [CompleteSpace E] in
@[simp] theorem coefficient_apply (j : ℤ) (u : C(AddCircle L, E)) :
    coefficient j u = AddCircle.fourierCoeff u j := rfl

omit [CompleteSpace E] in
theorem norm_coefficient_le (j : ℤ) (u : C(AddCircle L, E)) : ‖coefficient j u‖ ≤ ‖u‖ :=
  coefficient_bound j u

/-- Applying a bounded linear map commutes with taking a Fourier coefficient. -/
theorem coefficient_map (A : E →L[ℂ] G) (u : C(AddCircle L, E)) (j : ℤ) :
    AddCircle.fourierCoeff (fun x ↦ A (u x)) j = A (coefficient j u) := by
  simp only [coefficient_apply, AddCircle.fourierCoeff, ← map_smul]
  exact A.integral_comp_comm ((circleIntegrable u.continuous).fourier_smul (-j))

omit [Fact (0 < L)] in
theorem fourier_mul_arg (j : ℤ) (x y : AddCircle L) :
    AddCircle.fourier j (x+y) = AddCircle.fourier j x * AddCircle.fourier j y := by
  simp only [AddCircle.fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

omit [CompleteSpace E] in
theorem coefficient_translate (j : ℤ) (u : C(AddCircle L, E)) (a : ℝ) :
    coefficient j (translateCircle a u) = AddCircle.fourier j (a : AddCircle L) • coefficient j u := by
  rw [coefficient_apply, coefficient_apply, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,
    AddCircle.fourierCoeff_eq_intervalIntegral _ _ a, zero_add]
  simp only [translateCircle_apply]
  have he (x : ℝ) :
      AddCircle.fourier j (a : AddCircle L) •
        (AddCircle.fourier (-j) ((x+a : ℝ) : AddCircle L) • u ((x+a : ℝ) : AddCircle L)) =
      AddCircle.fourier (-j) (x : AddCircle L) • u ((x : AddCircle L) + (a : AddCircle L)) := by
    rw [AddCircle.coe_add, fourier_mul_arg, smul_smul, mul_left_comm, ← AddCircle.fourier_add, add_neg_cancel,
      AddCircle.fourier_zero, mul_one]
  rw [smul_comm (AddCircle.fourier j (a : AddCircle L)) (1 / L)]
  congr 1
  rw [← intervalIntegral.integral_smul]
  let g (x : ℝ) := AddCircle.fourier j (a : AddCircle L) •
    (AddCircle.fourier (-j) (x : AddCircle L) • u (x : AddCircle L))
  calc
    _ = ∫ x in (0 : ℝ)..L, g (x+a) := intervalIntegral.integral_congr (fun x _ ↦ (he x).symm)
    _ = _ := by
      rw [intervalIntegral.integral_comp_add_right]
      simp only [zero_add, add_comm L a, g]

/-- Integration by parts for periodic functions, including Banach-valued functions. -/
theorem coefficient_deriv {f : ℝ → E} (hf : ContDiff ℝ 1 f) (hp : Periodic f L) {j : ℤ} (hj : j ≠ 0) :
    coefficient j (toCircle L f) =
      ((L : ℂ) / (2 * Real.pi * Complex.I * j)) • coefficient j (toCircle L (deriv f)) := by
  have hc : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hdp : Periodic (deriv f) L := fun x ↦ (deriv_comp_add_const f L x).symm.trans
    (congrArg (fun g ↦ deriv g x) (funext hp))
  let p (x : ℝ) := AddCircle.fourier (-j) (x : AddCircle L)
  let a : ℂ := 2 * Real.pi * Complex.I * j / L
  have h₁ (x : ℝ) : HasDerivAt p (-a * p x) x := by
    convert AddCircle.hasDerivAt_fourier_neg L j x using 1
    dsimp [a, p]
    ring
  have h₂ (x : ℝ) : HasDerivAt (fun x ↦ p x • f x)
      (p x • deriv f x + (-a * p x) • f x) x := by
    exact (h₁ x).smul (hdf x).hasDerivAt
  have h₃ : IntervalIntegrable (fun x ↦ p x • deriv f x) volume 0 L :=
    ((AddCircle.fourier (-j)).continuous.comp (AddCircle.continuous_mk' L)).smul hc |>.intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun x ↦ (-a * p x) • f x) volume 0 L :=
    ((continuous_const.mul
      ((AddCircle.fourier (-j)).continuous.comp (AddCircle.continuous_mk' L))).smul hf.continuous).intervalIntegrable _ _
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h₂ x) (h₃.add h₄)
  have hper : p L = p 0 := by
    dsimp [p]
    exact congrArg (AddCircle.fourier (-j)) (by simpa only [zero_add] using AddCircle.coe_add_period L 0)
  have hfper : f L = f 0 := by simpa using hp 0
  rw [intervalIntegral.integral_add h₃ h₄, hper, hfper, sub_self] at ht
  have hi : (∫ x in (0 : ℝ)..L, p x • deriv f x) = a • (∫ x in (0 : ℝ)..L, p x • f x) := by
    simp only [mul_smul] at ht
    rw [intervalIntegral.integral_smul, neg_smul, ← sub_eq_add_neg] at ht
    exact eq_of_sub_eq_zero ht
  have ha : a ≠ 0 := by
    dsimp [a]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hj)) (Complex.ofReal_ne_zero.mpr (Fact.out : 0 < L).ne')
  simp only [coefficient_apply, AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, zero_add,
    toCircle_apply hf.continuous hp, toCircle_apply hc hdp]
  change ((1/L : ℝ) • ∫ x in (0:ℝ)..L, p x • f x) =
    ((L : ℂ)/(2 * Real.pi * Complex.I * j)) • ((1/L : ℝ) • ∫ x in (0:ℝ)..L, p x • deriv f x)
  rw [hi, smul_comm ((L : ℂ)/(2 * Real.pi * Complex.I * j)) (1/L : ℝ)]
  congr 1
  rw [← mul_smul, show (L : ℂ)/(2*Real.pi*Complex.I*j) = a⁻¹ from by simp [a, inv_div],
    inv_mul_cancel₀ ha, one_smul]

def invFreq (j : ℤ) : ℝ := |(j : ℝ)|⁻¹

private theorem invFreq_sq_summable : Summable fun j ↦ invFreq j ^ 2 := by
  simpa [invFreq, Real.rpow_neg (abs_nonneg _), Real.rpow_two, inv_pow] using
    (Real.summable_abs_int_rpow (b := 2) (by norm_num))

private theorem scalar_square (u : C(AddCircle L, ℂ)) :
    Summable (fun j ↦ ‖coefficient j u‖ ^ 2) ∧ (∑' j, ‖coefficient j u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  let v := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := L)) ℂ u
  have hh := AddCircle.hasSum_sq_fourierCoeff v
  have h' : HasSum (fun j ↦ ‖coefficient j u‖ ^ 2)
      (∫ x, ‖u x‖ ^ 2 ∂AddCircle.haarAddCircle (T := L)) := by
    have he : (v : AddCircle L → ℂ) =ᵐ[AddCircle.haarAddCircle] u := ContinuousMap.coeFn_toLp AddCircle.haarAddCircle (p := 2) (𝕜 := ℂ) u
    convert hh using 1
    · funext j
      rw [coefficient_apply, AddCircle.fourierCoeff_congr_ae he]
    · exact integral_congr_ae (he.mono fun x hx ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) hx.symm)
  refine ⟨h'.summable, h'.tsum_eq.trans_le ?_⟩
  have hi : Integrable (fun x ↦ ‖u x‖ ^ 2) (AddCircle.haarAddCircle (T := L)) := (u.continuous.norm.pow 2).integrable_of_hasCompactSupport isClosed_closure.isCompact
  simpa using integral_mono hi (integrable_const (‖u‖ ^ 2)) fun x ↦
    pow_le_pow_left₀ (norm_nonneg _) (u.norm_coe_le_norm x) 2

/-- The reciprocal-frequency weight maps Fourier coefficients of a continuous function into
absolute summability, with a bound in the uniform norm. -/
theorem inverse_frequency_bound [FiniteDimensional ℂ E] :
    ∃ C ≥ 0, ∀ u : C(AddCircle L, E),
      Summable (fun j ↦ invFreq j * ‖coefficient j u‖) ∧
        ∑' j, invFreq j * ‖coefficient j u‖ ≤ C * ‖u‖ := by
  let J := Fin (Module.finrank ℂ E)
  let e : E ≃L[ℂ] (J → ℂ) := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let C₀ := √(∑' j, invFreq j ^ 2)
  let C := ‖e.symm.toContinuousLinearMap‖ * (Fintype.card J : ℝ) * C₀ * ‖e.toContinuousLinearMap‖
  refine ⟨C, by dsimp [C,C₀]; positivity, fun u ↦ ?_⟩
  let A (i : J) : E →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  let v (i : J) : C(AddCircle L, ℂ) := ⟨fun x ↦ A i (u x), (A i).continuous.comp u.continuous⟩
  have hV (i : J) : ‖v i‖ ≤ ‖e.toContinuousLinearMap‖ * ‖u‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
    change ‖e (u x) i‖ ≤ _
    exact (norm_le_pi_norm _ _).trans ((e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) (norm_nonneg _)))
  have hb (j : ℤ) : ‖coefficient j u‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ∑ i, ‖coefficient j (v i)‖ := by
    have he (i : J) : e (coefficient j u) i = coefficient j (v i) := (coefficient_map (A i) u j).symm
    rw [← e.symm_apply_apply (coefficient j u)]
    refine (e.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hn : 0 ≤ ∑ i, ‖coefficient j (v i)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    apply (pi_norm_le_iff_of_nonneg hn).2
    intro i
    rw [he]
    exact Finset.single_le_sum (f := fun i ↦ ‖coefficient j (v i)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
  have hf (S : Finset ℤ) (i : J) : ∑ j ∈ S, invFreq j * ‖coefficient j (v i)‖ ≤ C₀ * ‖v i‖ := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans ?_
    refine mul_le_mul (Real.sqrt_le_sqrt (invFreq_sq_summable.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)))
      ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg (v i))]
    exact Real.sqrt_le_sqrt (((scalar_square (v i)).1.sum_le_tsum S (fun _ _ ↦ sq_nonneg _)).trans (scalar_square (v i)).2)
  have hn (j : ℤ) : 0 ≤ invFreq j * ‖coefficient j u‖ := mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _)
  have hsum (S : Finset ℤ) : ∑ j ∈ S, invFreq j * ‖coefficient j u‖ ≤ C * ‖u‖ := calc
    _ ≤ ∑ j ∈ S, ‖e.symm.toContinuousLinearMap‖ * ∑ i, invFreq j * ‖coefficient j (v i)‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.mul_sum, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hb j) (inv_nonneg.mpr (abs_nonneg _))
    _ = ‖e.symm.toContinuousLinearMap‖ * ∑ i, ∑ j ∈ S, invFreq j * ‖coefficient j (v i)‖ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ∑ i : J, C₀ * (‖e.toContinuousLinearMap‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hf S i).trans
        (mul_le_mul_of_nonneg_left (hV i) (Real.sqrt_nonneg _))) (norm_nonneg _)
    _ = _ := by simp [C]; ring
  exact ⟨summable_of_sum_le hn hsum, Real.tsum_le_of_sum_le hn hsum⟩

/-- Fourier monomials with a vector coefficient. -/
def monomial (j : ℤ) (v : E) : C(AddCircle L, E) :=
  ⟨fun x ↦ AddCircle.fourier j x • v, (AddCircle.fourier j).continuous.smul continuous_const⟩

omit [CompleteSpace E] in
theorem norm_monomial_le (j : ℤ) (v : E) : ‖monomial (L := L) j v‖ ≤ ‖v‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ by
    change ‖AddCircle.fourier j x • v‖ ≤ ‖v‖
    simp [norm_smul, AddCircle.fourier_apply]

theorem summable_smooth_coeff [FiniteDimensional ℂ E] {w : ℝ → E} (hw : ContDiff ℝ 1 w)
    (hp : Periodic w L) : Summable fun j ↦ ‖coefficient j (toCircle L w)‖ := by
  obtain ⟨_,_,h⟩ := inverse_frequency_bound (L := L) (E := E)
  let d := toCircle L (deriv w)
  have he (j : ℤ) (hj : j ≠ 0) : ‖coefficient j (toCircle L w)‖ =
      (L/(2*Real.pi)) * (invFreq j * ‖coefficient j d‖) := by
    rw [coefficient_deriv hw hp hj, norm_smul, norm_div]
    simp [Complex.norm_I, invFreq, abs_of_pos (Fact.out : 0 < L),
      abs_of_pos Real.pi_pos, div_eq_mul_inv]
    ring
  let b (j : ℤ) := if j = 0 then ‖coefficient 0 (toCircle L w)‖ else 0
  have hb : Summable b := summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by simp [b, show j ≠ 0 from by simpa using hj]
  refine (hb.add ((h d).1.mul_left (L/(2*Real.pi)))).congr ?_
  intro j
  by_cases hj : j = 0
  · subst j
    simp [b, invFreq]
  · simpa only [b, ite_eq_right hj, zero_add] using (he j hj).symm

/-- The absolutely convergent Fourier series of a continuous vector-valued function. -/
theorem hasSum_monomial [FiniteDimensional ℂ E] (u : C(AddCircle L, E))
    (hu : Summable fun j ↦ ‖coefficient j u‖) :
    HasSum (fun j ↦ monomial j (coefficient j u)) u := by
  let f (j : ℤ) := monomial (L := L) j (coefficient j u)
  have hf : Summable fun j ↦ ‖f j‖ := hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ norm_monomial_le j _
  have hx (x : AddCircle L) : (∑' j, f j) x = u x := by
    let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
    apply e.injective
    funext i
    let A : E →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    let v : C(AddCircle L, ℂ) := ⟨fun y ↦ A (u y), A.continuous.comp u.continuous⟩
    have hc (j : ℤ) : AddCircle.fourierCoeff v j = A (coefficient j u) := coefficient_map A u j
    have hv : Summable (AddCircle.fourierCoeff v) := by
      apply Summable.of_norm
      rw [show (fun j ↦ ‖AddCircle.fourierCoeff v j‖) = fun j ↦ ‖A (coefficient j u)‖ from
        funext fun j ↦ congrArg norm (hc j)]
      exact (hu.mul_left ‖A‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ A.le_opNorm _
    change A ((∑' j, f j) x) = v x
    change A ((ContinuousMap.evalCLM ℂ x) (∑' j, f j)) = v x
    rw [(ContinuousMap.evalCLM ℂ x).map_tsum hf.of_norm]
    have hs : Summable fun j ↦ f j x := (ContinuousMap.evalCLM ℂ x).summable hf.of_norm
    change A (∑' j, f j x) = _
    rw [A.map_tsum hs]
    simpa [f, monomial, hc, smul_eq_mul, mul_comm] using (AddCircle.hasSum_fourier_series_apply_of_summable hv x).tsum_eq
  change HasSum f u
  rw [← (show (∑' j, f j) = u from ContinuousMap.ext hx)]
  exact hf.of_norm.hasSum

omit [CompleteSpace E] in
theorem coefficient_monomial_action {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (c : C(AddCircle L, E →L[ℂ] F)) (k n : ℤ) (v : E) :
    AddCircle.fourierCoeff (fun x ↦ c x (monomial k v x)) n = coefficient (n-k) c v := by
  change _ = (ContinuousLinearMap.apply ℂ F v) (coefficient (n-k) c)
  rw [← coefficient_map (ContinuousLinearMap.apply ℂ F v) c (n-k)]
  simp only [AddCircle.fourierCoeff, monomial, ContinuousMap.coe_mk, map_smul,
    ContinuousLinearMap.apply_apply, smul_smul, ← AddCircle.fourier_add, neg_sub, neg_add_eq_sub]

/-- It suffices to check a Fourier matrix on the vector-valued monomials. -/
theorem represents_of_monomial [FiniteDimensional ℂ E] (R : OpMatrix E)
    (P : C(AddCircle L, E) →L[ℂ] C(AddCircle L, E))
    (hP : ∀ n k v, coefficient n (P (monomial k v)) = R (n-k) k v) :
    R.Represents (fun u ↦ P u) := by
  intro w hw hp n
  let u := toCircle L w
  have hs := hasSum_monomial u (summable_smooth_coeff (hw.of_le (by simp)) hp)
  have hv := ((coefficient n).comp P).hasSum hs
  change _ = ∑' j, R j (n-j) (coefficient (n-j) u)
  refine hv.tsum_eq.symm.trans ?_
  simp only [ContinuousLinearMap.comp_apply, hP]
  simpa only [Equiv.subLeft_apply, sub_sub_cancel] using
    ((Equiv.subLeft n).tsum_eq (fun k ↦ R (n-k) k (coefficient k u))).symm

end KernelFourier

end GPFilament

end
