/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.Paths
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging kernels with vanishing moments

Auxiliary to node S3 of `BLUEPRINT.md`: kernels on `(0, 1)` with vanishing moments, the resulting identities for averages, and bounds of averages in
`L²` of the circle.
-/

@[expose] public section

open Function Set Filter MeasureTheory
open scoped ContDiff Interval Topology

noncomputable section

namespace GPFilament

/-- A signed smooth averaging kernel with its first `G` moments cancelled. -/
structure MomentKernel (G : ℕ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ ∞ toFun
  support_sub_closed : tsupport toFun ⊆ Icc (1 / 4) (3 / 4)
  integral_one : (∫ x in (0 : ℝ)..1, toFun x) = 1
  integral_moment : ∀ k : ℕ, 0 < k → k ≤ G → (∫ x in (0 : ℝ)..1, x ^ k * toFun x) = 0

theorem MomentKernel.support_sub {G : ℕ} (K : MomentKernel G) : tsupport K.toFun ⊆ Ioo 0 1 :=
  fun x hx => ⟨by linarith [(K.support_sub_closed hx).1], by linarith [(K.support_sub_closed hx).2]⟩

private theorem moment_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Ioo 0 1) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ k * deriv f x) = -(k : ℝ) * (∫ x in (0 : ℝ)..1, x ^ (k - 1) * f x) := by
  have hz x (hx : x ∉ Ioo (0 : ℝ) 1) : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have hd x : HasDerivAt f (deriv f x) x := (hf.differentiable (by simp) x).hasDerivAt
  have hc : Continuous (deriv f) := (hf.deriv' (n := ∞)).continuous
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 1) (u := fun x : ℝ => x ^ k) (v := f)
    (u' := fun x => (k : ℝ) * x ^ (k - 1)) (v' := deriv f)
    (continuous_id.pow k).continuousOn hf.continuous.continuousOn
    (fun x _ => hasDerivAt_pow k x) (fun x _ => hd x)
    (((continuous_id.pow (k - 1)).const_mul (k : ℝ)).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)
  simpa only [hz 0 (by simp), hz 1 (by simp), mul_zero, sub_zero, zero_sub, mul_assoc,
    intervalIntegral.integral_const_mul, neg_mul] using hi

theorem smooth_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv j f) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv' (n := ∞)

private theorem tsupport_iteratedDeriv {f : ℝ → ℝ} (j : ℕ) :
    tsupport (iteratedDeriv j f) ⊆ tsupport f := by
  induction j with
  | zero => rw [iteratedDeriv_zero]
  | succ j ih => rw [iteratedDeriv_succ]; exact tsupport_deriv_subset.trans ih

private theorem moment_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ Ioo 0 1) (j k : ℕ) (hk : k ≤ j) :
    (∫ x in (0 : ℝ)..1, x ^ k * iteratedDeriv j f x) =
      if k = j then (-1 : ℝ) ^ j * j.factorial * (∫ x in (0 : ℝ)..1, f x) else 0 := by
  induction j generalizing k with
  | zero => obtain rfl : k = 0 := by omega
            simp
  | succ j ih =>
    rw [iteratedDeriv_succ, moment_deriv (smooth_iteratedDeriv hf j) ((tsupport_iteratedDeriv j).trans hs)]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_sub_one, Nat.succ.injEq]
      rw [ih k (by omega)]
      split_ifs with h
      · subst k
        simp only [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        ring
      · simp

private theorem positive_bump : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
    tsupport f ⊆ Icc (1 / 4) (3 / 4) ∧ 0 < ∫ x in (0 : ℝ)..1, f x := by
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  refine ⟨β, β.contDiff, ?_, ?_⟩
  · rw [β.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    dsimp [β] at hx
    constructor <;> linarith [hx.1, hx.2]
  · exact intervalIntegral.integral_pos (by norm_num) β.continuous.continuousOn (fun _ _ => β.nonneg)
      ⟨1 / 2, by constructor <;> norm_num, β.pos_of_mem_ball (by norm_num [Metric.mem_ball, β])⟩

theorem momentKernel_exists (G : ℕ) : Nonempty (MomentKernel G) := by
  obtain ⟨β, hβ, hsβ, hiβ⟩ := positive_bump
  have hs : tsupport β ⊆ Ioo 0 1 := fun x hx =>
    ⟨by linarith [(hsβ hx).1], by linarith [(hsβ hx).2]⟩
  induction G with
  | zero =>
    refine ⟨⟨fun x => (∫ y in (0 : ℝ)..1, β y)⁻¹ * β x, (by simpa only [smul_eq_mul] using hβ.const_smul (∫ y in (0 : ℝ)..1, β y)⁻¹), ?_, ?_,
      fun k hk hk' => by omega⟩⟩
    · refine (closure_mono (s := support _) (t := support β) ?_).trans hsβ
      intro x hx
      exact mem_support.mpr (fun hz => (mem_support.mp hx) (by simp [hz]))
    · rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hiβ.ne']
  | succ G ih =>
    obtain ⟨φ⟩ := ih
    let n := G + 1
    let b := iteratedDeriv n β
    let A := (-1 : ℝ) ^ n * n.factorial * (∫ x in (0 : ℝ)..1, β x)
    let c := (∫ x in (0 : ℝ)..1, x ^ n * φ.toFun x) / A
    have hb := smooth_iteratedDeriv hβ n
    have hsb := (tsupport_iteratedDeriv (f := β) n).trans hsβ
    have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (by exact_mod_cast n.factorial_ne_zero)) hiβ.ne'
    have hm k (hk : k ≤ n) :
        (∫ x in (0 : ℝ)..1, x ^ k * (φ.toFun x - c * b x)) =
          (∫ x in (0 : ℝ)..1, x ^ k * φ.toFun x) - c * (if k = n then A else 0) := by
      simp_rw [mul_sub, mul_left_comm (_ ^ k) c]
      have h₁ : IntervalIntegrable (fun x : ℝ => x ^ k * φ.toFun x) volume 0 1 :=
        ((continuous_id.pow k).mul φ.smooth.continuous).intervalIntegrable _ _
      have h₂ : IntervalIntegrable (fun x : ℝ => c * (x ^ k * b x)) volume 0 1 :=
        (((continuous_id.pow k).mul hb.continuous).const_mul c).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub h₁ h₂,
        intervalIntegral.integral_const_mul, moment_iteratedDeriv hβ hs n k hk]
    refine ⟨⟨fun x => φ.toFun x - c * b x, (by simpa only [smul_eq_mul] using φ.smooth.sub (hb.const_smul c)), ?_, ?_, ?_⟩⟩
    · have hcont : support (fun x => φ.toFun x - c * b x) ⊆ support φ.toFun ∪ support b := by
        intro x hx
        by_contra hn
        have hnot := not_or.mp (show ¬ (x ∈ support φ.toFun ∨ x ∈ support b) from hn)
        exact (mem_support.mp hx) (by simp [notMem_support.mp hnot.1, notMem_support.mp hnot.2])
      exact (closure_mono hcont).trans (by rw [closure_union]; exact union_subset φ.support_sub_closed hsb)
    · simpa [n, φ.integral_one] using hm 0 (Nat.zero_le n)
    · intro k hk hk'
      rw [hm k hk']
      by_cases he : k = n
      · subst k
        rw [ite_eq_left rfl, div_mul_cancel₀ _ hA, sub_self]
      · rw [ite_eq_right he, mul_zero, sub_zero, φ.integral_moment k hk (by dsimp [n] at he; omega)]

namespace MomentKernel

/-- The antiderivative of order `n` fixed to vanish at the right endpoint at each step. -/
def primitive {G : ℕ} (K : MomentKernel G) : ℕ → ℝ → ℝ
  | 0 => K.toFun
  | n + 1 => fun x => ∫ y in (1 : ℝ)..x, K.primitive n y

theorem continuous_primitive {G : ℕ} (K : MomentKernel G) (n : ℕ) : Continuous (K.primitive n) := by
  induction n with
  | zero => exact K.smooth.continuous
  | succ n ih => exact intervalIntegral.continuous_primitive (μ := volume) ih.intervalIntegrable 1

theorem hasDerivAt_primitive {G : ℕ} (K : MomentKernel G) (n : ℕ) (x : ℝ) :
    HasDerivAt (K.primitive (n + 1)) (K.primitive n x) x :=
  intervalIntegral.integral_hasDerivAt_right ((K.continuous_primitive n).intervalIntegrable 1 x)
    (K.continuous_primitive n).aestronglyMeasurable.stronglyMeasurableAtFilter
    (K.continuous_primitive n).continuousAt

@[simp] theorem primitive_succ_one {G : ℕ} (K : MomentKernel G) (n : ℕ) :
    K.primitive (n + 1) 1 = 0 := intervalIntegral.integral_same

@[simp] theorem primitive_one_zero {G : ℕ} (K : MomentKernel G) : K.primitive 1 0 = -1 := by
  change (∫ x in (1 : ℝ)..0, K.toFun x) = -1
  rw [intervalIntegral.integral_symm, K.integral_one]

private theorem moment_primitive_step {G : ℕ} (K : MomentKernel G) (n k : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ k * K.primitive (n + 1) x) =
      -(∫ x in (0 : ℝ)..1, x ^ (k + 1) * K.primitive n x) / (k + 1 : ℝ) := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := 1)
    (u := fun x : ℝ => x ^ (k + 1)) (v := K.primitive (n + 1))
    (u' := fun x => (k + 1 : ℝ) * x ^ k) (v' := K.primitive n)
    (continuous_id.pow (k + 1)).continuousOn (K.continuous_primitive _).continuousOn
    (fun x _ => by simpa [Nat.cast_succ] using hasDerivAt_pow (k + 1) x)
    (fun x _ => K.hasDerivAt_primitive n x)
    (((continuous_id.pow k).const_mul (k + 1 : ℝ)).intervalIntegrable _ _)
    ((K.continuous_primitive n).intervalIntegrable _ _)
  simp only [primitive_succ_one, mul_zero, pow_succ, zero_mul, sub_zero, zero_sub, mul_assoc,
    intervalIntegral.integral_const_mul] at h
  have hh : (∫ x in (0 : ℝ)..1, x ^ (k + 1) * K.primitive n x) =
      -((k + 1 : ℝ) * ∫ x in (0 : ℝ)..1, x ^ k * K.primitive (n + 1) x) := by
    simpa only [pow_succ, mul_assoc] using h
  rw [hh, neg_neg, mul_comm, mul_div_cancel_right₀ _ (by positivity)]

private theorem moment_primitive_zero {G : ℕ} (K : MomentKernel G) (n k : ℕ)
    (hp : 0 < k + n) (hG : k + n ≤ G) : (∫ x in (0 : ℝ)..1, x ^ k * K.primitive n x) = 0 := by
  induction n generalizing k with
  | zero => exact K.integral_moment k (by omega) (by omega)
  | succ n ih => rw [moment_primitive_step, ih (k + 1) (by omega) (by omega), neg_zero, zero_div]

theorem primitive_succ_zero {G : ℕ} (K : MomentKernel G) {n : ℕ} (hn : 0 < n) (hG : n ≤ G) :
    K.primitive (n + 1) 0 = 0 := by
  change (∫ x in (1 : ℝ)..0, K.primitive n x) = 0
  rw [intervalIntegral.integral_symm]
  simpa using congrArg Neg.neg (moment_primitive_zero K n 0 (by omega) (by omega))

end MomentKernel

section Averaging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral of a scalar kernel against a vector-valued trajectory. -/
def intervalAverage (a b : ℝ) (w : ℝ → ℝ) (f : ℝ → E) : E :=
  ∫ x in a..b, w x • f x

/-- Quantitative approximation from the vanishing moments, expressed using a kernel primitive. -/
theorem MomentKernel.average_sub_eq {G : ℕ} (K : MomentKernel G) {n : ℕ} (hn : 0 < n) (hG : n ≤ G + 1)
    {h : ℝ} (f : ℕ → ℝ → E) (hc : ∀ i, ContinuousOn (f i) (Icc 0 1))
    (hd : ∀ i x, x ∈ Icc 0 1 → HasDerivWithinAt (f i) (h • f (i + 1) x) (Icc 0 1) x) :
    intervalAverage 0 1 K.toFun (f 0) - f 0 0 = (-h) ^ n • intervalAverage 0 1 (K.primitive n) (f n) := by
  have hibp i : h • intervalAverage 0 1 (K.primitive (i + 1)) (f (i + 1)) =
      -(K.primitive (i + 1) 0 • f i 0) - intervalAverage 0 1 (K.primitive i) (f i) := by
    simp only [intervalAverage, ← intervalIntegral.integral_smul, smul_comm h]
    have he := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (a := 0) (b := 1) (u := K.primitive (i + 1)) (v := f i) (u' := K.primitive i)
      (v' := fun x => h • f (i + 1) x) (fun x _ => (K.hasDerivAt_primitive i x).hasDerivWithinAt)
      (fun x hx => by rw [uIcc_of_le zero_le_one] at hx ⊢; exact hd i x hx)
      ((K.continuous_primitive i).intervalIntegrable _ _)
      ((ContinuousOn.const_smul (hc (i + 1)) h).intervalIntegrable_of_Icc zero_le_one)
    simpa only [K.primitive_succ_one, zero_smul, zero_sub] using he
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      rw [pow_one, neg_smul, hibp 0, K.primitive_one_zero, neg_one_smul, neg_neg, neg_sub]
      rfl
    · rw [ih (by omega) (by omega), pow_succ, mul_smul, neg_smul, hibp n,
        K.primitive_succ_zero (Nat.pos_of_ne_zero hz) (by omega), zero_smul, neg_zero, zero_sub, neg_neg]

/-- Integration by parts moves any number of trajectory derivatives onto the kernel. -/
theorem MomentKernel.average_gain_eq {G : ℕ} (K : MomentKernel G) (i n : ℕ)
    {h : ℝ} (hh : h ≠ 0) (f : ℕ → ℝ → E) (hc : ∀ i, ContinuousOn (f i) (Icc 0 1))
    (hd : ∀ i x, x ∈ Icc 0 1 → HasDerivWithinAt (f i) (h • f (i + 1) x) (Icc 0 1) x) :
    intervalAverage 0 1 K.toFun (f (i + n)) =
      (-h⁻¹) ^ n • intervalAverage 0 1 (iteratedDeriv n K.toFun) (f i) := by
  have step k j : intervalAverage 0 1 (iteratedDeriv k K.toFun) (f (j + 1)) =
      (-h⁻¹) • intervalAverage 0 1 (iteratedDeriv (k + 1) K.toFun) (f j) := by
    let w := iteratedDeriv k K.toFun
    have hs := smooth_iteratedDeriv K.smooth k
    have hzero x (hx : x ∉ Ioo (0 : ℝ) 1) : w x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => hx (K.support_sub (tsupport_iteratedDeriv _ hz)))
    have he := intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
      (a := 0) (b := 1) (u := w) (v := f j) (u' := deriv w)
      (v' := fun x => h • f (j + 1) x)
      (fun x _ => ((hs.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt)
      (fun x hx => by rw [uIcc_of_le zero_le_one] at hx ⊢; exact hd j x hx)
      ((hs.deriv' (n := ∞)).continuous.intervalIntegrable _ _)
      ((ContinuousOn.const_smul (hc (j + 1)) h).intervalIntegrable_of_Icc zero_le_one)
    simp only [hzero 0 (by simp), hzero 1 (by simp), zero_smul, sub_zero, zero_sub,
      smul_comm (w _) h, intervalIntegral.integral_smul] at he
    rw [intervalAverage, intervalAverage, iteratedDeriv_succ]
    rw [← inv_smul_smul₀ hh (∫ x in (0 : ℝ)..1, w x • f (j + 1) x), he, smul_neg, neg_smul]
  have main k : intervalAverage 0 1 (iteratedDeriv k K.toFun) (f (i + n)) =
      (-h⁻¹) ^ n • intervalAverage 0 1 (iteratedDeriv (k + n) K.toFun) (f i) := by
    induction n generalizing k with
    | zero => simp
    | succ n ih => rw [← Nat.add_assoc, step k (i + n), ih (k + 1), ← mul_smul,
        ← pow_succ', show k + 1 + n = k + (n + 1) by omega]
  simpa using main 0

omit [CompleteSpace E] in
/-- The spatial `L²` norm of a parameter average is bounded by the uniform `L²` bound
of its integrands. -/
theorem circleL2_integral_le {L a b B : ℝ} (hL : 0 ≤ L) (hab : a ≤ b) (hB : 0 ≤ B)
    {f : ℝ → ℝ → E} (hf : ContinuousOn (uncurry f) (Icc 0 L ×ˢ Icc a b))
    (h : ∀ t ∈ Icc a b, circleL2 L (f · t) ≤ B) :
    circleL2 L (fun s => ∫ t in a..b, f s t) ≤ (b - a) * B := by
  let ν := volume.restrict (Ioc a b)
  have : IsFiniteMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  have hν : ν.real univ = b - a := by simp [ν, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hF : Integrable (fun x : ℝ × ℝ => ‖f x.1 x.2‖ ^ 2)
      ((volume.restrict (Ioc 0 L)).prod ν) := by
    dsimp only [ν]
    rw [Measure.prod_restrict]
    exact ((hf.norm.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hmean : ContinuousOn (fun s => ∫ t in a..b, f s t) (Icc 0 L) := by
    let g (s t : ℝ) := f (projIcc 0 L hL s) (projIcc a b hab t)
    have hg : Continuous (uncurry g) := hf.comp_continuous
      ((continuous_subtypeVal.comp (continuous_projIcc (h := hL))).prodMap
        (continuous_subtypeVal.comp (continuous_projIcc (h := hab)))) (fun x => ⟨(projIcc 0 L hL x.1).2, (projIcc a b hab x.2).2⟩)
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg a b).continuousOn.congr
      fun s hs => intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp [g, projIcc_of_mem hL hs, projIcc_of_mem hab ht]
  apply (sq_le_sq₀ (circleL2_nonneg _ _) (mul_nonneg (sub_nonneg.mpr hab) hB)).mp
  rw [circleL2_sq hL, mul_pow]
  calc
    _ ≤ ∫ s in (0 : ℝ)..L, (b - a) * ∫ t in a..b, ‖f s t‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on hL
        ((hmean.norm.pow 2).intervalIntegrable_of_Icc hL)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr (by
          simp_rw [intervalIntegral.integral_of_le hab]
          exact hF.integral_prod_left.const_mul _))
      intro s hs
      let g := f s
      have hg : ContinuousOn g (Icc a b) := hf.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hs, ht⟩)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
      have hmeas : AEStronglyMeasurable g ν :=
        (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      have hLp : MemLp (fun t => ‖g t‖) (ENNReal.ofReal 2) ν := MemLp.of_bound hmeas.norm C
        ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC t (Ioc_subset_Icc_self ht))
      have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (f := fun _ => (1 : ℝ))
        (g := fun t => ‖g t‖) hp (Eventually.of_forall fun _ => zero_le_one)
        (Eventually.of_forall fun _ => norm_nonneg _) (memLp_const 1) hLp
      simp only [one_mul, Real.rpow_two, integral_const, one_pow, smul_eq_mul, mul_one,
        hν, ← Real.sqrt_eq_rpow] at hcs
      have hnorm := (norm_integral_le_integral_norm (μ := ν) (f := g)).trans hcs
      change ‖∫ t in a..b, g t‖ ^ 2 ≤ (b - a) * (∫ t in a..b, ‖g t‖ ^ 2)
      simp only [intervalIntegral.integral_of_le hab]
      have hsquare := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rwa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab), Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hsquare
    _ = (b - a) * ∫ t in a..b, ∫ s in (0 : ℝ)..L, ‖f s t‖ ^ 2 := by
      simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hL,
        intervalIntegral.integral_of_le hab]
      rw [integral_integral_swap hF]
    _ ≤ _ := by
      have he : (∫ t in a..b, ∫ s in (0 : ℝ)..L, ‖f s t‖ ^ 2) ≤ (b - a) * B ^ 2 := by
        calc
          _ ≤ ∫ _t in a..b, B ^ 2 := by
            apply intervalIntegral.integral_mono_on hab
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (by
                simp_rw [intervalIntegral.integral_of_le hL]
                exact hF.integral_prod_right)) intervalIntegrable_const
            intro t ht
            rw [← circleL2_sq hL]
            exact pow_le_pow_left₀ (circleL2_nonneg _ _) (h t ht) 2
          _ = _ := by simp
      exact (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hab)).trans_eq (by ring)

section Shift

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An average along the segment of translations with direction `d`. -/
def shiftAverage (w : ℝ → ℝ) (d : X) (f : X → E) (x : X) : E :=
  intervalAverage 0 1 w (fun z => f (x + z • d))

omit [CompleteSpace E] in
theorem smooth_shift_integrand {U V : Set X} (hV : IsOpen V) {f : X → E} {w : ℝ → ℝ}
    {n : ℕ∞} (hf : ContDiffOn ℝ n f V) (hw : ContDiff ℝ n w) (d : X)
    (hUV : ∀ x ∈ U, ∀ z ∈ tsupport w, x + z • d ∈ V) :
    ContDiffOn ℝ n (fun p : X × ℝ => w p.2 • f (p.1 + p.2 • d)) (U ×ˢ Icc 0 1) := by
  intro p hp
  by_cases hz : p.2 ∈ tsupport w
  · have he : ContDiffAt ℝ n (fun q : X × ℝ => q.1 + q.2 • d) p := by fun_prop
    exact ((hw.contDiffAt.comp p contDiffAt_snd).smul
      ((hf _ (hUV p.1 hp.1 p.2 hz)).contDiffAt (hV.mem_nhds (hUV p.1 hp.1 p.2 hz)) |>.comp p he)).contDiffWithinAt
  · refine (contDiffWithinAt_const (c := (0 : E))).congr_of_eventuallyEq_of_mem ?_ hp
    have hZ : ∀ᶠ z in 𝓝 p.2, z ∉ tsupport w := (isClosed_tsupport w).isOpen_compl.mem_nhds hz
    filter_upwards [(continuous_snd.continuousAt.tendsto.eventually hZ).filter_mono nhdsWithin_le_nhds] with q hq
    simp [image_eq_zero_of_notMem_tsupport hq]

omit [CompleteSpace E] in
/-- A shift average is smooth on any open parameter set for which the support of the kernel
is translated into the smoothness domain of the input. -/
theorem contDiffOn_shiftAverage {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {f : X → E} {w : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hw : ContDiff ℝ ∞ w) (d : X)
    (hUV : ∀ x ∈ U, ∀ z ∈ tsupport w, x + z • d ∈ V) : ContDiffOn ℝ ∞ (shiftAverage w d f) U := by
  have h := smooth_shift_integrand hV hf hw d hUV
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  exact h.parametric_intervalIntegral hU

omit [CompleteSpace E] in
theorem hasFDerivAt_shiftAverage {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {f : X → E} {w : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hw : ContDiff ℝ ∞ w) (d : X)
    (hUV : ∀ x ∈ U, ∀ z ∈ tsupport w, x + z • d ∈ V) {x : X} (hx : x ∈ U) :
    HasFDerivAt (shiftAverage w d f) (shiftAverage w d (fderiv ℝ f) x) x := by
  have h := smooth_shift_integrand hV (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
    (hw.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) d hUV
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at h
  have hh := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (f := fun x z => w z • f (x + z • d)) (hU.mem_nhds hx) h
  have he : (∫ z in (0 : ℝ)..1, fderiv ℝ (fun y : X => w z • f (y + z • d)) x) =
      shiftAverage w d (fderiv ℝ f) x := by
    refine intervalIntegral.integral_congr fun z _ => ?_
    by_cases hz : z ∈ tsupport w
    · have hdiff := ((hf _ (hUV x hx z hz)).differentiableWithinAt (by simp)).differentiableAt
        (hV.mem_nhds (hUV x hx z hz))
      have hs : HasFDerivAt (fun y : X => y + z • d) (ContinuousLinearMap.id ℝ X) x :=
        (hasFDerivAt_id x).add_const _
      change fderiv ℝ (w z • (fun y : X => f (y + z • d))) x = _
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        ((hdiff.hasFDerivAt.comp x hs).const_smul (w z)).fderiv
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [← he]
  exact hh

omit [CompleteSpace E] in
theorem intervalIntegrable_shiftAverage {U V : Set X} (hV : IsOpen V) {f : X → E} {w : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hw : ContDiff ℝ ∞ w) (d : X)
    (hUV : ∀ x ∈ U, ∀ z ∈ tsupport w, x + z • d ∈ V) {x : X} (hx : x ∈ U) :
    IntervalIntegrable (fun z => w z • f (x + z • d)) volume 0 1 :=
  ((smooth_shift_integrand hV hf hw d hUV).continuousOn.comp (continuous_const.prodMk
    continuous_id).continuousOn (fun _ hz => ⟨hx, hz⟩)).intervalIntegrable_of_Icc zero_le_one

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem circleL2_finsetSum_le {ι : Type*} {L : ℝ} (hL : 0 ≤ L) (I : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ I, Continuous (f i)) : circleL2 L (∑ i ∈ I, f i) ≤ ∑ i ∈ I, circleL2 L (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [circleL2]
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have he j (hj : j ∈ I) := hf j (Finset.mem_insert_of_mem hj)
    have hcont : Continuous (∑ j ∈ I, f j) := by
      rw [show (∑ j ∈ I, f j) = fun a => ∑ j ∈ I, f j a from funext (fun x => Finset.sum_apply x I f)]
      exact continuous_finsetSum I he
    exact (circleL2_add_le hL (hf i (Finset.mem_insert_self _ _)) hcont).trans (add_le_add le_rfl (ih he))

end Shift
/-- Integration of a pointwise linear family whose trajectories are integrable. -/
def averageLinear {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℝ → V →ₗ[ℝ] E)
    (hf : ∀ v, IntervalIntegrable (fun t => f t v) volume 0 1) : V →ₗ[ℝ] E where
  toFun v := ∫ t in (0 : ℝ)..1, f t v
  map_add' u v := by simp only [map_add, intervalIntegral.integral_add (hf u) (hf v)]
  map_smul' c v := by simp only [map_smul, intervalIntegral.integral_smul, RingHom.id_apply]

omit [CompleteSpace E] in
@[simp] theorem averageLinear_apply {V : Type*} [AddCommGroup V] [Module ℝ V] (f : ℝ → V →ₗ[ℝ] E)
    (hf : ∀ v, IntervalIntegrable (fun t => f t v) volume 0 1) (v : V) :
    averageLinear f hf v = ∫ t in (0 : ℝ)..1, f t v := rfl

omit [CompleteSpace E] in
/-- A bounded kernel multiplies the uniform spatial `L²` bound of its integrands. -/
theorem circleL2_intervalAverage_le {L A B : ℝ} (hL : 0 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f : ℝ → ℝ → E} {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    (hf : ContinuousOn (uncurry f) (Icc 0 L ×ˢ Icc 0 1))
    (h : ∀ t ∈ Icc 0 1, |w t| ≤ A ∧ circleL2 L (f · t) ≤ B) :
    circleL2 L (fun s => intervalAverage 0 1 w (f s)) ≤ A * B := by
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.2) (Icc 0 L ×ˢ Icc 0 1) :=
    hw.comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have hf' : ContinuousOn (uncurry (fun s t => w t • f s t)) (Icc 0 L ×ˢ Icc 0 1) := hw'.smul hf
  have he := circleL2_integral_le hL zero_le_one (mul_nonneg hA hB) hf' (fun t ht => by
    change circleL2 L (w t • (f · t)) ≤ A * B
    rw [circleL2_const_smul, Real.norm_eq_abs]
    exact mul_le_mul (h t ht).1 (h t ht).2 (circleL2_nonneg _ _) hA)
  simpa only [sub_zero, one_mul, intervalAverage] using he

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem circleL2_translate {L : ℝ} {f : ℝ → E} (hf : Periodic f L) (a : ℝ) :
    circleL2 L (fun s => f (s + a)) = circleL2 L f := by
  unfold circleL2
  congr 1
  have h : Periodic (fun s => ‖f s‖ ^ 2) L := fun s => congrArg (fun z => ‖z‖ ^ 2) (hf s)
  exact (intervalIntegral.integral_comp_add_right (f := fun s => ‖f s‖ ^ 2) a).trans
    (by simpa only [zero_add, add_zero, add_comm] using h.intervalIntegral_add_eq a 0)

/-- A single nonnegative bound at every lower index for a family of continuous functions. -/
theorem exists_uniformOn_derivative_bound {a b : ℝ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, Continuous (f n)) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ m n, n ≤ m → ∀ t ∈ Icc a b, |f n t| ≤ B m := by
  choose C hC using fun n => isCompact_Icc.exists_bound_of_continuousOn (hf n).continuousOn (s := Icc a b)
  let B m := ∑ n ∈ Finset.range (m + 1), max 0 (C n)
  exact ⟨B, fun _ => Finset.sum_nonneg fun _ _ => le_max_left _ _, fun m n hn t ht =>
    ((hC n t ht).trans (le_max_right _ _)).trans (Finset.single_le_sum (fun _ _ => le_max_left _ _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))⟩

end Averaging
end GPFilament
