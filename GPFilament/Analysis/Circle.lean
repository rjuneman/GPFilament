/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

open scoped BigOperators ContDiff Interval RealInnerProductSpace
open Filter MeasureTheory

noncomputable section

namespace GPFilament

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth function on the circle `ℝ / Lℤ`. -/
structure IsSmoothPeriodic (L : ℝ) (f : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : Function.Periodic f L

variable {L : ℝ} {f g : ℝ → E}

namespace IsSmoothPeriodic

theorem zero : IsSmoothPeriodic L (0 : ℝ → E) :=
  ⟨contDiff_const, fun _ => rfl⟩

theorem add (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) :
    IsSmoothPeriodic L (f + g) :=
  ⟨hf.smooth.add hg.smooth, fun s => by simp only [Pi.add_apply, hf.periodic s, hg.periodic s]⟩

theorem finsetSum {ι : Type*} (s : Finset ι) (u : ι → ℝ → E)
    (hu : ∀ i ∈ s, IsSmoothPeriodic L (u i)) : IsSmoothPeriodic L (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (L := L) (E := E))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

theorem const_smul (hf : IsSmoothPeriodic L f) (a : ℝ) :
    IsSmoothPeriodic L (a • f) :=
  ⟨hf.smooth.const_smul a, fun s => by simp only [Pi.smul_apply, hf.periodic s]⟩

theorem iteratedDeriv (hf : IsSmoothPeriodic L f) (q : ℕ) :
    IsSmoothPeriodic L (_root_.iteratedDeriv q f) := by
  refine ⟨?_, fun s => ?_⟩
  · induction q with
    | zero => simpa only [iteratedDeriv_zero] using hf.smooth
    | succ q ih =>
      rw [iteratedDeriv_succ]
      exact ContDiff.deriv' (n := ∞) (by simpa using ih)
  · have h := congrFun (iteratedDeriv_comp_add_const q f L) s
    rw [funext hf.periodic] at h
    exact h.symm

theorem deriv (hf : IsSmoothPeriodic L f) : IsSmoothPeriodic L (deriv f) := by
  simpa only [iteratedDeriv_one] using hf.iteratedDeriv 1

theorem translate (hf : IsSmoothPeriodic L f) (x : ℝ) :
    IsSmoothPeriodic L (fun s => f (s + x)) := by
  refine ⟨hf.smooth.comp (contDiff_id.add contDiff_const), fun s => ?_⟩
  simpa only [add_right_comm] using hf.periodic (s + x)

end IsSmoothPeriodic

/-- The `L²` seminorm over a period, using Lebesgue measure. -/
def circleL2 {E : Type*} [NormedAddCommGroup E] (L : ℝ) (f : ℝ → E) : ℝ :=
  √(∫ s in (0 : ℝ)..L, ‖f s‖ ^ 2)

/-- The norm of `H^m(ℝ / Lℤ)`. -/
def circleNorm (L : ℝ) (m : ℕ) (f : ℝ → E) : ℝ :=
  √(∑ q ∈ Finset.range (m + 1), ∫ s in (0 : ℝ)..L, ‖iteratedDeriv q f s‖ ^ 2)

omit [NormedSpace ℝ E] in
theorem circleL2_nonneg (L : ℝ) (f : ℝ → E) : 0 ≤ circleL2 L f := Real.sqrt_nonneg _

theorem circleNorm_nonneg (L : ℝ) (m : ℕ) (f : ℝ → E) :
    0 ≤ circleNorm L m f := Real.sqrt_nonneg _

omit [NormedSpace ℝ E] in
theorem circleL2_sq (hL : 0 ≤ L) (f : ℝ → E) :
    circleL2 L f ^ 2 = ∫ s in (0 : ℝ)..L, ‖f s‖ ^ 2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _)

theorem circleNorm_eq (hL : 0 ≤ L) (m : ℕ) (f : ℝ → E) :
    circleNorm L m f = √(∑ q ∈ Finset.range (m + 1), circleL2 L (iteratedDeriv q f) ^ 2) := by
  simp only [circleL2_sq hL, circleNorm]

theorem circleNorm_sq (hL : 0 ≤ L) (m : ℕ) (f : ℝ → E) :
    circleNorm L m f ^ 2 = ∑ q ∈ Finset.range (m + 1), circleL2 L (iteratedDeriv q f) ^ 2 := by
  rw [circleNorm_eq hL, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

theorem circleNorm_mono (hL : 0 ≤ L) {m n : ℕ} (hmn : m ≤ n) :
    circleNorm L m f ≤ circleNorm L n f := by
  rw [circleNorm_eq hL, circleNorm_eq hL]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.succ_le_succ hmn)) fun _ _ _ => sq_nonneg _)

theorem circleL2_iteratedDeriv_le (hL : 0 ≤ L) {q m : ℕ} (hqm : q ≤ m) :
    circleL2 L (iteratedDeriv q f) ≤ circleNorm L m f := by
  rw [circleNorm_eq hL, ← Real.sqrt_sq (circleL2_nonneg L (iteratedDeriv q f))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => circleL2 L (iteratedDeriv i f) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hqm)))

theorem circleNorm_deriv_le (hL : 0 ≤ L) (m : ℕ) :
    circleNorm L m (deriv f) ≤ circleNorm L (m + 1) f := by
  rw [circleNorm_eq hL, circleNorm_eq hL, Finset.sum_range_succ' _ (m + 1)]
  simp only [← iteratedDeriv_succ']
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem circleNorm_one_iteratedDeriv_le (hL : 0 ≤ L) (i : ℕ) :
    circleNorm L 1 (iteratedDeriv i f) ≤ circleNorm L (i + 1) f := by
  rw [circleNorm_eq hL, circleNorm_eq hL]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_zero, iteratedDeriv_one,
    ← iteratedDeriv_succ, Finset.sum_range_succ]
  exact add_le_add_left (Finset.single_le_sum (f := fun q => circleL2 L (iteratedDeriv q f)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr i.lt_succ_self)) _

theorem circleNorm_translate (hf : IsSmoothPeriodic L f) (m : ℕ) (x : ℝ) :
    circleNorm L m (fun s => f (s + x)) = circleNorm L m f := by
  unfold circleNorm
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  rw [iteratedDeriv_comp_add_const]
  change (∫ s in (0 : ℝ)..L, (fun t => ‖iteratedDeriv q f t‖ ^ 2) (s + x)) = _
  have h : Function.Periodic (fun s => ‖iteratedDeriv q f s‖ ^ 2) L :=
    fun s => congrArg (fun y => ‖y‖ ^ 2) ((hf.iteratedDeriv q).periodic s)
  refine (intervalIntegral.integral_comp_add_right (f := fun s => ‖iteratedDeriv q f s‖ ^ 2) x).trans ?_
  simpa [add_comm] using h.intervalIntegral_add_eq x 0

private theorem memLp_restrict_Ioc {u : ℝ → ℝ} (hu : Continuous u) (L : ℝ) :
    MemLp u 2 (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
      (f := fun x => u x) (s := Set.Icc (0 : ℝ) L)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 L)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  apply MemLp.of_bound hu.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Set.Ioc_subset_Icc_self hx)

omit [NormedSpace ℝ E] in
/-- Cauchy–Schwarz for the integral of a product of norms on a period. -/
theorem circle_integral_mul_norm_le {F : Type*} [NormedAddCommGroup F] {v : ℝ → F}
    (hL : 0 ≤ L) (hf : Continuous f) (hv : Continuous v) :
    (∫ s in (0 : ℝ)..L, ‖f s‖ * ‖v s‖) ≤ circleL2 L f * circleL2 L v := by
  have he : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hc : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Set.Ioc 0 L)) hc
    (Eventually.of_forall fun s => norm_nonneg (f s)) (Eventually.of_forall fun s => norm_nonneg (v s))
    (he ▸ memLp_restrict_Ioc hf.norm L) (he ▸ memLp_restrict_Ioc hv.norm L)
  simpa only [circleL2, intervalIntegral.integral_of_le hL, Real.sqrt_eq_rpow, Real.rpow_two] using h

omit [NormedSpace ℝ E] in
theorem circleL2_add_le (hL : 0 ≤ L) (hf : Continuous f) (hg : Continuous g) :
    circleL2 L (f + g) ≤ circleL2 L f + circleL2 L g := by
  have h := circle_integral_mul_norm_le hL hf hg
  have hsq : circleL2 L (f + g) ^ 2 ≤
      circleL2 L f ^ 2 + circleL2 L g ^ 2 + 2 * ∫ s in (0 : ℝ)..L, ‖f s‖ * ‖g s‖ := by
    let u : ℝ → ℝ := fun s => ‖f s‖ ^ 2
    let v : ℝ → ℝ := fun s => ‖g s‖ ^ 2
    let w : ℝ → ℝ := fun s => 2 * (‖f s‖ * ‖g s‖)
    have hu : Continuous u := hf.norm.pow 2
    have hv : Continuous v := hg.norm.pow 2
    have hw : Continuous w := (hf.norm.mul hg.norm).const_mul 2
    rw [circleL2_sq hL, circleL2_sq hL, circleL2_sq hL, ← intervalIntegral.integral_const_mul]
    change (∫ s in (0 : ℝ)..L, ‖(f + g) s‖ ^ 2) ≤
      ((∫ s in (0 : ℝ)..L, u s) + ∫ s in (0 : ℝ)..L, v s) + ∫ s in (0 : ℝ)..L, w s
    calc
      _ ≤ ∫ s in (0 : ℝ)..L, (u s + v s) + w s := by
        apply intervalIntegral.integral_mono_on hL (((hf.add hg).norm.pow 2).intervalIntegrable _ _)
          (((hu.add hv).add hw).intervalIntegrable _ _)
        intro s _
        have hs := norm_add_le (f s) (g s)
        change ‖f s + g s‖ ^ 2 ≤ ‖f s‖ ^ 2 + ‖g s‖ ^ 2 + 2 * (‖f s‖ * ‖g s‖)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hs 2]
      _ = _ := by
        have hadd : (∫ s in (0 : ℝ)..L, u s + v s) =
            (∫ s in (0 : ℝ)..L, u s) + ∫ s in (0 : ℝ)..L, v s :=
          intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
        rw [← hadd]
        exact intervalIntegral.integral_add ((hu.add hv).intervalIntegrable _ _)
          (hw.intervalIntegrable _ _)
  nlinarith [circleL2_nonneg L (f + g), circleL2_nonneg L f, circleL2_nonneg L g]

theorem circleNorm_add_le (hL : 0 ≤ L) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (m : ℕ) :
    circleNorm L m (f + g) ≤ circleNorm L m f + circleNorm L m g := by
  let u := fun q => circleL2 L (iteratedDeriv q f)
  let v := fun q => circleL2 L (iteratedDeriv q g)
  have hs : circleNorm L m (f + g) ^ 2 ≤ ∑ q ∈ Finset.range (m + 1), (u q + v q) ^ 2 := by
    rw [circleNorm_sq hL]
    apply Finset.sum_le_sum
    intro q _
    have he : iteratedDeriv q (f + g) = iteratedDeriv q f + iteratedDeriv q g := by
      funext s
      exact iteratedDeriv_add (hf.smooth.contDiffAt.of_le (by simp))
        (hg.smooth.contDiffAt.of_le (by simp))
    rw [he]
    exact pow_le_pow_left₀ (circleL2_nonneg _ _) (circleL2_add_le hL
      (hf.iteratedDeriv q).smooth.continuous (hg.iteratedDeriv q).smooth.continuous) 2
  have ht := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (m + 1)) u v
  change (∑ q ∈ Finset.range (m + 1), u q * v q) ≤
    √(∑ q ∈ Finset.range (m + 1), circleL2 L (iteratedDeriv q f) ^ 2) *
      √(∑ q ∈ Finset.range (m + 1), circleL2 L (iteratedDeriv q g) ^ 2) at ht
  rw [← circleNorm_eq hL, ← circleNorm_eq hL] at ht
  simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at hs
  change circleNorm L m (f + g) ^ 2 ≤
    (∑ q ∈ Finset.range (m + 1), u q ^ 2) +
      2 * (∑ q ∈ Finset.range (m + 1), u q * v q) +
        ∑ q ∈ Finset.range (m + 1), v q ^ 2 at hs
  rw [← circleNorm_sq hL, ← circleNorm_sq hL] at hs
  nlinarith [circleNorm_nonneg L m (f + g), circleNorm_nonneg L m f, circleNorm_nonneg L m g]

theorem circleNorm_smul (hf : IsSmoothPeriodic L f) (m : ℕ) (a : ℝ) :
    circleNorm L m (a • f) = |a| * circleNorm L m f := by
  unfold circleNorm
  have he (q : ℕ) : iteratedDeriv q (a • f) = a • iteratedDeriv q f := by
    funext s
    exact iteratedDeriv_const_smul (hf.smooth.contDiffAt.of_le (by simp)) a
  simp_rw [he, Pi.smul_apply, norm_smul, mul_pow, intervalIntegral.integral_const_mul,
    ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]

@[simp] theorem circleNorm_zero (L : ℝ) (m : ℕ) : circleNorm L m (0 : ℝ → E) = 0 := by
  simp [circleNorm, iteratedDeriv_const_zero]

theorem circleNorm_eq_zero_iff (hL : 0 < L) (hf : IsSmoothPeriodic L f) (m : ℕ) :
    circleNorm L m f = 0 ↔ f = 0 := by
  refine ⟨fun hz => ?_, fun h => h ▸ circleNorm_zero L m⟩
  have hl := circleL2_iteratedDeriv_le (f := f) hL.le (Nat.zero_le m)
  rw [iteratedDeriv_zero, hz] at hl
  have hi := circleL2_sq hL.le f
  rw [le_antisymm hl (circleL2_nonneg L f)] at hi
  funext x
  by_contra hx
  have hpos : 0 < ∫ s in x..x + L, ‖f s‖ ^ 2 := by
    apply intervalIntegral.integral_pos (by linarith) (hf.smooth.continuous.norm.pow 2).continuousOn
      (fun _ _ => sq_nonneg _)
    exact ⟨x, ⟨le_rfl, by linarith⟩, pow_pos (norm_pos_iff.mpr hx) _⟩
  have hp : Function.Periodic (fun s => ‖f s‖ ^ 2) L := fun s =>
    congrArg (fun y => ‖y‖ ^ 2) (hf.periodic s)
  rw [hp.intervalIntegral_add_eq x 0, zero_add, ← hi] at hpos
  norm_num at hpos

theorem norm_le_circleNorm {L : ℝ} (hL : 0 < L) :
    ∃ C : ℝ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        {f : ℝ → E}, IsSmoothPeriodic L f → ∀ s, ‖f s‖ ≤ C * circleNorm L 1 f := by
  refine ⟨(√L + L * √L) / L, ?_⟩
  intro E _ _ _ f hf s
  have hend : s ≤ s + L := by linarith
  have hfd := hf.deriv.smooth.continuous
  have hbound : ∀ t ∈ Set.Icc s (s + L),
      ‖f s‖ ≤ ‖f t‖ + ∫ x in s..s + L, ‖deriv f x‖ := by
    intro t ht
    have hft : (∫ x in s..t, deriv f x) = f t - f s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (hf.smooth.differentiable (by simp) x).hasDerivAt) (hfd.intervalIntegrable _ _)
    have htri := norm_add_le (f t) (-(f t - f s))
    rw [neg_sub, add_sub_cancel, norm_sub_rev, ← hft] at htri
    exact htri.trans (add_le_add_right ((intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ => norm_nonneg _) (hfd.norm.intervalIntegrable _ _))) _)
  have hav := intervalIntegral.integral_mono_on (μ := volume) hend (continuous_const.intervalIntegrable _ _)
    ((hf.smooth.continuous.norm.add continuous_const).intervalIntegrable _ _) hbound
  simp only [Pi.add_apply] at hav
  have hlen : s + L - s = L := by ring
  rw [intervalIntegral.integral_add (hf.smooth.continuous.norm.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const, hlen, smul_eq_mul, smul_eq_mul] at hav
  have hb (g : ℝ → E) (hg : IsSmoothPeriodic L g) :
      (∫ x in s..s + L, ‖g x‖) ≤ √L * circleL2 L g := by
    have hp : Function.Periodic (fun x => ‖g x‖) L := fun x => congrArg norm (hg.periodic x)
    have hshift : (∫ x in s..s + L, ‖g x‖) = ∫ x in (0 : ℝ)..L, ‖g x‖ := by
      simpa only [zero_add] using hp.intervalIntegral_add_eq s 0
    rw [hshift]
    have h := circle_integral_mul_norm_le (f := fun _ => (1 : ℝ)) (v := g) hL.le
      continuous_const hg.smooth.continuous
    simpa [circleL2, intervalIntegral.integral_const] using h
  have h0 := circleL2_iteratedDeriv_le (f := f) hL.le (show 0 ≤ 1 by decide)
  have h1 := circleL2_iteratedDeriv_le (f := f) hL.le (show 1 ≤ 1 by decide)
  simp only [iteratedDeriv_zero] at h0
  simp only [iteratedDeriv_one] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  calc
    _ = L * ‖f s‖ := mul_comm _ _
    _ ≤ _ := hav
    _ ≤ √L * circleNorm L 1 f + L * (√L * circleNorm L 1 f) := by
      gcongr
      · exact (hb f hf).trans (mul_le_mul_of_nonneg_left h0 (Real.sqrt_nonneg _))
      · exact (hb _ hf.deriv).trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    _ = _ := by ring

section Interpolation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {u : ℝ → H}

omit [CompleteSpace H] in
private theorem circleL2_mid_sq (hL : 0 ≤ L) (hu : IsSmoothPeriodic L u) (k : ℕ) :
    circleL2 L (iteratedDeriv (k + 1) u) ^ 2 ≤
      circleL2 L (iteratedDeriv k u) * circleL2 L (iteratedDeriv (k + 2) u) := by
  let f := iteratedDeriv k u
  let g := iteratedDeriv (k + 1) u
  let h := iteratedDeriv (k + 2) u
  have hf := hu.iteratedDeriv k
  have hg := hu.iteratedDeriv (k + 1)
  have hh := hu.iteratedDeriv (k + 2)
  have hd (x : ℝ) : HasDerivAt (fun s => inner ℝ (f s) (g s))
      (‖g x‖ ^ 2 + inner ℝ (f x) (h x)) x := by
    have hf' : HasDerivAt f (g x) x := by
      simpa only [f, g, iteratedDeriv_succ] using
        (hf.smooth.differentiable (by simp) x).hasDerivAt
    have hg' : HasDerivAt g (h x) x := by
      simpa only [g, h, iteratedDeriv_succ] using
        (hg.smooth.differentiable (by simp) x).hasDerivAt
    simpa [real_inner_self_eq_norm_sq, add_comm] using hf'.inner ℝ hg'
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (fun x _ => hd x) (((hg.smooth.continuous.norm.pow 2).add
      (hf.smooth.continuous.inner hh.smooth.continuous)).intervalIntegrable _ _)
  have hp0 : f L = f 0 := by simpa [f] using hf.periodic 0
  have hp1 : g L = g 0 := by simpa [g] using hg.periodic 0
  rw [hp0, hp1, sub_self] at hi
  have hadd : (∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 + inner ℝ (f x) (h x)) =
      (∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2) + ∫ x in (0 : ℝ)..L, inner ℝ (f x) (h x) :=
    intervalIntegral.integral_add ((hg.smooth.continuous.norm.pow 2).intervalIntegrable _ _)
      ((hf.smooth.continuous.inner hh.smooth.continuous).intervalIntegrable _ _)
  rw [hadd] at hi
  change circleL2 L g ^ 2 ≤ circleL2 L f * circleL2 L h
  rw [circleL2_sq hL, eq_neg_of_add_eq_zero_left hi, ← intervalIntegral.integral_neg]
  refine (intervalIntegral.integral_mono_on hL
    ((hf.smooth.continuous.inner hh.smooth.continuous).neg.intervalIntegrable _ _)
    ((hf.smooth.continuous.norm.mul hh.smooth.continuous.norm).intervalIntegrable _ _) ?_).trans
    (circle_integral_mul_norm_le hL hf.smooth.continuous hh.smooth.continuous)
  intro x _
  exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

omit [CompleteSpace H] in
private theorem circleNorm_mid_sq (hL : 0 ≤ L) (hu : IsSmoothPeriodic L u) (k : ℕ) :
    circleNorm L (k + 1) u ^ 2 ≤ 2 * (circleNorm L k u * circleNorm L (k + 2) u) := by
  let e := fun j => circleL2 L (iteratedDeriv j u)
  rw [circleNorm_sq hL, Finset.sum_range_succ' _ (k + 1)]
  change (∑ j ∈ Finset.range (k + 1), e (j + 1) ^ 2) + e 0 ^ 2 ≤ _
  have hsum : ∑ j ∈ Finset.range (k + 1), e (j + 2) ^ 2 ≤ circleNorm L (k + 2) u ^ 2 := by
    rw [circleNorm_sq hL, Finset.sum_range_succ' _ (k + 2)]
    rw [Finset.sum_range_succ' (fun j => e (j + 1) ^ 2) (k + 1)]
    exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity))
  have hc := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range (k + 1)) e (fun j => e (j + 2))
  change _ ≤ √(∑ j ∈ Finset.range (k + 1), circleL2 L (iteratedDeriv j u) ^ 2) *
    √(∑ j ∈ Finset.range (k + 1), e (j + 2) ^ 2) at hc
  rw [← circleNorm_eq hL] at hc
  have hfirst := (Finset.sum_le_sum (s := Finset.range (k + 1))
    (fun j _ => circleL2_mid_sq hL hu j)).trans (hc.trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (circleNorm_nonneg _ _ _)))
      (circleNorm_nonneg _ _ _)))
  have hl : e 0 ≤ circleNorm L k u := circleL2_iteratedDeriv_le hL (Nat.zero_le k)
  have hr : e 0 ≤ circleNorm L (k + 2) u := circleL2_iteratedDeriv_le hL (Nat.zero_le _)
  have hzero := mul_le_mul hl hr (circleL2_nonneg _ _) (circleNorm_nonneg _ _ _)
  rw [← pow_two] at hzero
  linarith

private theorem secant_le {y : ℕ → ℝ} (hy : ∀ k, 2 * y (k + 1) ≤ y k + y (k + 2))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ((c - a : ℕ) : ℝ) * y b ≤ ((c - b : ℕ) : ℝ) * y a + ((b - a : ℕ) : ℝ) * y c := by
  let d := fun k => y (k + 1) - y k
  have hd : Monotone d := monotone_nat_of_le_succ fun k => by dsimp [d]; linarith [hy k]
  have hsum (i j : ℕ) (hij : i ≤ j) : ∑ k ∈ Finset.Ico i j, d k = y j - y i := by
    rw [Finset.sum_Ico_eq_sub _ hij]
    simp only [d, Finset.sum_range_sub]
    ring
  have hleft : y b - y a ≤ ((b - a : ℕ) : ℝ) * d b := by
    rw [← hsum a b hab]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.Ico a b)
      (g := fun _ => d b) (fun k hk => hd (Finset.mem_Ico.mp hk).2.le)
  have hright : ((c - b : ℕ) : ℝ) * d b ≤ y c - y b := by
    rw [← hsum b c hbc]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.Ico b c)
      (f := fun _ => d b) (fun k hk => hd (Finset.mem_Ico.mp hk).1)
  have h1 := mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg (α := ℝ) (c - b))
  have h2 := mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg (α := ℝ) (b - a))
  rw [show c - a = (c - b) + (b - a) by omega, Nat.cast_add]
  nlinarith

omit [CompleteSpace H] in
theorem circleNorm_interpolate_le (hL : 0 < L) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {f : ℝ → H} (hf : IsSmoothPeriodic L f) :
    circleNorm L b f ^ (c - a) ≤ Real.exp (((c - a : ℕ) : ℝ) * Real.log 2 * (c : ℝ)^2) *
      (circleNorm L a f ^ (c - b) * circleNorm L c f ^ (b - a)) := by
  let K : ℝ := ((c - a : ℕ) : ℝ) * Real.log 2 * (c : ℝ) ^ 2
  change _ ≤ Real.exp K * _
  by_cases hf0 : f = 0
  · subst f
    by_cases hac : a = c
    · have hbc' : b = c := by omega
      simp [hac, hbc', K]
    · simp only [circleNorm_zero, zero_pow (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (hab.trans hbc) hac))]
      positivity
  let N := fun k => circleNorm L k f
  have hp (k : ℕ) : 0 < N k := lt_of_le_of_ne (circleNorm_nonneg _ _ _)
    (Ne.symm (mt (circleNorm_eq_zero_iff hL hf k).mp hf0))
  let y := fun k : ℕ => Real.log (N k) + Real.log 2 * (k : ℝ) ^ 2
  have hy (k : ℕ) : 2 * y (k + 1) ≤ y k + y (k + 2) := by
    have h := Real.log_le_log (pow_pos (hp (k + 1)) 2) (circleNorm_mid_sq hL.le hf k)
    rw [Real.log_pow, Real.log_mul (by norm_num) (mul_ne_zero (hp k).ne' (hp (k + 2)).ne'),
      Real.log_mul (hp k).ne' (hp (k + 2)).ne'] at h
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [y]
    push_cast
    norm_num at h
    have hpoly : Real.log 2 * (k : ℝ)^2 + Real.log 2 * ((k : ℝ) + 2)^2 -
        2 * (Real.log 2 * ((k : ℝ) + 1)^2) = 2 * Real.log 2 := by ring
    linarith
  have hs := secant_le hy hab hbc
  have hab' : (a : ℝ) ≤ c := by exact_mod_cast hab.trans hbc
  have hla : Real.log 2 * (a : ℝ) ^ 2 ≤ Real.log 2 * (c : ℝ) ^ 2 := by
    gcongr
  have hb' : (0 : ℝ) ≤ Real.log 2 * (b : ℝ) ^ 2 :=
    mul_nonneg (Real.log_nonneg (by norm_num)) (sq_nonneg _)
  have hsplit : ((c - b : ℕ) : ℝ) + ((b - a : ℕ) : ℝ) = ((c - a : ℕ) : ℝ) := by
    exact_mod_cast (show c - b + (b - a) = c - a by omega)
  have hlog' : Real.log (N b ^ (c - a)) ≤
      Real.log (Real.exp K * (N a ^ (c - b) * N c ^ (b - a))) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (mul_ne_zero (pow_ne_zero _ (hp a).ne')
        (pow_ne_zero _ (hp c).ne')), Real.log_exp,
      Real.log_mul (pow_ne_zero _ (hp a).ne') (pow_ne_zero _ (hp c).ne')]
    simp only [Real.log_pow]
    dsimp [y] at hs
    dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (α := ℝ) (c - b)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (c - a)) hb',
      congrArg (fun x : ℝ => x * (Real.log 2 * (c : ℝ)^2)) hsplit]
  exact (Real.log_le_log_iff (pow_pos (hp b) _) (mul_pos (Real.exp_pos _)
    (mul_pos (pow_pos (hp a) _) (pow_pos (hp c) _)))).mp hlog'

theorem circleNorm_interpolate {L : ℝ} (hL : 0 < L) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∃ C : ℝ, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
        {f : ℝ → E}, IsSmoothPeriodic L f →
        circleNorm L b f ^ (c - a) ≤ C * (circleNorm L a f ^ (c - b) * circleNorm L c f ^ (b - a)) :=
  ⟨_, fun hf => circleNorm_interpolate_le hL hab hbc hf⟩

end Interpolation

omit [NormedSpace ℝ E] in
theorem circleL2_le_of_bound {F : Type*} [NormedAddCommGroup F] {v : ℝ → F}
    {C : ℝ} (hL : 0 ≤ L) (hf : Continuous f) (hv : Continuous v) (hC : 0 ≤ C)
    (h : ∀ s, ‖f s‖ ≤ C * ‖v s‖) : circleL2 L f ≤ C * circleL2 L v := by
  apply (sq_le_sq₀ (circleL2_nonneg _ _) (mul_nonneg hC (circleL2_nonneg _ _))).mp
  rw [circleL2_sq hL, mul_pow, circleL2_sq hL, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hL ((hf.norm.pow 2).intervalIntegrable _ _)
    (((hv.norm.pow 2).const_mul (C ^ 2)).intervalIntegrable _ _)
  intro s _
  change ‖f s‖ ^ 2 ≤ C ^ 2 * ‖v s‖ ^ 2
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h s) 2

theorem circleNorm_le_of_L2_bound (hL : 0 ≤ L) {m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ q ≤ m, circleL2 L (iteratedDeriv q f) ≤ D) :
    circleNorm L m f ≤ √(m + 1 : ℝ) * D := by
  rw [circleNorm_eq hL, ← Real.sqrt_sq hD, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _q ∈ Finset.range (m + 1), D ^ 2 := Finset.sum_le_sum fun q hq =>
      pow_le_pow_left₀ (circleL2_nonneg _ _) (h q (Nat.le_of_lt_succ (Finset.mem_range.mp hq))) 2
    _ = _ := by simp

theorem circleL2_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (a : ℝ) (f : ℝ → F) :
    circleL2 L (a • f) = ‖a‖ * circleL2 L f := by
  unfold circleL2
  simp_rw [Pi.smul_apply, norm_smul, mul_pow, intervalIntegral.integral_const_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [NormedSpace ℝ E] in
theorem circleL2_le_const (hL : 0 ≤ L) {f : ℝ → E} (hf : Continuous f) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ s ∈ Set.Icc 0 L, ‖f s‖ ≤ B) : circleL2 L f ≤ B * √L := by
  apply (sq_le_sq₀ (circleL2_nonneg _ _) (by positivity)).mp
  rw [circleL2_sq hL, mul_pow, Real.sq_sqrt hL]
  calc
    _ ≤ ∫ s in (0 : ℝ)..L, B ^ 2 := intervalIntegral.integral_mono_on hL
      ((hf.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      (fun s hs => pow_le_pow_left₀ (norm_nonneg _) (h s hs) 2)
    _ = _ := by simp [mul_comm]

end GPFilament
