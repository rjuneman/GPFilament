/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceUniform
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # The amplitude exponential and its first two remainders -/

@[expose] public noncomputable section

open Set Function MeasureTheory Real
open scoped ContDiff

namespace GPFilament.FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def ampExp (b : ℝ) : ℝ := Real.exp (-2*b)
def ampFirst (b : ℝ) : ℝ := ampExp b-1
def ampSecond (b : ℝ) : ℝ := 1-ampExp b-2*b

@[fun_prop] theorem ampExp_smooth : ContDiff ℝ ∞ ampExp := by unfold ampExp; fun_prop

def dividedFirst (b : ℝ) : ℝ := ∫ r in (0:ℝ)..1, -2*ampExp (r*b)

def dividedSecond (b : ℝ) : ℝ := ∫ r in (0:ℝ)..1, 2*r*dividedFirst (r*b)

@[fun_prop] theorem dividedFirst_smooth : ContDiff ℝ ∞ dividedFirst :=
  ContDiff.parametric_intervalIntegral
    (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ -2*ampExp (p.2*p.1)))

@[fun_prop] theorem dividedSecond_smooth : ContDiff ℝ ∞ dividedSecond :=
  ContDiff.parametric_intervalIntegral
    (by fun_prop : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ 2*p.2*dividedFirst (p.2*p.1)))

theorem ampExp_deriv (b : ℝ) : HasDerivAt ampExp (-2*ampExp b) b := by
  unfold ampExp
  simpa only [mul_comm (Real.exp _),mul_one,id_eq] using
    (((hasDerivAt_id b).const_mul (-2:ℝ)).exp)

theorem ampFirst_eq (b : ℝ) : ampFirst b = b*dividedFirst b := by
  unfold dividedFirst
  rw [← intervalIntegral.integral_const_mul]
  have h (r : ℝ) : HasDerivAt (fun r ↦ ampExp (r*b)) (b*(-2*ampExp (r*b))) r := by
    simpa only [Function.comp_def,id_eq,smul_eq_mul,one_mul] using (ampExp_deriv (r*b)).scomp r ((hasDerivAt_id r).mul_const b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ h r)
    ((by fun_prop : Continuous (fun r : ℝ ↦ b*(-2*ampExp (r*b)))).intervalIntegrable _ _)]
  simp [ampFirst,ampExp]

theorem ampSecond_deriv (b : ℝ) : HasDerivAt ampSecond (2*ampFirst b) b := by
  have h := ((ampExp_deriv b).const_sub 1).sub ((hasDerivAt_id b).const_mul (2:ℝ))
  simp only [id_eq,mul_one] at h
  have he : (fun r ↦ 1-ampExp r) - (fun r ↦ 2*r) = ampSecond := rfl
  rw [he] at h
  convert h using 1
  unfold ampFirst
  ring

theorem ampSecond_eq (b : ℝ) : ampSecond b = b*b*dividedSecond b := by
  unfold dividedSecond
  rw [← intervalIntegral.integral_const_mul]
  have h (r : ℝ) : HasDerivAt (fun r ↦ ampSecond (r*b)) (b*b*(2*r*dividedFirst (r*b))) r := by
    have hh : HasDerivAt (fun r ↦ ampSecond (r*b)) (b*(2*ampFirst (r*b))) r := by
      simpa only [Function.comp_def,id_eq,smul_eq_mul,one_mul] using
        (ampSecond_deriv (r*b)).scomp r ((hasDerivAt_id r).mul_const b)
    convert hh using 1
    rw [ampFirst_eq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ h r)
    ((by fun_prop : Continuous (fun r : ℝ ↦ b*b*(2*r*dividedFirst (r*b)))).intervalIntegrable _ _)]
  simp [ampSecond,ampExp]

theorem uniform_comp {ι : Type} {T : ι → ℝ} (hT : ∀ i, 0 < T i) {m : ℕ} {f : ι → Field}
    {d : ι → ℝ} (hf : ∀ i, Bounded (T i) m (d i) (f i)) (hd : ∀ i, d i ≤ 1) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) : UB T m 1 (fun i x t ↦ g (f i x t)) := by
  let K := Icc (-1:ℝ) 1
  have hKu : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (by norm_num)
  have hc (j : ℕ) : ContinuousOn (fun s ↦ ‖iteratedFDerivWithin ℝ j g K s‖) K :=
    (hg.contDiffOn.continuousOn_iteratedFDerivWithin (by simp) hKu).norm
  obtain ⟨A,hA⟩ : ∃ A : ℕ → ℝ, ∀ j s, s ∈ K → ‖iteratedFDerivWithin ℝ j g K s‖ ≤ A j := by
    have hh j := isCompact_Icc.exists_bound_of_continuousOn (hc j)
    choose A hA using hh
    exact ⟨A,fun j s hs ↦ le_trans (le_abs_self _) (by simpa only [Real.norm_eq_abs] using hA j s hs)⟩
  let B : ℝ := ∑ j ∈ Finset.range (m+1), max (A j) 0
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ le_max_right ..
  refine ⟨(m.factorial:ℝ)*B,by positivity,fun i ↦ ⟨hg.comp_contDiffOn (hf i).1,by simpa only [Pi.one_apply,mul_one] using mul_nonneg (Nat.cast_nonneg _) hB,?_⟩⟩
  intro k hk x t ht
  have hmap : MapsTo (uncurry (f i)) (slab (T i)) K := by
    intro p hp
    have h := (hf i).slabBound.2 0 (Nat.zero_le m) p.1 p.2 hp.2
    have h' : |uncurry (f i) p| ≤ 1 := by
      simpa only [norm_iteratedFDerivWithin_zero,Real.norm_eq_abs] using h.trans (hd i)
    exact abs_le.mp h'
  have hu := Wave.slab_uniqueDiff (hT i)
  have hp : (x,t) ∈ slab (T i) := ⟨mem_univ _,ht⟩
  have h := norm_iteratedFDerivWithin_comp_le (g := g) (f := uncurry (f i)) (n := k)
    (N := ∞) hg.contDiffOn (hf i).1 (by simp) hKu hu hmap hp (C := B) (D := 1)
    (fun j hj ↦ (hA j _ (hmap hp)).trans ((le_max_left ..).trans
      (Finset.single_le_sum (fun j _ ↦ le_max_right (A j) 0)
        (Finset.mem_range.mpr (by omega)))))
    (fun j _ hj ↦ by
      simpa only [one_pow] using ((hf i).slabBound.2 j (hj.trans hk) x t ht).trans (hd i))
  refine h.trans ?_
  simp only [one_pow,mul_one,Pi.one_apply]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hB

theorem rate_comp {T : ℝ} (hT : 0 < T) {b : Field} (hb : Smooth T b) {g g' : ℝ → ℝ}
    (hg : ∀ r, HasDerivAt g (g' r) r) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate T (fun x t ↦ g (b x t)) x t = g' (b x t)*rate T b x t :=
  ((hg (b x t)).comp_hasDerivWithinAt t (time_derivative hT hb x ht)).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem rate_add {T : ℝ} (hT : 0 < T) {f g : Field} (hf : Smooth T f) (hg : Smooth T g)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate T (f+g) x t = rate T f x t + rate T g x t :=
  ((time_derivative hT hf x ht).add (time_derivative hT hg x ht)).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem rate_mul {T : ℝ} (hT : 0 < T) {f g : Field} (hf : Smooth T f) (hg : Smooth T g)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate T (f*g) x t = rate T f x t * g x t + f x t * rate T g x t :=
  ((time_derivative hT hf x ht).mul (time_derivative hT hg x ht)).derivWithin (uniqueDiffOn_Icc hT t ht)

theorem rate_scale {T : ℝ} (hT : 0 < T) (c : ℝ) {f : Field} (hf : Smooth T f)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    rate T (c • f) x t = c*rate T f x t :=
  ((time_derivative hT hf x ht).const_mul c).derivWithin (uniqueDiffOn_Icc hT t ht)

end GPFilament.FarSource
