/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateSymbolDeriv
import GPFilament.Phase.ParametricIntegral
import GPFilament.Phase.Quantitative

/-! # Smooth exponential remainders and their uniform symbol estimates -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff Interval

namespace GPFilament.ProfileUpdate

open SymbolCalculus PhaseKernel

def expOne (x : ℝ) : ℝ := ∫ t in (0:ℝ)..1, Real.exp (t*x)
def expTwo (x : ℝ) : ℝ := ∫ t in (0:ℝ)..1, (1-t)*Real.exp (t*x)

theorem integrated_smooth {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ ∞ (uncurry f)) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in (0:ℝ)..1, f x t) := by
  apply contDiffOn_univ.mp
  apply contDiffOn_infty.mpr
  intro n
  have H := interval_integral_taylor (S := univ) convex_univ isOpen_univ
    (by simpa only [inter_univ] using (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)))
    (by norm_num : (0:ℝ) < 1) (F := f) (n := n) ((hf.of_le (by simp)).contDiffOn)
  simpa only [inter_univ,WithTop.coe_natCast] using H.contDiffOn

theorem expOne_smooth : ContDiff ℝ ∞ expOne :=
  integrated_smooth (f := fun x t ↦ Real.exp (t*x))
    (Real.contDiff_exp.comp (contDiff_snd.mul contDiff_fst))

theorem expTwo_smooth : ContDiff ℝ ∞ expTwo :=
  integrated_smooth (f := fun x t ↦ (1-t)*Real.exp (t*x))
    ((contDiff_const.sub contDiff_snd).mul (Real.contDiff_exp.comp (contDiff_snd.mul contDiff_fst)))

theorem expOne_mul (x : ℝ) : x * expOne x = Real.exp x - 1 := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (t*x)) (x*Real.exp (t*x)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).mul_const x).exp)
  have hc : Continuous (fun t ↦ x*Real.exp (t*x)) := by fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hc.intervalIntegrable (μ := volume) 0 1)
  simpa only [expOne,intervalIntegral.integral_const_mul,one_mul,zero_mul,Real.exp_zero] using H

theorem expTwo_mul (x : ℝ) : x^2 * expTwo x = Real.exp x - 1 - x := by
  let f (t : ℝ) := (1-t)*Real.exp (t*x)
  have hd (t : ℝ) : HasDerivAt f (x*((1-t)*Real.exp (t*x))-Real.exp (t*x)) t := by
    have H := ((hasDerivAt_id t).const_sub 1).mul (((hasDerivAt_id t).mul_const x).exp)
    change HasDerivAt f _ t at H
    convert H using 1; simp only [id_eq]; ring
  have hc : Continuous (fun t ↦ x*((1-t)*Real.exp (t*x))-Real.exp (t*x)) := by fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hd t) (hc.intervalIntegrable (μ := volume) 0 1)
  have h₁ : IntervalIntegrable (fun t ↦ x*((1-t)*Real.exp (t*x))) volume 0 1 :=
    (by fun_prop : Continuous (fun t ↦ x*((1-t)*Real.exp (t*x)))).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t ↦ Real.exp (t*x)) volume 0 1 :=
    (by fun_prop : Continuous (fun t ↦ Real.exp (t*x))).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₁ h₂,intervalIntegral.integral_const_mul] at H
  have h' : x*expTwo x-expOne x = -1 := by
    simpa [expTwo,expOne,f] using H
  linear_combination x*h' + expOne_mul x

namespace Estimate

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {S : Input → Prop} {m : ℕ} {V : Region} {A B : Rate} {p q : ℝ}

theorem scale {f : Field E} (h : Estimate S m V A p f) {c : ℝ} (hc : 0 ≤ c)
    (hAB : ∀ d, S d → A d ≤ c*B d) : Estimate S m V B p f := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C*c,by positivity,fun d hd ↦ (h d hd).mono le_rfl
    ((mul_le_mul_of_nonneg_left (hAB d hd) hC).trans_eq (mul_assoc _ _ _).symm)⟩

theorem order {f : Field E} (h : Estimate S m V A p f) (hp : p ≤ q)
    (hA : ∀ d, S d → 0 ≤ A d) : Estimate S m V A q f :=
  h.mono le_rfl hp hA (fun _ _ ↦ le_rfl)

theorem smoothMap [ProperSpace E] {f : Field E} (hV : ∀ d, IsOpen (V d))
    (g : E → F) (hg : ContDiff ℝ ∞ g) (h : Estimate S m V (fun _ ↦ 1) 0 f) :
    Estimate S m V (fun _ ↦ 1) 0 (fun d v y ↦ g (f d v y)) := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨B,hB,hBg⟩ := compact_model_bound isOpen_univ (isCompact_closedBall (0:E) C)
    (subset_univ _) hg.contDiffOn m
  let M := max 1 C
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨(m.factorial:ℝ)*B*M^m,by positivity,fun d hd ↦ ?_⟩
  have hf : IsSymbol m C 0 (uSet d.K) (V d) (f d) := by simpa only [mul_one] using h d hd
  refine ⟨hg.comp_contDiffOn hf.smooth,fun v hv y hy n hn ↦ ?_⟩
  let f₀ := uncurry (f d) ∘ rescale y
  have hx := center_mem hv hy
  have hf₀ := smooth_rescale hf.smooth y
  have hS := domain_uniqueDiff d.unique (hV d) y
  have hR : f₀ (v,0) ∈ closedBall 0 C := by
    have H := symbol_bound hf hv hy (Nat.zero_le m)
    rw [norm_iteratedFDerivWithin_zero,Real.rpow_zero,mul_one] at H
    exact mem_closedBall_zero_iff.mpr H
  have H := norm_iteratedFDerivWithin_comp_le hg.contDiffOn hf₀
    (by simp : (n : ℕ∞ω) ≤ ∞) uniqueDiffOn_univ hS (mapsTo_univ _ _) hx
    (fun i hi ↦ hBg i (hi.trans hn) _ hR) (fun i hi hin ↦ by
      have hh := symbol_bound hf hv hy (hin.trans hn)
      rw [Real.rpow_zero,mul_one] at hh
      exact hh.trans ((le_max_right 1 C).trans (le_self_pow₀ hM (by omega))))
  refine H.trans ?_
  rw [Real.rpow_zero,mul_one,mul_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hn) hB)
    (pow_le_pow_right₀ hM hn) (by positivity) (by positivity)

theorem real_factor (hV : ∀ d, IsOpen (V d)) {f : Field ℝ} (h : Estimate S m V A p f)
    {r : ℝ} (hr : p ≤ 0) (hA : ∀ d, S d → 0 ≤ A d) (hA' : ∀ d, S d → A d ≤ 1) :
    Estimate S m V A p (fun d v y ↦ Real.exp (r*f d v y)-1) := by
  let L : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  have hf : Estimate S m V A p (fun d v y ↦ L (f d v y)) := h.linear hV L
  have hu : Estimate S m V (fun _ ↦ 1) 0 (fun d v y ↦ L (f d v y)) :=
    hf.mono le_rfl hr hA hA'
  have hg := hu.smoothMap hV expOne expOne_smooth
  have hm := mul_real hV hf hg
  have H := hm.congr (g := fun d v y ↦ Real.exp (r*f d v y)-1) (fun d hd z hz ↦
    expOne_mul (r*f d z.1 z.2))
  simpa only [mul_one,add_zero] using H

end Estimate
end GPFilament.ProfileUpdate
