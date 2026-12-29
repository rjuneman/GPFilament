/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateBounds

/-! # Symbol estimates for directional derivatives -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open SymbolCalculus PhaseKernel

def Direction.normalCount : Direction → ℕ
  | .normal _ => 1
  | _ => 0

namespace Estimate

variable {S : Input → Prop} {m : ℕ} {V : Region} {A : Rate} {p : ℝ}

theorem derivative {f : Field ℂ} (hV : ∀ d, IsOpen (V d)) (h : Estimate S (m+1) V A p f)
    (hA : ∀ d, S d → 0 ≤ A d) (hτ : ∀ d, S d → ‖d.T.τ‖ ≤ 1) (j : Direction) :
    Estimate S m V A (p - j.normalCount) (fun d ↦ D d.K d.T.τ j (f d)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun d hd ↦ ?_⟩
  have hf := h d hd
  have hB := mul_nonneg hC (hA d hd)
  have he {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {p : ℝ} {g : ℝ × d.P → ℝ² → E →L[ℝ] ℂ}
      (hg : IsSymbol m (C*A d) p (uSet d.K) (V d) g) (a : E) (ha : ‖a‖ ≤ 1) :
      IsSymbol m (C*A d) p (uSet d.K) (V d) (fun v y ↦ g v y a) := by
    let L : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ a
    have hL : ‖L‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun B ↦
        (B.le_opNorm a).trans ((mul_le_of_le_one_right (norm_nonneg B) ha).trans_eq (one_mul _).symm))
    exact (SymbolCalculus.linear L d.unique (hV d) hg).mono le_rfl (mul_le_of_le_one_left hB hL)
  cases j with
  | along =>
    have H := he (hf.fderiv_param d.unique (hV d)) (1,0) (by simp [Prod.norm_def])
    have heq : EqOn (uncurry fun v y ↦ fderivWithin ℝ (f d · y) (uSet d.K) v (1,0))
        (uncurry (D d.K d.T.τ .along (f d))) (uSet d.K ×ˢ V d) :=
      fun z hz ↦ (along_eq_paramOp d.scale.unique (hV d) hf.smooth hz.1 hz.2).symm
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero]
    change IsSymbol m (C*A d) p (uSet d.K) (V d) (D d.K d.T.τ .along (f d))
    exact symbol_congr H heq
  | time =>
    have H := he (hf.fderiv_param d.unique (hV d)) (0,d.T.τ) (by simpa [Prod.norm_def] using hτ d hd)
    have heq : EqOn (uncurry fun v y ↦ fderivWithin ℝ (f d · y) (uSet d.K) v (0,d.T.τ))
        (uncurry (D d.K d.T.τ .time (f d))) (uSet d.K ×ˢ V d) :=
      fun z hz ↦ (time_eq_paramOp d.scale.unique (hV d) hf.smooth hz.1 hz.2 d.T.τ).symm
    simp only [Direction.normalCount,Nat.cast_zero,sub_zero]
    change IsSymbol m (C*A d) p (uSet d.K) (V d) (D d.K d.T.τ .time (f d))
    exact symbol_congr H heq
  | normal i =>
    simp only [Direction.normalCount,Nat.cast_one]
    change IsSymbol m (C*A d) (p-1) (uSet d.K) (V d)
      (fun v y ↦ fderiv ℝ (f d v) y (EuclideanSpace.single i 1))
    exact he (hf.fderiv_normal d.unique (hV d)) (EuclideanSpace.single i 1)
      (by simp [EuclideanSpace.single,PiLp.norm_single])

theorem lower_core {f : Field ℂ} (h : Estimate S m core A p f)
    (q : ℝ) (hA : ∀ d, S d → 0 ≤ A d) : Estimate S m core A q f := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C * (6:ℝ)^max (p-q) 0,by positivity,fun d hd ↦ ?_⟩
  have h' := (h d hd).weaken (p' := q) (mul_nonneg hC (hA d hd))
    (by norm_num : (0:ℝ) ≤ 5) (subset_rfl : core d ⊆ ball 0 5)
  exact h'.mono le_rfl (by norm_num; ring_nf; rfl)

theorem lift_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V₀ : Set ℝ²} (_hV₀ : IsOpen V₀) (hV : ∀ d, V d ⊆ V₀)
    {f : ℝ² → E} (hf : ContDiffOn ℝ ∞ f V₀) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ k ≤ m, ∀ y ∈ V₀, ‖iteratedFDeriv ℝ k f y‖ ≤ B * (1+‖y‖) ^ (p-k))
    (hVo : ∀ d, IsOpen (V d)) : Estimate S m V (fun _ ↦ 1) p (fun _ _ y ↦ f y) := by
  refine ⟨(2:ℝ)^m*B,by positivity,fun d hd ↦ ?_⟩
  rw [mul_one]
  refine symbol_of_mixed_bounds d.unique (hVo d)
    ((hf.mono (hV d)).comp contDiff_snd.contDiffOn (fun _ hz ↦ hz.2)) ?_
  intro j k hj v hv y hy
  cases j with
  | zero => simpa only [norm_iteratedFDerivWithin_zero] using hb k (by omega) y (hV d hy)
  | succ j =>
    rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero _) ,Pi.zero_apply,norm_zero]
    exact (norm_nonneg _).trans (hb k (by omega) y (hV d hy))

end Estimate
end GPFilament.ProfileUpdate
