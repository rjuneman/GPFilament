/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.ZerosGeometry
public import GPFilament.Conclusion.ExactBounds
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.Zeros

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {X E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem weighted_product (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1) {f : X → E} {g : X → F}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {U V ν : ℝ} (hU : 0 ≤ U) (_hV : 0 ≤ V)
    (hν : 0 ≤ ν) {x : X} {n : ℕ}
    (hfB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ U*ν^i)
    (hgB : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ V*ν^i) :
    ‖iteratedFDeriv ℝ n (fun y ↦ B (f y) (g y)) x‖ ≤ (2:ℝ)^n*U*V*ν^n := by
  refine (B.norm_iteratedFDeriv_le_of_bilinear_of_le_one hf hg x (by simp) hB).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*(U*V*ν^n) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range_succ_iff.mp hj
      refine (mul_le_mul
        (mul_le_mul_of_nonneg_left (hfB j hj') (Nat.cast_nonneg _))
        (hgB (n-j) (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
      calc
        _ = (n.choose j : ℝ)*(U*V*(ν^j*ν^(n-j))) := by ring
        _ = _ := by rw [← pow_add,show j+(n-j) = n by omega]
    _ = _ := by
      rw [← Finset.sum_mul]
      have h : (∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)) = (2:ℝ)^n := by
        exact_mod_cast Nat.sum_range_choose n
      rw [h]
      ring

theorem linear_jet_le (L : X →L[ℝ] E) {B : ℝ} (hB : ‖L‖ ≤ B) {x : X} (hx : ‖L x‖ ≤ B)
    (n : ℕ) : ‖iteratedFDeriv ℝ n L x‖ ≤ B := by
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hx
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv]
    rw [show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv]
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hB
    | succ n =>
      simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),Pi.zero_apply,norm_zero]
      exact (norm_nonneg _).trans hB

theorem lift_spatial_jet {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ × X) :
    ‖iteratedFDeriv ℝ n (fun p : ℝ × X ↦ f p.1) x‖ ≤ ‖iteratedDeriv n f x.1‖ := by
  let L := ContinuousLinearMap.fst ℝ ℝ X
  change ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ,Fintype.card_fin,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))

set_option maxHeartbeats 450000 in
theorem chart_jets {f e₁ e₂ : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) (h₁ : ContDiff ℝ ∞ e₁)
    (h₂ : ContDiff ℝ ∞ e₂) {ε B : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hB : 0 ≤ B)
    {m : ℕ} (h : ∀ j ≤ m, ∀ s, ‖iteratedDeriv j f s‖ ≤ B ∧
      ‖iteratedDeriv j e₁ s‖ ≤ B ∧ ‖iteratedDeriv j e₂ s‖ ≤ B)
    (j : ℕ) (hj : j ≤ m) (x : ℝ × ℝ²) (hx : ‖x.2‖ ≤ 1) :
    ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ² ↦ tubePoint f e₁ e₂ p.1 (ε • p.2)) x‖ ≤
      B+2*(2:ℝ)^m*B := by
  let L (i : Fin 2) := ε • (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ ℝ²)
  have hl (i : Fin 2) (z : ℝ × ℝ²) : L i z = (ε • z.2) i := rfl
  have hn (i : Fin 2) : ‖L i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [hl,PiLp.smul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg hε,one_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hε').trans (PiLp.norm_apply_le _ _)).trans (norm_snd_le _)
  have hL (i : Fin 2) (l : ℕ) : ‖iteratedFDeriv ℝ l (L i) x‖ ≤ 1 := by
    refine linear_jet_le _ (hn i) ?_ l
    rw [hl,PiLp.smul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg hε]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hε').trans (PiLp.norm_apply_le _ _)).trans hx
  have h₁' := weighted_product (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³) ContinuousLinearMap.opNorm_lsmul_le
    (L 0).contDiff (show ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ e₁ z.1) from h₁.comp contDiff_fst) zero_le_one hB zero_le_one (n := j)
    (fun l _ ↦ by simpa only [one_pow,mul_one] using hL 0 l)
    (fun l hl' ↦ by
      simpa only [one_pow,mul_one] using (lift_spatial_jet h₁ l x).trans (h l (hl'.trans hj) x.1).2.1)
  have h₂' := weighted_product (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ³ →L[ℝ] ℝ³) ContinuousLinearMap.opNorm_lsmul_le
    (L 1).contDiff (show ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ e₂ z.1) from h₂.comp contDiff_fst) zero_le_one hB zero_le_one (n := j)
    (fun l _ ↦ by simpa only [one_pow,mul_one] using hL 1 l)
    (fun l hl' ↦ by
      simpa only [one_pow,mul_one] using (lift_spatial_jet h₂ l x).trans (h l (hl'.trans hj) x.1).2.2)
  have hc₁ : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ L 0 z • e₁ z.1) :=
    (L 0).contDiff.smul (h₁.comp contDiff_fst)
  have hc₂ : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ L 1 z • e₂ z.1) :=
    (L 1).contDiff.smul (h₂.comp contDiff_fst)
  have hsum : (fun p : ℝ × ℝ² ↦ tubePoint f e₁ e₂ p.1 (ε • p.2)) =
      (fun p ↦ f p.1) + (fun p ↦ L 0 p • e₁ p.1) + (fun p ↦ L 1 p • e₂ p.1) := rfl
  have hf' : ContDiff ℝ ∞ (fun z : ℝ × ℝ² ↦ f z.1) := hf.comp contDiff_fst
  let F : ℝ × ℝ² → ℝ³ := fun p ↦ f p.1
  let G : ℝ × ℝ² → ℝ³ := fun p ↦ L 0 p • e₁ p.1
  let J : ℝ × ℝ² → ℝ³ := fun p ↦ L 1 p • e₂ p.1
  have hFG : ContDiff ℝ ∞ (F+G) := hf'.add hc₁
  rw [hsum]
  change ‖iteratedFDeriv ℝ j (F+G+J) x‖ ≤ _
  rw [iteratedFDeriv_add_apply (f := F+G) (g := J) (i := j) (hFG.contDiffAt.of_le (by simp))
    (hc₂.contDiffAt.of_le (by simp)),iteratedFDeriv_add_apply (f := F) (g := G) (i := j)
      (hf'.contDiffAt.of_le (by simp)) (hc₁.contDiffAt.of_le (by simp))]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  have H := lift_spatial_jet hf j x |>.trans (h j hj x.1).1
  have hpow : (2:ℝ)^j ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hj
  simp only [one_pow,mul_one] at h₁' h₂'
  change ‖iteratedFDeriv ℝ j F x‖ ≤ B at H
  change ‖iteratedFDeriv ℝ j G x‖ ≤ (2:ℝ)^j*B at h₁'
  change ‖iteratedFDeriv ℝ j J x‖ ≤ (2:ℝ)^j*B at h₂'
  nlinarith only [H,h₁',h₂',mul_le_mul_of_nonneg_right hpow hB]

def phaseFactor (s : ℝ) : ℂ := Complex.exp (-(Complex.I * (s:ℂ)))

theorem phaseFactor_smooth : ContDiff ℝ ∞ phaseFactor := by
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).neg.cexp

theorem phaseFactor_deriv (s : ℝ) : HasDerivAt phaseFactor (-Complex.I*phaseFactor s) s := by
  have H := (GLSolvability.hasDerivAt_exp_mul_I (-s)).scomp s (hasDerivAt_id' s).neg
  have he : (fun x : ℝ ↦ Complex.exp ((x:ℂ)*Complex.I)) ∘ Neg.neg = phaseFactor := by
    funext x
    simp [phaseFactor,mul_comm]
  change HasDerivAt ((fun x : ℝ ↦ Complex.exp ((x:ℂ)*Complex.I)) ∘ Neg.neg) _ s at H
  rw [he] at H
  convert H using 1
  simp [phaseFactor,mul_comm]

theorem phaseFactor_iterated (n : ℕ) :
    iteratedDeriv n phaseFactor = fun s ↦ (-Complex.I)^n*phaseFactor s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih]
    funext s
    rw [((phaseFactor_deriv s).const_mul ((-Complex.I)^n)).deriv]
    ring

theorem phase_jets {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {ν : ℝ} (hν : 1 ≤ ν)
    {s : ℝ} {m : ℕ}
    (h : ∀ i ≤ m, 1 ≤ i → |iteratedDeriv i β s| ≤ ν)
    {j : ℕ} (hj : j ≤ m) (y : ℝ²) :
    ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ² ↦ phaseFactor (β p.1)) (s,y)‖ ≤
      m.factorial*ν^j := by
  have he (i : ℕ) (t : ℝ) : ‖iteratedFDeriv ℝ i phaseFactor t‖ = 1 := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,phaseFactor_iterated,norm_mul,norm_pow,norm_neg,
      Complex.norm_I,one_pow,one_mul,phaseFactor]
    simpa [mul_comm,Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-t)
  refine (lift_spatial_jet (phaseFactor_smooth.comp hβ) j (s,y)).trans ?_
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have H := norm_iteratedFDeriv_comp_le phaseFactor_smooth hβ (by simp : (j:ℕ∞ω) ≤ ∞) s
    (C := 1) (D := ν) (fun i _ ↦ (he i (β s)).le)
    (fun i hi hj' ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
      exact (h i (hj'.trans hj) hi).trans (le_self_pow₀ hν (by omega)))
  exact H.trans (by simp only [mul_one]; gcongr)

end GPFilament.Zeros
