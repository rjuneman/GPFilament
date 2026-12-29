/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Approximation.StageResidualProfile
import GPFilament.Approximation.ChartForcingGradient
import GPFilament.Approximation.MotionFamilyModel
import Mathlib.Analysis.Calculus.MeanValue

/-! # Jets of the centred field profile -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalField

open PhaseKernel ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ℝ × ℝ²
local notation "Joint" => (ℝ × ℝ) × ℝ²

theorem exp_fderivWithin {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℂ} {x : E} (hS : UniqueDiffWithinAt ℝ S x)
    (hf : DifferentiableWithinAt ℝ f S x) :
    fderivWithin ℝ (Complex.exp ∘ f) S x = Complex.exp (f x) • fderivWithin ℝ f S x := by
  have H := ((Complex.hasDerivAt_exp (f x)).hasFDerivAt.restrictScalars ℝ)
    |>.comp_hasFDerivWithinAt x hf.hasFDerivWithinAt
  rw [H.fderivWithin hS]
  ext v
  change (fderivWithin ℝ f S x v) * Complex.exp (f x) = _
  rw [mul_comm]
  rfl

theorem norm_exp_sub_one_strip (z : ℂ) {B : ℝ} (hB : 0 ≤ B) (hz : z.re ≤ B) :
    ‖Complex.exp z - 1‖ ≤ Real.exp B * ‖z‖ := by
  let S : Set ℂ := Complex.reCLM ⁻¹' Iic B
  have hS : Convex ℝ S := (convex_Iic B).linear_preimage Complex.reCLM.toLinearMap
  have h₀ : (0:ℂ) ∈ S := by simpa [S] using hB
  have h₁ : z ∈ S := hz
  have H := hS.norm_image_sub_le_of_norm_fderiv_le (f := Complex.exp)
    (fun z hz ↦ ((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ).differentiableAt)
    (C := Real.exp B) (fun z hz ↦ by
      have hh := ((Complex.hasDerivAt_exp z).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hh]
      refine opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
      change ‖v*Complex.exp z‖ ≤ _
      rw [norm_mul,Complex.norm_exp,mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz) (norm_nonneg _))
    h₀ h₁
  simpa only [Complex.exp_zero,sub_zero] using H

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxSynthPendingDepth 16 in
set_option maxHeartbeats 1200000 in
/-- All orders retain one small factor from the exponent. -/
theorem exp_sub_one_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ 0, ∀ {S : Set E} {f : E → ℂ} {A D : ℝ}, UniqueDiffOn ℝ S →
      A ≤ D → 1 ≤ D → JetBound n S f A → (∀ x ∈ S, |(f x).re| ≤ B) →
      JetBound n S (fun x ↦ Complex.exp (f x) - 1) (C*D^n*A) := by
  obtain ⟨C,hC,hExp⟩ := StageResidual.exponent_jet (E := E) n hB
  let : NormedAddCommGroup (E →L[ℝ] ℂ) := inferInstance
  let : NormedSpace ℝ (E →L[ℝ] ℂ) := inferInstance
  let : NormedAddCommGroup ((E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ)) := inferInstance
  let P : ℂ →L[ℝ] (E →L[ℝ] ℂ) →L[ℝ] (E →L[ℝ] ℂ) :=
    (compL ℝ E ℂ ℂ).comp (ContinuousLinearMap.mul ℝ ℂ)
  let K := max (Real.exp B) (‖P‖*(2:ℝ)^n*C)
  have hK : 0 ≤ K := (Real.exp_pos _).le.trans (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro S f A D hS hAD hD hf hRe
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hD₁ : 1 ≤ D^n := one_le_pow₀ hD
  have hE := hExp hD hS hf.smooth hRe
    (fun k _ hk x hx ↦ (hf.bound k hk x hx).trans hAD)
  refine ⟨mul_nonneg (mul_nonneg hK (pow_nonneg hD₀ _)) hf.nonneg, hf.smooth.cexp.sub contDiffOn_const,?_⟩
  intro k hk x hx
  rcases k with _ | k
  · rw [norm_iteratedFDerivWithin_zero]
    have h := hf.bound 0 hk x hx
    rw [norm_iteratedFDerivWithin_zero] at h
    exact (norm_exp_sub_one_strip (f x) hB ((le_abs_self _).trans (hRe x hx))).trans
      (mul_le_mul ((le_max_left _ _).trans (le_mul_of_one_le_right hK hD₁)) h (norm_nonneg _) (by positivity))
  · have hJ : JetBound k S (fderivWithin ℝ f S) A :=
      ChartForcing.derivative_jet hS (hf.of_le_order hk)
    have hP := (hE.of_le_order (show k ≤ n by omega)).bilinear P hJ hS
    have hEq : EqOn (fun x ↦ P ((Complex.exp ∘ f) x) (fderivWithin ℝ f S x))
        (fderivWithin ℝ (Complex.exp ∘ f) S) S := by
      intro x hx
      rw [exp_fderivWithin (hS x hx) ((hf.smooth.differentiableOn (by simp)) x hx)]
      ext v
      rfl
    have H := (hP.congr (fun z hz ↦ (hEq hz).symm)).bound k le_rfl x hx
    rw [norm_iteratedFDerivWithin_fderivWithin hS hx] at H
    rw [iteratedFDerivWithin_sub_const_apply (by omega : 1 ≤ k+1) hS hx]
    refine H.trans ?_
    have hpow : (2:ℝ)^k ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      _ ≤ ‖P‖*(2:ℝ)^n*(C*D^n)*A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) hE.nonneg) hf.nonneg
      _ = (‖P‖*(2:ℝ)^n*C)*D^n*A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hf.nonneg

set_option maxHeartbeats 800000 in
/-- Restrict joint jets to a slice of the slab. The resulting derivatives are ordinary ones. -/
theorem fibre_jet {n : ℕ} {R T B : ℝ} {f : Joint → ℂ}
    (hT : 0 < T) (hf : JetBound n ((univ ×ˢ Icc 0 T) ×ˢ ball 0 R) f B)
    {t : ℝ} (ht : t ∈ Icc 0 T) {y : ℝ²} (hy : y ∈ ball 0 R) (s : ℝ) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDeriv ℝ k (fun p : Fibre ↦ f ((p.1,t),p.2)) (s,y)‖ ≤ B := by
  let W : Set Joint := (univ ×ˢ Icc 0 T) ×ˢ ball 0 R
  let L : Fibre →L[ℝ] Joint := ((fst ℝ ℝ ℝ²).prod 0).prod (snd ℝ ℝ ℝ²)
  let A := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ Fibre ((0,t),0)
  have hA (p : Fibre) : A p = ((p.1,t),p.2) := by
    change ((p.1+0,0+t),p.2+0) = _
    simp
  have hL : ‖A.contLinear‖ ≤ 1 := by
    change ‖L+0‖ ≤ 1
    rw [add_zero]
    refine opNorm_le_bound _ zero_le_one fun p ↦ ?_
    change ‖((p.1,(0:ℝ)),p.2)‖ ≤ 1*‖p‖
    simp [Prod.norm_def]
  let V : Set Fibre := univ ×ˢ ball 0 R
  have hV : IsOpen V := isOpen_univ.prod isOpen_ball
  have hm : MapsTo A V ((univ ×ˢ Icc 0 T) ×ˢ ball 0 R) := fun p hp ↦ by
    rw [hA]
    exact ⟨⟨mem_univ _,ht⟩,hp.2⟩
  have hW : UniqueDiffOn ℝ W := (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)).prod isOpen_ball.uniqueDiffOn
  have hp : (s,y) ∈ V := ⟨mem_univ _,hy⟩
  have H := affine_iterated_bound A hW hV.uniqueDiffOn hm hp (hf.smooth.of_le (by simp : (k : ℕ∞ω) ≤ ∞))
  have hEq : f ∘ A = fun p ↦ f ((p.1,t),p.2) := funext fun p ↦ congrArg f (hA p)
  rw [hEq,iteratedFDerivWithin_of_isOpen k hV hp] at H
  exact (H.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))).trans
    (hf.bound k hk _ (hm hp))


/-- A local jet bound for the difference between the centred profile and the stationary vortex. -/
theorem profile_difference {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {T R r H A D : ℝ} {E : Joint → ℂ} {Ξ : (ℝ × ℝ) → ℝ² → ℂ},
      0 < T → 5 ≤ R → r ≤ R → 0 ≤ H → H ≤ 1 → H ≤ A → A ≤ D → 1 ≤ D →
      let S : Set Joint := (univ ×ˢ Icc 0 T) ×ˢ ball 0 r
      JetBound n S E A → (∀ p ∈ S, |(E p).re| ≤ 1) →
      IsFieldSymbol w n H 0 (-1) (univ ×ˢ Icc 0 T) R Ξ →
      JetBound n S (fun p ↦ Complex.exp (E p)*innerFactor w (Ξ p.1) p.2 -
        GLSolvability.vortex w p.2) (C*D^n*A) := by
  obtain ⟨B,hB,hΞ⟩ := InnerField.complex_field_symbol (P := ℝ) hw n
  obtain ⟨J,hJ,hParts⟩ := InnerField.correction_parts_symbol (P := ℝ) hw n
  obtain ⟨V,hV,hVortex⟩ := InnerField.vortex_family_symbol (P := ℝ) hw n
  let K := J*B
  obtain ⟨P,hP,hDiff⟩ := exp_sub_one_jet (E := Joint) n (show 0 ≤ 1+K by dsimp [K]; positivity)
  obtain ⟨Q,hQ,hExp⟩ := StageResidual.exponent_jet (E := Joint) n (show 0 ≤ 1+K by dsimp [K]; positivity)
  let L := ContinuousLinearMap.mul ℝ ℂ
  let C := ‖L‖*(2:ℝ)^n*(1+K)^n*(P*(1+K)*V + Q*K)
  refine ⟨C,by dsimp [C,K]; positivity,?_⟩
  intro T R r H A D E Ξ hT hR hr hH hH₁ hHA hAD hD S hE hRe hΞ'
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hUt : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc 0 T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hS := hUt.prod (isOpen_ball (x := (0:ℝ²)) (ε := r)).uniqueDiffOn
  have hU := hUt.prod (isOpen_ball (x := (0:ℝ²)) (ε := R)).uniqueDiffOn
  have hs : S ⊆ (univ ×ˢ Icc 0 T) ×ˢ ball 0 R := prod_mono_right (ball_subset_ball hr)
  have hξ := hΞ (uniqueDiffOn_Icc hT) hR hH hΞ'
  obtain ⟨hCutS,hLogS⟩ := hParts (uniqueDiffOn_Icc hT) hR (mul_nonneg hB hH) hξ
  have hCut := MotionFamily.jet_restrict
    (StageResidual.symbol_jet le_rfl (by positivity) hUt isOpen_ball hCutS) hS hU hs
  have hLog := MotionFamily.jet_restrict
    (StageResidual.symbol_jet le_rfl (by positivity) hUt isOpen_ball hLogS) hS hU hs
  have hW := StageResidual.symbol_jet le_rfl hV hUt isOpen_ball (hVortex (R := r) (uniqueDiffOn_Icc hT))
  let μ (p : Joint) := E p + logPart w (Ξ p.1) p.2
  have hμ : JetBound n S μ ((1+K)*A) := (hE.add hLog hS).mono (by
    change A+J*(B*H) ≤ (1+K)*A
    dsimp [K]
    nlinarith only [mul_le_mul_of_nonneg_left hHA (show 0 ≤ J*B by positivity)])
  have hμRe (p : Joint) (hp : p ∈ S) : |(μ p).re| ≤ 1+K := by
    have h := hLog.bound 0 (Nat.zero_le _) p hp
    rw [norm_iteratedFDerivWithin_zero] at h
    exact (abs_add_le ..).trans (add_le_add (hRe p hp)
      ((Complex.abs_re_le_norm _).trans (h.trans (by
        dsimp [K]
        nlinarith only [mul_le_mul_of_nonneg_left hH₁ (show 0 ≤ J*B by positivity)]))))
  have hDD : 1 ≤ (1+K)*D := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hK) hD
  have hμD : (1+K)*A ≤ (1+K)*D := mul_le_mul_of_nonneg_left hAD (by positivity)
  have hEx := hExp hDD hS hμ.smooth hμRe (fun k _ hk x hx ↦ (hμ.bound k hk x hx).trans hμD)
  have hExm := hDiff hS hμD hDD hμ hμRe
  have hFin := (hW.bilinear L hExm hS).add (hCut.bilinear L hEx hS) hS
  refine (hFin.mono ?_).congr ?_
  · change ‖L‖*(2:ℝ)^n*V*(P*((1+K)*D)^n*((1+K)*A)) +
        ‖L‖*(2:ℝ)^n*(J*(B*H))*(Q*((1+K)*D)^n) ≤ C*D^n*A
    rw [mul_pow]
    dsimp [C,K]
    have h := mul_le_mul_of_nonneg_left hHA (show 0 ≤ J*B*(‖L‖*(2:ℝ)^n*(Q*((1+J*B)^n*D^n))) by positivity)
    nlinarith only [h]
  · intro x _
    symm
    change GLSolvability.vortex w x.2 * (Complex.exp (μ x)-1) +
      (coreCut x.2 : ℂ)*Ξ x.1 x.2 * Complex.exp (μ x) =
      Complex.exp (E x)*innerFactor w (Ξ x.1) x.2 - GLSolvability.vortex w x.2
    rw [innerFactor, show μ x = E x + logPart w (Ξ x.1) x.2 from rfl, Complex.exp_add]
    ring

end GPFilament.TerminalField
