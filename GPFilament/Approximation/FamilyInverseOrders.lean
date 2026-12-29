/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilyInverseSource

/-! # Converting between derivative bounds for a family and the radial orders -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology BigOperators

namespace GPFilament.FamilyInverse

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open SymbolCalculus

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} {R : ℝ}

def phaseLinear (w : ℝ → ℝ) (L : ℂ →L[ℝ] ℝ) (y : ℝ²) : ℂ →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.mul ℝ ℂ (psiFactor w y))

theorem phaseLinear_eq (w : ℝ → ℝ) (L : ℂ →L[ℝ] ℝ) (g : ℝ² → ℂ) (y : ℝ²) :
    phaseLinear w L y (g y) = L (GLSolvability.psi w g y) := by
  change L (psiFactor w y * g y) = L (g y / (Complex.I * GLSolvability.vortex w y))
  rw [div_eq_mul_inv]
  exact congrArg L (mul_comm _ _)

theorem param_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hU : UniqueDiffOn ℝ U)
    {g : X → ℝ² → E} {v : X} (hv : v ∈ U) (y : ℝ²)
    (hg : DifferentiableWithinAt ℝ (g · y) U v) (L : ℝ² → E →L[ℝ] F) (a : X) :
    paramOp U a (fun x z ↦ L z (g x z)) v y = L y (paramOp U a g v y) :=
  congrArg (fun A : X →L[ℝ] F ↦ A a)
    (((L y).hasFDerivAt.comp_hasFDerivWithinAt v hg.hasFDerivWithinAt).fderivWithin (hU v hv))

theorem radial_ratio_bound {t s l : ℝ} (ht : 1 ≤ t) (hs : s ≤ l) :
    ((1+t)/t)^s ≤ (2:ℝ)^max l 0 := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have h₁ : 1 ≤ (1+t)/t := (le_div_iff₀ ht₀).mpr (by linarith)
  have h₂ : (1+t)/t ≤ 2 := (div_le_iff₀ ht₀).mpr (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_le h₁ (hs.trans (le_max_left _ _))).trans
    (Real.rpow_le_rpow (by linarith) h₂ (le_max_right _ _))

theorem to_radial {t s l : ℝ} (ht : 1 ≤ t) (hs : s ≤ l) :
    (1+t)^s ≤ (2:ℝ)^max l 0 * t^s := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  rw [show (1+t)^s = ((1+t)/t)^s*t^s by
    rw [← Real.mul_rpow (by positivity) ht₀.le,div_mul_cancel₀ _ ht₀.ne']]
  exact mul_le_mul_of_nonneg_right (radial_ratio_bound ht hs) (Real.rpow_nonneg ht₀.le _)

theorem from_radial {t s l : ℝ} (ht : 1 ≤ t) (hs : -s ≤ l) :
    t^s ≤ (2:ℝ)^max l 0 * (1+t)^s := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hd : 0 < (1+t)/t := by positivity
  rw [show t^s = ((1+t)/t)^(-s)*(1+t)^s by
    rw [Real.rpow_neg hd.le,← div_eq_inv_mul,← Real.div_rpow (by positivity) hd.le]
    congr 1
    field_simp]
  exact mul_le_mul_of_nonneg_right (radial_ratio_bound ht hs) (by positivity)

theorem annulus_closure {r : ℝ} {y : ℝ²} (hy : 1 ≤ ‖y‖) (hy' : ‖y‖ < r) :
    y ∈ closure {z : ℝ² | 1 < ‖z‖ ∧ ‖z‖ < r} := by
  by_cases h : 1 < ‖y‖
  · exact subset_closure ⟨h,hy'⟩
  have hy₀ : ‖y‖ = 1 := le_antisymm (le_of_not_gt h) hy
  let f (t : ℝ) := t • y
  have hc : Continuous f := continuous_id.smul continuous_const
  have hT : Tendsto f (𝓝[>] (1:ℝ)) (𝓝 y) := by
    have H : Tendsto f (𝓝[>] (1:ℝ)) (𝓝 (f 1)) :=
      (hc.continuousAt (x := (1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [f,one_smul] using H
  have hE : ∀ᶠ t : ℝ in 𝓝[>] (1:ℝ), f t ∈ {z : ℝ² | 1 < ‖z‖ ∧ ‖z‖ < r} := by
    filter_upwards [Ioo_mem_nhdsGT (show 1 < r by simpa [hy₀] using hy')] with t ht
    change 1 < ‖t • y‖ ∧ ‖t • y‖ < r
    rw [norm_smul,Real.norm_of_nonneg (by linarith [ht.1] : 0 ≤ t),hy₀,mul_one]
    exact ht
  exact mem_closure_of_tendsto hT hE

theorem source_jet_order {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (H : SourceFamily (X := X) U R) (hU : UniqueDiffOn ℝ U)
    {a b B : ℝ} (hR : 20 ≤ R) {m n j : ℕ} (hm : j+n ≤ m)
    (hB : 0 ≤ B)
    (hh : IsFieldSymbol w m B a b U (2*R) H.eval)
    {v : X} (hv : v ∈ U) (u : Fin j → X) :
    HasOrder w n
      (max ((5:ℝ)^n) (max ((2:ℝ)^max a 0) ((2:ℝ)^max b 0)) * B * ∏ i, ‖u i‖)
      a b 0 ((H.jet hU j u).source v) := by
  let A := max ((5:ℝ)^n) (max ((2:ℝ)^max a 0) ((2:ℝ)^max b 0))
  let J := H.jet hU j u
  let S := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < 2*R}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hSU : S ⊆ ({0}ᶜ : Set ℝ²) :=
    fun y hy h0 ↦ by have h := hy.1; norm_num [mem_singleton_iff.mp h0] at h
  have hMix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {D : Set ℝ²} (hD : IsOpen D) (F : SourceFamily (X := X) U R → X → ℝ² → E)
      (hF : ∀ H', ContDiffOn ℝ ∞ (uncurry (F H')) (U ×ˢ D))
      (hder : ∀ H' a v, v ∈ U → ∀ y ∈ D,
        F (H'.derivative hU a) v y = paramOp U a (F H') v y)
      {p : ℝ} (hSym : IsSymbol m B p U D (F H)) (k : ℕ) (hk : k ≤ n) {y : ℝ²} (hy : y ∈ D) :
      ‖iteratedFDeriv ℝ k (F J v) y‖ ≤ (B * (1+‖y‖)^(p-(k:ℝ))) * ∏ i, ‖u i‖ := by
    rw [← iterated_family_eval hU hD F hF hder H hv hy j k u]
    exact ContinuousMultilinearMap.le_of_opNorm_le
      (mixed_bound hU hD hSym (by omega : j+k ≤ m) hv hy) u
  have hcore (k : ℕ) (hk : k ≤ n) {y : ℝ²} (hy : y ∈ ball (0:ℝ²) 5) :
      ‖iteratedFDeriv ℝ k (J.eval v) y‖ ≤ A*B*∏ i, ‖u i‖ := by
    have H₀ := hMix isOpen_ball (fun H' ↦ H'.eval)
      (fun H' ↦ H'.smooth.mono (prod_mono_right (subset_univ _)))
      (fun H' a' x hx z _ ↦ H'.derivative_eval hU a' hx z) hh.core k hk hy
    have hpow : (1+‖y‖) ^ (0-(k:ℝ)) ≤ A := by
      have hExp : 0-(k:ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_nonneg k)
      refine (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hExp).trans ?_
      rw [Real.rpow_zero]
      exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) : 1 ≤ (5:ℝ)^n).trans (le_max_left _ _)
    exact H₀.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hpow hB).trans_eq (mul_comm _ _)) (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
  have hPart (p : ℝ) (L : ℂ →L[ℝ] ℝ) (hp : (2:ℝ)^max p 0 ≤ A)
      (hP : IsSymbol m B p U S (fun x y ↦ L (GLSolvability.psi w (H.eval x) y))) :
      ∀ k ≤ n, ∀ y, 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ k (fun z ↦ L (GLSolvability.psi w (J.eval v) z)) y‖ ≤
          A*B*(∏ i, ‖u i‖)*‖y‖^(p-(k:ℝ)) := by
    intro k hk y hy
    let F (H' : SourceFamily (X := X) U R) (x : X) (z : ℝ²) :=
      L (GLSolvability.psi w (H'.eval x) z)
    have hF (H' : SourceFamily (X := X) U R) : ContDiffOn ℝ ∞ (uncurry (F H')) (U ×ˢ S) :=
      L.contDiff.comp_contDiffOn (psi_family_smooth hw hSU (H'.smooth.mono (prod_mono_right (subset_univ _))))
    have hd (H' : SourceFamily (X := X) U R) (a' x : X) (hx : x ∈ U) (z : ℝ²) (_ : z ∈ S) :
        F (H'.derivative hU a') x z = paramOp U a' (F H') x z := by
      have hh := (smooth_section_right (f := H'.eval) H'.smooth (mem_univ z)).differentiableOn (by simp) x hx
      simp only [F,← phaseLinear_eq]
      rw [param_linear hU hx z hh, H'.derivative_eval hU a' hx z]
    have hAnn (z : ℝ²) (hz : z ∈ S) :
        ‖iteratedFDeriv ℝ k (F J v) z‖ ≤
          A*B*(∏ i, ‖u i‖)*‖z‖^(p-(k:ℝ)) := by
      refine (hMix hS F hF hd hP k hk hz).trans ?_
      have hW := (to_radial hz.1.le (show p-(k:ℝ) ≤ p by linarith)).trans
        (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (norm_nonneg _) _))
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hB)
        (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)).trans_eq (by ring)
    by_cases hz : ‖y‖ < 2*R
    · have hcl := annulus_closure hy hz
      let : NeBot (𝓝[S] y) := mem_closure_iff_nhdsWithin_neBot.mp hcl
      have hy₀ : y ≠ 0 := by intro h; norm_num [h] at hy
      have hG := L.contDiff.comp_contDiffOn
        (contDiffOn_psi_smooth hw (PlanarSource.smooth (J.source v)))
      have hc := (((hG.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hy₀)).iteratedFDeriv_right
        (i := k) (m := 0) (by simp)).continuousAt.norm).continuousWithinAt (s := S)
      have hd' : ContinuousWithinAt (fun z : ℝ² ↦
          A*B*(∏ i, ‖u i‖)*‖z‖^(p-(k:ℝ))) S y :=
        (continuousAt_const.mul (continuous_norm.continuousAt.rpow_const (by
          left; exact norm_ne_zero_iff.mpr hy₀))).continuousWithinAt
      exact le_of_tendsto_of_tendsto hc hd' (Filter.eventually_of_mem self_mem_nhdsWithin hAnn)
    · have hy' : R < ‖y‖ := (by linarith : R < 2*R).trans_le (le_of_not_gt hz)
      have he : F J v =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy'] with z hz
        simp [F,GLSolvability.psi,SourceFamily.eval,J.support v hv z hz.le]
      have hZ : ‖iteratedFDeriv ℝ k (fun _ : ℝ² ↦ (0:ℝ)) y‖ = 0 := by
        cases k with
        | zero => rw [norm_iteratedFDeriv_zero,norm_zero]
        | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _) ,Pi.zero_apply,norm_zero]
      change ‖iteratedFDeriv ℝ k (F J v) y‖ ≤ _
      rw [(he.iteratedFDeriv ℝ k).eq_of_nhds,hZ]
      positivity
  have hEta : (H.jet hU j u).eval v = ((H.jet hU j u).source v : ℝ² → ℂ) := by
    funext z
    rfl
  refine ⟨fun k hk y hy ↦ ?_, ?_, ?_⟩
  · have hc := (PlanarSource.smooth (J.source v)).continuous_iteratedFDeriv (by simp : (k:ℕ∞ω) ≤ ∞)
    have hc' : IsClosed {y : ℝ² | ‖iteratedFDeriv ℝ k (J.eval v) y‖ ≤ A*B*∏ i, ‖u i‖} :=
      isClosed_le hc.norm continuous_const
    have hh := closure_minimal (fun y hy ↦ hcore k hk hy) hc'
    rw [closure_ball _ (by norm_num : (5:ℝ) ≠ 0)] at hh
    exact hh (mem_closedBall_zero_iff.mpr hy)
  · intro k hk y hy
    simpa only [A,J,hEta,Complex.reCLM_apply,pow_zero,mul_one] using hPart a Complex.reCLM
      ((le_max_left _ _).trans (le_max_right _ _)) hh.phase k hk y hy
  · intro k hk y hy
    simpa only [A,J,hEta,Complex.imCLM_apply,pow_zero,mul_one] using hPart b Complex.imCLM
      ((le_max_right _ _).trans (le_max_right _ _)) hh.amplitude k hk y hy

end GPFilament.FamilyInverse
