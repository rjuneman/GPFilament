/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilyInverseOrders
import GPFilament.Approximation.FamilyInverseMoments

/-! # The polynomial inverse on families of tube symbols -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology BigOperators

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace FamilyInverse

open SymbolCalculus

def SmoothFamilyInverse (𝒦 : planarSource →ₗ[ℝ] (ℝ² → ℂ)) : Prop :=
  ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {R : ℝ} {H : P → planarSource},
    Convex ℝ U → UniqueDiffOn ℝ U →
    ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ (H z.1 : ℝ² → ℂ) z.2) (U ×ˢ univ) →
    (∀ a ∈ U, ∀ y, R ≤ ‖y‖ → (H a : ℝ² → ℂ) y = 0) →
    ContDiffOn ℝ ∞ (fun z : P × ℝ² ↦ 𝒦 (H z.1) z.2) (U ×ˢ univ) ∧
    ∀ a ∈ U, ∀ (v : P) (H' : planarSource),
      (∀ y, (H' : ℝ² → ℂ) y = fderivWithin ℝ (fun a ↦ (H a : ℝ² → ℂ) y) U a v) →
      ∀ y, fderivWithin ℝ (fun a ↦ 𝒦 (H a) y) U a v = 𝒦 H' y

theorem solved_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (𝒦 : planarSource →ₗ[ℝ] (ℝ² → ℂ)) (h𝒦 : SmoothFamilyInverse 𝒦)
    (m : ℕ) (p q : ℝ) :
    ∃ C : ℝ, ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {U : Set X} {R A : ℝ} {L : ℕ} (H : SourceFamily (X := X) U R)
      (_hUc : Convex ℝ U) (hU : UniqueDiffOn ℝ U), 1 ≤ R → 0 ≤ A →
      (∀ j ≤ m, ∀ u : Fin j → X, ∀ v ∈ U,
        HasOrder w m (A * ∏ i, ‖u i‖) p q L (𝒦 ((H.jet hU j u).source v))) →
      IsFieldSymbol w m (C * (1+Real.log R)^L * A) p q U R (fun v ↦ 𝒦 (H.source v)) := by
  let M := (2:ℝ)^m
  let W := max ((6:ℝ)^m) (max ((2:ℝ)^max ((m:ℝ)-p) 0) ((2:ℝ)^max ((m:ℝ)-q) 0))
  refine ⟨M*W,?_⟩
  intro X _ _ U R A L H hUc hU hR hA hOrd
  let S := {y : ℝ² | 1 < ‖y‖ ∧ ‖y‖ < R}
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hSN : S ⊆ ({0}ᶜ : Set ℝ²) := fun y hy h0 ↦ by
    have H := hy.1
    norm_num [mem_singleton_iff.mp h0] at H
  let F (J : SourceFamily (X := X) U R) (v : X) (y : ℝ²) := 𝒦 (J.source v) y
  have hF (J : SourceFamily (X := X) U R) : ContDiffOn ℝ ∞ (uncurry (F J)) (U ×ˢ univ) :=
    (h𝒦 (H := J.source) hUc hU J.smooth J.support).1
  have hder (J : SourceFamily (X := X) U R) (a v : X) (hv : v ∈ U) (y : ℝ²) :
      F (J.derivative hU a) v y = paramOp U a (F J) v y :=
    ((h𝒦 (H := J.source) hUc hU J.smooth J.support).2 v hv a ((J.derivative hU a).source v)
      (J.derivative_eval hU a hv) y).symm
  let D := (1+Real.log R)^L
  have hD₁ : 1 ≤ D := one_le_pow₀ (by linarith [Real.log_nonneg hR])
  have hW₁ : 1 ≤ W := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 6)).trans (le_max_left _ _)
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  have hW₀ : 0 ≤ W := zero_le_one.trans hW₁
  have hcore (j k : ℕ) (hjk : j+k ≤ m) (v : X) (hv : v ∈ U) (y : ℝ²)
      (hy : y ∈ ball (0:ℝ²) 5) :
      ‖iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (F H z) y) U v‖ ≤ D*A := by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
    have he := iterated_family_eval hU isOpen_univ F hF
      (fun J a v hv y _ ↦ hder J a v hv y) H hv (mem_univ y) j k u
    rw [he]
    have h := (hOrd j (by omega) u v hv).core k (by omega) y (mem_ball_zero_iff.mp hy).le
    exact h.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA hD₁)
      (Finset.prod_nonneg fun i _ ↦ norm_nonneg _))
  have hPart (s : ℝ) (P : ℂ →L[ℝ] ℝ) (hP : (2:ℝ)^max ((m:ℝ)-s) 0 ≤ W)
      (hOrd' : ∀ j ≤ m, ∀ u : Fin j → X, ∀ v ∈ U, ∀ k ≤ m, ∀ y : ℝ², 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ k (fun z ↦ P (GLSolvability.psi w (F (H.jet hU j u) v) z)) y‖ ≤
          (A * ∏ i, ‖u i‖) * ‖y‖^(s-(k:ℝ)) * (1+Real.log ‖y‖)^L) :
      IsSymbol m (M*W*D*A) s U S (fun v y ↦ P (GLSolvability.psi w (F H v) y)) := by
    let G (J : SourceFamily (X := X) U R) (v : X) (y : ℝ²) :=
      P (GLSolvability.psi w (F J v) y)
    have hG (J : SourceFamily (X := X) U R) : ContDiffOn ℝ ∞ (uncurry (G J)) (U ×ˢ S) :=
      P.contDiff.comp_contDiffOn (psi_family_smooth hw hSN ((hF J).mono (prod_mono_right (subset_univ _))))
    have hd (J : SourceFamily (X := X) U R) (a v : X) (hv : v ∈ U) (y : ℝ²) (_ : y ∈ S) :
        G (J.derivative hU a) v y = paramOp U a (G J) v y := by
      have hh := (smooth_section_right (hF J) (mem_univ y)).differentiableOn (by simp) v hv
      simp only [G,← phaseLinear_eq]
      rw [param_linear hU hv y hh, hder J a v hv y]
    have hJ (j k : ℕ) (hjk : j+k ≤ m) (v : X) (hv : v ∈ U) (y : ℝ²) (hy : y ∈ S) :
        ‖iteratedFDerivWithin ℝ j (fun z ↦ iteratedFDeriv ℝ k (G H z) y) U v‖ ≤
          (W*D*A)*(1+‖y‖)^(s-(k:ℝ)) := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ ?_
      rw [iterated_family_eval hU hS G hG hd H hv hy j k u]
      have h := hOrd' j (by omega) u v hv k (by omega) y hy.1.le
      have hExp : -(s-(k:ℝ)) ≤ (m:ℝ)-s := by
        have hk : (k:ℝ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
        linarith
      have hr := (from_radial hy.1.le hExp).trans
        (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg (by positivity) _))
      have hlog : (1+Real.log ‖y‖)^L ≤ D :=
        pow_le_pow_left₀ (by linarith [Real.log_nonneg hy.1.le])
          (add_le_add_right (Real.log_le_log (by linarith [hy.1]) hy.2.le) 1) _
      refine (h.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left hr (mul_nonneg hA (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)))
        hlog (pow_nonneg (by linarith [Real.log_nonneg hy.1.le]) _) (by positivity))).trans_eq ?_
      ring
    rw [show M*W*D*A = (2:ℝ)^m*(W*D*A) by dsimp [M]; ring]
    exact symbol_of_mixed_bounds hU hS (hG H) hJ
  have hα : IsSymbol m (M*W*D*A) p U S
      (fun v y ↦ (GLSolvability.psi w (F H v) y).re) := by
    simpa only [Complex.reCLM_apply] using hPart p Complex.reCLM ((le_max_left _ _).trans (le_max_right _ _))
      (fun j hj u v hv k hk y hy ↦ (hOrd j hj u v hv).phase k hk y hy)
  have hβ : IsSymbol m (M*W*D*A) q U S
      (fun v y ↦ (GLSolvability.psi w (F H v) y).im) := by
    simpa only [Complex.imCLM_apply] using hPart q Complex.imCLM ((le_max_right _ _).trans (le_max_right _ _))
      (fun j hj u v hv k hk y hy ↦ (hOrd j hj u v hv).amplitude k hk y hy)
  have hC : IsSymbol m (M*W*D*A) 0 U (ball 0 5) (F H) := by
    rw [show M*W*D*A = (2:ℝ)^m*(W*D*A) by dsimp [M]; ring]
    refine symbol_of_mixed_bounds hU isOpen_ball ((hF H).mono (prod_mono_right (subset_univ _)))
      (fun j k hjk v hv y hy ↦ ?_)
    refine (hcore j k hjk v hv y hy).trans ?_
    have hPow : scale y ^ k ≤ W :=
      ((pow_le_pow_left₀ (scale_pos y).le (by
        unfold scale
        linarith [mem_ball_zero_iff.mp hy]) k).trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) (by omega))).trans (le_max_left _ _)
    change D*A ≤ W*D*A * scale y ^ (0-(k:ℝ))
    rw [zero_sub,Real.rpow_neg (scale_pos y).le,Real.rpow_natCast,← div_eq_mul_inv,
      le_div_iff₀ (pow_pos (scale_pos y) _)]
    exact (mul_le_mul_of_nonneg_left hPow (mul_nonneg hD₀ hA)).trans_eq (by ring)
  exact ⟨hC,hα,hβ⟩

end FamilyInverse

open FamilyInverse

/-- A2, A3: I4 for families in the symbol classes. -/
theorem inverse_family {w : ℝ → ℝ} (hw : IsVortexProfile w) (p : ℕ) :
    ∃ 𝒦 : planarSource →ₗ[ℝ] (ℝ² → ℂ),
    (∀ h, (∀ y, GLSolvability.linearizedOp w (𝒦 h) y = (h : ℝ² → ℂ) y) ∧ 𝒦 h 0 = 0) ∧
    (∀ q : ℝ, q ≤ p → ∀ m : ℕ, ∃ (m' L : ℕ) (C : ℝ), ∀ {P : Type} [NormedAddCommGroup P]
      [NormedSpace ℝ P] {K : Set P} {R B : ℝ} {H : ℝ × P → planarSource},
      Convex ℝ K → UniqueDiffOn ℝ K → 20 ≤ R → 0 ≤ B →
      IsFieldSymbol w m' B (p - 2) q (univ ×ˢ K) (2 * R) (fun v ↦ (H v : ℝ² → ℂ)) →
      (∀ v ∈ (univ : Set ℝ) ×ˢ K, ∀ y, R ≤ ‖y‖ → (H v : ℝ² → ℂ) y = 0) →
      (1 ≤ p ∨ ∀ v ∈ (univ : Set ℝ) ×ˢ K, GLSolvability.SatisfiesOrthogonality w (H v)) →
      IsFieldSymbol w m (C * (1 + Real.log R) ^ L * B) p (max q (p - 2))
        (univ ×ˢ K) R (fun v ↦ 𝒦 (H v))) := by
  obtain ⟨𝒦,hSol,hOrd,_,hF⟩ := polynomial_inverse hw p
  refine ⟨𝒦,fun h ↦ ⟨(hSol h).2.1,(hSol h).2.2.1⟩,?_⟩
  intro q hq m
  obtain ⟨C₀,L,hC₀⟩ := hOrd q hq m
  let n := 4*m+20
  let A := max ((5:ℝ)^n) (max ((2:ℝ)^max ((p:ℝ)-2) 0) ((2:ℝ)^max q 0))
  let C₁ := max C₀ 0
  obtain ⟨C,hC⟩ := solved_symbol hw 𝒦 hF m p (max q ((p:ℝ)-2))
  refine ⟨m+n,L,C*(C₁*A),?_⟩
  intro P _ _ K R B H hKc hK hR hB hh hs ho
  let J : SourceFamily ((univ : Set ℝ) ×ˢ K) R :=
    ⟨H,SymbolCalculus.field_family_smooth hw hR hh hs,hs⟩
  have hU := (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)).prod hK
  have hUc := (convex_univ (𝕜 := ℝ) (E := ℝ)).prod hKc
  have hInput (j : ℕ) (hj : j ≤ m) (u : Fin j → ℝ × P) (v : ℝ × P)
      (hv : v ∈ (univ : Set ℝ) ×ˢ K) :
      HasOrder w m ((C₁*A*B) * ∏ i, ‖u i‖) p (max q ((p:ℝ)-2)) L
        (𝒦 ((J.jet hU j u).source v)) := by
    have h := source_jet_order hw J hU hR (show j+n ≤ m+n by omega) hB hh hv u
    have ho' : 1 ≤ p ∨ GLSolvability.SatisfiesOrthogonality w ((J.jet hU j u).source v) :=
      ho.imp_right (fun hs' ↦ J.jet_orthogonal hw hUc hU hs' j u hv)
    refine (hC₀ _ (A*B*∏ i, ‖u i‖) h ho').mono le_rfl ?_
    have hA : 0 ≤ A*B*∏ i, ‖u i‖ := by dsimp [A]; positivity
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hA).trans_eq (by ring)
  have hResult := hC J hUc hU (by linarith : 1 ≤ R) (by dsimp [C₁,A]; positivity) hInput
  convert hResult using 1
  ring

end GPFilament
