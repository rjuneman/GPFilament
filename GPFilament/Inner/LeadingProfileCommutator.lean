/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.LeadingProfileTailFieldOrder
import all GPFilament.Planar.CoreEstimate

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped Real ContDiff InnerProductSpace Laplacian Topology Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace LeadingProfile

def commutator (w : ℝ → ℝ) (R : ℝ) (τ : ℝ² → ℂ) (y : ℝ²) : ℂ :=
  -(GLSolvability.linearizedOp w (fun x ↦ (matchingCutoff R x : ℂ)*τ x) y -
    (matchingCutoff R y : ℂ) * GLSolvability.linearizedOp w τ y)

theorem commutator_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) (R : ℝ) {τ : ℝ² → ℂ}
    (hτ : ContDiff ℝ ∞ τ) : ContDiff ℝ ∞ (commutator w R τ) :=
  ((op_smooth hw ((Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)).mul hτ)).sub
    ((Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)).mul (op_smooth hw hτ))).neg

theorem commutator_formula {w : ℝ → ℝ} (R : ℝ) {τ : ℝ² → ℂ}
    (hτ : ContDiff ℝ ∞ τ) (y : ℝ²) :
    let χ (x : ℝ²) := (matchingCutoff R x : ℂ)
    let e := EuclideanSpace.basisFun (Fin 2) ℝ
    commutator w R τ y = -(Δ χ y * τ y + 2 * ∑ i, fderiv ℝ χ y (e i) * fderiv ℝ τ y (e i)) := by
  dsimp only
  have hc : ContDiff ℝ ∞ (fun x ↦ (matchingCutoff R x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)
  have he (z u : ℂ) (c : ℝ) : ⟪z, (c:ℂ)*u⟫_ℝ = c*⟪z,u⟫_ℝ := by
    rw [← Complex.real_smul,real_inner_smul_right]
  simp only [commutator, GLSolvability.linearizedOp,he,Complex.ofReal_mul,
    laplacian_mul (hc.contDiffAt.of_le (by simp)) (hτ.contDiffAt.of_le (by simp))
      (EuclideanSpace.basisFun (Fin 2) ℝ)]
  ring

theorem commutator_zero_near {w : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (τ : ℝ² → ℂ) {y : ℝ²}
    (hy : ‖y‖ < 7/8*R ∨ 15/16*R < ‖y‖) : commutator w R τ =ᶠ[𝓝 y] 0 := by
  rcases hy with hy|hy
  · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    have H : (fun x ↦ (matchingCutoff R x : ℂ)*τ x) =ᶠ[𝓝 z] τ := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with x hx
      simp [Matching.cutoff_one hR hx.le]
    simp [commutator,op_congr H,Matching.cutoff_one hR hz.le]
  · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    have H : (fun x ↦ (matchingCutoff R x : ℂ)*τ x) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with x hx
      simp [Matching.cutoff_zero hR hx.le]
    have H' : GLSolvability.linearizedOp w (fun x ↦ (matchingCutoff R x : ℂ)*τ x) z =
        GLSolvability.linearizedOp w (fun _ ↦ 0) z := op_congr H
    rw [commutator,H',Matching.cutoff_zero hR hz.le]
    simp [GLSolvability.linearizedOp,laplacian_const]

theorem directional_jets {f : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) (a : ℝ²) (j : ℕ) (x : ℝ²) :
    ‖iteratedFDeriv ℝ j (fun y ↦ fderiv ℝ f y a) x‖ ≤ ‖a‖ * ‖iteratedFDeriv ℝ (j+1) f x‖ := by
  have H := norm_iteratedFDeriv_clm_apply_const (c := a) (n := j)
    (((hf.fderiv_right (by simp)).contDiffAt (x := x)).of_le (show (j:ℕ∞ω) ≤ ∞ by simp)) le_rfl
  simpa only [norm_iteratedFDeriv_fderiv] using H

theorem laplacian_jets {f : ℝ² → ℂ} (hf : ContDiff ℝ ∞ f) (j : ℕ) (x : ℝ²) :
    ‖iteratedFDeriv ℝ j (Δ f) x‖ ≤ 2 * ‖iteratedFDeriv ℝ (j+2) f x‖ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let u (i : Fin 2) (y : ℝ²) := fderiv ℝ (fun z ↦ fderiv ℝ f z (e i)) y (e i)
  have hp (i : Fin 2) : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ f z (e i)) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hU (i : Fin 2) : ContDiff ℝ ∞ (u i) :=
    ((hp i).fderiv_right (by simp)).clm_apply contDiff_const
  have he : Δ f = u 0 + u 1 := by
    funext y
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
    dsimp only
    rw [Fin.sum_univ_two]
    have H (i : Fin 2) : iteratedFDeriv ℝ 2 f y ![e i,e i] = u i y := by
      rw [iteratedFDeriv_two_apply]
      have hh := (ContinuousLinearMap.apply ℝ ℂ (e i)).hasFDerivAt.comp y
        (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt)
      exact congrArg (fun L : ℝ² →L[ℝ] ℂ ↦ L (e i)) hh.fderiv |>.symm
    rw [H,H]
    rfl
  have hj (i : Fin 2) : ‖iteratedFDeriv ℝ j (u i) x‖ ≤ ‖iteratedFDeriv ℝ (j+2) f x‖ := by
    refine (directional_jets (hp i) (e i) j x).trans ?_
    have H := directional_jets hf (e i) (j+1) x
    simpa [e, OrthonormalBasis.norm_eq_one] using H
  rw [he,iteratedFDeriv_add_apply ((hU 0).contDiffAt.of_le (by simp)) ((hU 1).contDiffAt.of_le (by simp))]
  exact (norm_add_le ..).trans ((add_le_add (hj 0) (hj 1)).trans_eq (by ring))

theorem cutoff_jets_complex (n : ℕ) :
    ∃ B ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ j ≤ n, ∀ y : ℝ²,
      ‖iteratedFDeriv ℝ j (fun x ↦ (matchingCutoff R x : ℂ)) y‖ ≤ B * (R⁻¹)^j := by
  obtain ⟨B,hB,h⟩ := Matching.cutoff_jets n
  refine ⟨B,hB,fun {R} hR j hj y ↦ ?_⟩
  have H := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (f := matchingCutoff R) (x := y)
    ((Matching.cutoff_smooth R).contDiffAt.of_le (by simp : (j:ℕ∞ω) ≤ ∞)) le_rfl
  exact H.trans ((mul_le_mul_of_nonneg_right Complex.ofRealCLM_norm.le (norm_nonneg _)).trans
    ((one_mul _).trans_le (h hR j hj y)))

theorem commutator_cartesian_order {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (k : ℝ²) :
    ∃ C ≥ 0, ∀ R ≥ 8, ∀ j ≤ n, ∀ y : ℝ², 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ j (commutator w R (tailField w k)) y‖ ≤
        C * ‖y‖^(-3-j:ℝ) * (1+Real.log R)^4 := by
  obtain ⟨A,hA,hA'⟩ := cartesian_tailField_jets hw (n+2) k
  obtain ⟨B,hB,hB'⟩ := cutoff_jets_complex (n+2)
  let C := 6*(2:ℝ)^n*B*A
  refine ⟨C,by positivity,fun R hR j hj y hy ↦ ?_⟩
  have hR₀ : 0 < R := by linarith
  let r := ‖y‖
  let l := (1+Real.log R)^4
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hr : 0 < r := zero_lt_one.trans_le hy
  let τ := tailField w k
  let χ (z : ℝ²) := (matchingCutoff R z : ℂ)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hτ : ContDiff ℝ ∞ τ := tailField_smooth hw k
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp (Matching.cutoff_smooth R)
  by_cases hYr : r ≤ R
  · have hJ (i : ℕ) (hi : i ≤ n+2) : ‖iteratedFDeriv ℝ i χ y‖ ≤ B*r^(0-i:ℝ) := by
      rw [zero_sub,Real.rpow_neg hr.le,Real.rpow_natCast,← inv_pow]
      exact (hB' hR₀ i hi y).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hYr) _) hB)
    have hT (i : ℕ) (hi : i ≤ n+2) : ‖iteratedFDeriv ℝ i τ y‖ ≤ (A*l)*r^(-1-i:ℝ) := by
      refine (hA' i hi y hy).trans ?_
      calc
        _ ≤ A*r^(-1-i:ℝ)*l := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [Real.log_nonneg hy]) (by linarith [Real.log_le_log hr hYr]) _) (by positivity)
        _ = _ := by ring
    let P (z : ℝ²) := Δ χ z * τ z
    let Q (i : Fin 2) (z : ℝ²) := fderiv ℝ χ z (e i) * fderiv ℝ τ z (e i)
    have hps : ContDiff ℝ ∞ P := (lap_smooth hχ).mul hτ
    have hQ (i : Fin 2) : ContDiff ℝ ∞ (Q i) :=
      ((hχ.fderiv_right (by simp)).clm_apply contDiff_const).mul
        ((hτ.fderiv_right (by simp)).clm_apply contDiff_const)
    let M := (2:ℝ)^n*B*A*r^(-3-j:ℝ)*l
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hp : ‖iteratedFDeriv ℝ j P y‖ ≤ 2*M := by
      have hD (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i (Δ χ) y‖ ≤ (2*B)*r^(-2-i:ℝ) := by
        exact (laplacian_jets hχ i y).trans ((mul_le_mul_of_nonneg_left (hJ (i+2) (by omega)) (by norm_num)).trans_eq
          (by rw [show (0:ℝ)-((i+2:ℕ):ℝ) = -2-i by push_cast; ring]; ring))
      refine (Matching.product_jet (n := j) isOpen_univ (lap_smooth hχ).contDiffOn hτ.contDiffOn
        (mem_univ y) hr (by positivity) (by positivity) hD (fun i hi ↦ hT i (by omega))).trans ?_
      rw [show (-2:ℝ)+(-1)-j = -3-j by ring]
      have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
      dsimp [M]
      calc
        _ ≤ (2:ℝ)^n*(2*B)*(A*l)*r^(-3-j:ℝ) := by gcongr
        _ = _ := by ring
    have hq (q : Fin 2) : ‖iteratedFDeriv ℝ j (Q q) y‖ ≤ M := by
      have he : ‖e q‖ = 1 := OrthonormalBasis.norm_eq_one e q
      have h₁ (i : ℕ) (hi : i ≤ j) :
          ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ χ x (e q)) y‖ ≤ B*r^(-1-i:ℝ) := by
        refine (directional_jets hχ _ i y).trans ?_
        rw [he,one_mul,show (-1:ℝ)-i = 0-((i+1:ℕ):ℝ) by push_cast; ring]
        exact hJ _ (by omega)
      have h₂ (i : ℕ) (hi : i ≤ j) :
          ‖iteratedFDeriv ℝ i (fun x ↦ fderiv ℝ τ x (e q)) y‖ ≤ (A*l)*r^(-2-i:ℝ) := by
        refine (directional_jets hτ _ i y).trans ?_
        rw [he,one_mul,show (-2:ℝ)-i = -1-((i+1:ℕ):ℝ) by push_cast; ring]
        exact hT _ (by omega)
      refine (Matching.product_jet (n := j) isOpen_univ
        ((hχ.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn
        ((hτ.fderiv_right (by simp)).clm_apply contDiff_const).contDiffOn
        (mem_univ y) hr hB (by positivity) h₁ h₂).trans ?_
      rw [show (-1:ℝ)+(-2)-j = -3-j by ring]
      have hpow : (2:ℝ)^j ≤ 2^n := pow_le_pow_right₀ (by norm_num) hj
      dsimp [M]
      calc
        _ ≤ (2:ℝ)^n*B*(A*l)*r^(-3-j:ℝ) := by gcongr
        _ = _ := by ring
    have he : commutator w R τ = -(P + (2:ℝ) • (Q 0 + Q 1)) := by
      funext x
      rw [commutator_formula R hτ x]
      simp only [Fin.sum_univ_two,Pi.neg_apply,Pi.add_apply,Pi.smul_apply,Complex.real_smul,P,Q,χ,e,Complex.ofReal_ofNat]
    rw [he,iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
    have hQS : ContDiff ℝ ∞ (Q 0 + Q 1) := (hQ 0).add (hQ 1)
    have hQSm : ContDiff ℝ ∞ ((2:ℝ) • (Q 0 + Q 1)) := hQS.const_smul (2:ℝ)
    rw [iteratedFDeriv_add_apply (hps.contDiffAt.of_le (by simp)) (hQSm.contDiffAt.of_le (by simp)),
      iteratedFDeriv_const_smul_apply (hQS.contDiffAt.of_le (by simp)),iteratedFDeriv_add_apply
        ((hQ 0).contDiffAt.of_le (by simp)) ((hQ 1).contDiffAt.of_le (by simp))]
    refine (norm_add_le ..).trans ((add_le_add hp (show ‖(2:ℝ) • (_ + _)‖ ≤ 2*(M+M) by
      rw [norm_smul,show ‖(2:ℝ)‖ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add (hq 0) (hq 1))) (by norm_num))).trans_eq ?_)
    change _ = C*r^(-3-j:ℝ)*l
    dsimp [M,C]
    ring
  · have he := commutator_zero_near (w := w) hR₀ τ (y := y) (Or.inr (by linarith [lt_of_not_ge hYr]))
    rw [(he.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity

end LeadingProfile
end GPFilament
