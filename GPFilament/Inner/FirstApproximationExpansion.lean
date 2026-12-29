/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldGlobalSymbols
public import GPFilament.Approximation.StageResidualSymbols
import GPFilament.Approximation.InnerFieldBackground

/-! # The first coefficient in the inner expansion -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel ProfileUpdate InnerField LeadingProfile SymbolCalculus StageResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def cutPhase (ε : ℝ) (Φ : ℝ → ℝ → ℝ² → ℝ) (β : ℝ → ℝ → ℝ) (v : ℝ × ℝ) (y : ℝ²) : ℝ :=
  phaseCutoff y * (Φ v.1 v.2 (ε • y) - β v.1 v.2)

def firstCoefficient (w : ℝ → ℝ) (ε : ℝ) (Φ : ℝ → ℝ → ℝ² → ℝ) (β : ℝ → ℝ → ℝ)
    (Ξ : Family ℝ) : Family ℝ :=
  fun v y ↦ ε⁻¹ • (Ξ v y + Complex.I * GLSolvability.vortex w y * cutPhase ε Φ β v y)

theorem first_coefficient_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε T R R₀ D E : ℝ} {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} {Ξ : Family ℝ},
      0 < T → 0 < ε → 5 ≤ R → 0 ≤ R₀ → R₀ ≤ R → 0 ≤ D → 0 ≤ E →
      IsSymbol n (ε*D) 1 (univ ×ˢ Icc 0 T) (ball 0 R) (cutPhase ε Φ β) →
      IsFieldSymbol w n (ε*E) 0 (-1) (univ ×ˢ Icc 0 T) R Ξ →
      JetBound n ((univ ×ˢ Icc 0 T) ×ˢ ball 0 R₀) (uncurry (firstCoefficient w ε Φ β Ξ))
        (C*(E+(1+R₀)*D)) := by
  obtain ⟨A,hA,hΞ⟩ := complex_field_symbol (P := ℝ) hw n
  obtain ⟨W,hW,hV⟩ := vortex_family_symbol (P := ℝ) hw n
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let P := ContinuousLinearMap.mul ℝ ℂ
  let C := A + ‖P‖*(2:ℝ)^n*W*‖L‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro ε T R R₀ D E Φ β Ξ hT hε hR hR₀ hRR hD hE hPhase hErr
  let K := Icc 0 T
  let S := ((univ : Set ℝ) ×ˢ K) ×ˢ ball (0:ℝ²) R₀
  have hK := uniqueDiffOn_Icc hT
  have hU : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K) := uniqueDiffOn_univ.prod hK
  have hS : UniqueDiffOn ℝ S := hU.prod isOpen_ball.uniqueDiffOn
  have hsub := ball_subset_ball (x := (0:ℝ²)) hRR
  have hΞ' := symbol_jet le_rfl (show 0 ≤ A*(ε*E) by positivity) hU isOpen_ball
    (restrict_normal (hΞ hK hR (by positivity) hErr) isOpen_ball hsub)
  have hW' := symbol_jet le_rfl hW hU isOpen_ball (hV (R := R₀) hK)
  have hPhase' := (restrict_normal hPhase isOpen_ball hsub).weaken (p' := 0)
    (show 0 ≤ ε*D by positivity) hR₀ (Subset.rfl : ball (0:ℝ²) R₀ ⊆ ball 0 R₀)
  have hPhase₀ : IsSymbol n ((ε*D)*(1+R₀)) 0 (univ ×ˢ K) (ball 0 R₀) (cutPhase ε Φ β) := by
    simpa only [sub_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one] using hPhase'
  have hφ := (symbol_jet le_rfl (by positivity) hU isOpen_ball hPhase₀).clm L hS
  have hF := hΞ'.add (hW'.bilinear P hφ hS) hS
  have he : uncurry (firstCoefficient w ε Φ β Ξ) =
      ε⁻¹ • (fun p ↦ uncurry Ξ p + P (uncurry (vortexFamily w) p) ((L ∘ uncurry (cutPhase ε Φ β)) p)) := by
    funext p
    change ε⁻¹ • (Ξ p.1 p.2 + Complex.I * GLSolvability.vortex w p.2 * (cutPhase ε Φ β p.1 p.2 : ℂ)) =
      ε⁻¹ • (Ξ p.1 p.2 + GLSolvability.vortex w p.2 * (Complex.I * (cutPhase ε Φ β p.1 p.2 : ℂ)))
    congr 2
    ring
  rw [he]
  refine ⟨by positivity, hF.smooth.const_smul ε⁻¹,?_⟩
  intro k hk p hp
  rw [iteratedFDerivWithin_const_smul_apply ((hF.smooth p hp).of_le (by simp)) hS hp,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  calc
    _ ≤ ε⁻¹ * (A*(ε*E) + ‖P‖*(2:ℝ)^n*W*(‖L‖*((ε*D)*(1+R₀)))) :=
      mul_le_mul_of_nonneg_left (hF.bound k hk p hp) (inv_nonneg.mpr hε.le)
    _ = A*E + (‖P‖*(2:ℝ)^n*W*‖L‖)*((1+R₀)*D) := by field_simp
    _ ≤ _ := by
      dsimp [C]
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))

theorem correction_parts_add (w : ℝ → ℝ) (Ξ : ℝ² → ℂ) (y : ℝ²)
    (hw : IsVortexProfile w) :
    GLSolvability.vortex w y * logPart w Ξ y + (coreCut y : ℂ)*Ξ y = Ξ y := by
  by_cases hy : y = 0
  · subst y
    have hc : coreCut (0:ℝ²) = 1 := by
      unfold coreCut
      apply Real.smoothTransition.one_of_one_le
      norm_num
    simp [hc,logPart]
  · have hW := hw.toGL.vortex_ne_zero hy
    unfold logPart
    push_cast
    field_simp
    ring

theorem inner_value_expansion {W P Q X Z : ℂ} {A B : ℝ}
    (hW : ‖W‖ ≤ 1) (hP : ‖P‖ ≤ A) (hQ : ‖Q‖ ≤ A) (hX : ‖X‖ ≤ A)
    (hZ : ‖Z‖ ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B) (hgate : 2*A+B ≤ 1) :
    ‖(W+X)*Complex.exp (P+Q+Z) - (W+(W*(P+Q)+X))‖ ≤ 20*(A^2+B) := by
  let a := P+Q+Z
  let R := Complex.exp a - 1 - a
  have ha : ‖a‖ ≤ 2*A+B :=
    (norm_add_le (P+Q) Z).trans (by linarith [(norm_add_le P Q).trans (add_le_add hP hQ)])
  have hR : ‖R‖ ≤ (2*A+B)^2 :=
    (Complex.norm_exp_sub_one_sub_id_le (ha.trans hgate)).trans (pow_le_pow_left₀ (norm_nonneg _) ha 2)
  have hB₁ : B ≤ 1 := by linarith
  have hA₁ : A ≤ 1 := by linarith
  have hB₂ : B^2 ≤ B := by nlinarith [mul_nonneg hB (sub_nonneg.mpr hB₁)]
  have hAB : A*B ≤ B := mul_le_of_le_one_left hB hA₁
  rw [show (W+X)*Complex.exp (P+Q+Z) - (W+(W*(P+Q)+X)) =
    W*Z+X*a+(W+X)*R by dsimp [R,a]; ring]
  have hWZ : ‖W*Z‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_mul hW hZ (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hXa : ‖X*a‖ ≤ A*(2*A+B) := by
    rw [norm_mul]
    exact mul_le_mul hX ha (norm_nonneg _) hA
  have hWX : ‖(W+X)*R‖ ≤ (1+A)*(2*A+B)^2 := by
    rw [norm_mul]
    exact mul_le_mul ((norm_add_le W X).trans (add_le_add hW hX)) hR (norm_nonneg _) (by positivity)
  have H : (1+A)*(2*A+B)^2 ≤ 2*(2*A+B)^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  calc
    _ ≤ B + A*(2*A+B) + (1+A)*(2*A+B)^2 :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hWZ hXa)) hWX)
    _ ≤ _ := by nlinarith only [H,hB₂,hAB,hA,hB,sq_nonneg A]

end GPFilament.FirstApproximation
