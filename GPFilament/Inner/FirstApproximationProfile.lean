/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationCarrier
public import GPFilament.Inner.FirstApproximationExpansion
public import GPFilament.Wave.Cancellation

/-! # The expansion and exact centre of the first corrected field -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FirstApproximation

open PhaseKernel ProfileUpdate LeadingProfile StageResidual InnerField SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem centre_of_carrier {w : ℝ → ℝ} (hw : IsVortexProfile w) {ε R R₁ L T ϱ : ℝ}
    (hR : 0 < R) (hR₁ : 8 ≤ R₁)
    {γ e₁ e₂ : ℝ → ℝ → ℝ³} {lam : ℝ → ℝ} {κ : Family ℝ} {u : ℝ³ → ℝ → ℂ}
    (hu : IsCarrier w L ε T R ϱ γ e₁ e₂ κ
      (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)) u) :
    ∀ t ∈ Icc 0 T, ∀ s, u (γ s t) t = 0 := by
  intro t ht s
  have H := hu.inner s t ht 0 (mem_ball_self hR)
  have hΞ : cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,t) 0 = 0 := by
    unfold cutProfile innerCorrection
    rw [(firstCorrection_equation hw hR₁).2.1, mul_zero,mul_zero]
  have hV : GLSolvability.vortex w (0 : ℝ²) = 0 := by
    simp [GLSolvability.vortex]
  simpa [tubePoint,innerFactor,hΞ,hV] using H

set_option maxHeartbeats 1300000 in
theorem expansion_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ C ≥ 1, ∀ {L ε R T ϱ G : ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
      {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} {Ξ : Family ℝ}
      {u : ℝ³ → ℝ → ℂ} {a b : ℝ³ → ℝ → ℝ},
      0 < T → 0 < ε → ε ≤ 1 → 5 ≤ R → R₀ ≤ 7/16*R → 1 ≤ G → ε*(C*G) ≤ 1 →
      IsCarrier w L ε T R ϱ γ e₁ e₂ (innerExponent w ε R Φ β) Ξ u →
      IsSymbol n (ε*G) 1 (univ ×ˢ Icc 0 T) (ball 0 R) (cutPhase ε Φ β) →
      IsFieldSymbol w n (ε*G) 0 (-1) (univ ×ˢ Icc 0 T) R Ξ →
      (∀ x t, t ∈ Icc 0 T → ‖Complex.I * (a x t : ℂ) - b x t‖ ≤ ε^2*G) →
      let S := (univ ×ˢ Icc 0 T) ×ˢ ball (0:ℝ²) R₀
      let F := firstCoefficient w ε Φ β Ξ
      let V := outerCorrection u a b
      JetBound n S (uncurry F) (C*G^2) ∧
        ∀ v ∈ univ ×ˢ Icc 0 T, ∀ y ∈ ball (0:ℝ²) R₀,
          ‖V (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2 -
            Complex.exp (Complex.I * β v.1 v.2) * (GLSolvability.vortex w y + ε*F v y)‖ ≤ ε^2*(C*G^2) := by
  obtain ⟨A,hA,hCoeff⟩ := first_coefficient_jet hw n
  obtain ⟨B,hB,hΞ⟩ := complex_field_symbol (P := ℝ) hw n
  obtain ⟨D,hD,hParts⟩ := correction_parts_symbol (P := ℝ) hw n
  let U := 1+R₀+D*B
  have hU : 0 ≤ U := by dsimp [U]; positivity
  let C := 2*U+1+A*(2+R₀)+20*(U^2+1)
  have hC : 1 ≤ C := by dsimp [C]; nlinarith [show 0 ≤ A*(2+R₀) by positivity]
  refine ⟨C,hC,?_⟩
  intro L ε R T ϱ G γ e₁ e₂ Φ β Ξ u a b hT hε hε₁ hR hR₁ hG hGate hu hφ hErr hZ S F V
  have hG₀ : 0 ≤ G := by linarith
  have hk := uniqueDiffOn_Icc hT
  have hRR : R₀ ≤ R := by linarith
  have hεG : 0 ≤ ε*G := by positivity
  have hXi := hΞ hk hR hεG hErr
  obtain ⟨hcut,hlog⟩ := hParts hk hR (show 0 ≤ B*(ε*G) by positivity) hXi
  have hJ := hCoeff hT hε hR hR₀ hRR hG₀ hG₀ hφ hErr
  have hCG : A*(G+(1+R₀)*G) ≤ C*G^2 := by
    have hC' : A*(2+R₀) ≤ C := by dsimp [C]; nlinarith [sq_nonneg U]
    calc
      _ = (A*(2+R₀))*G := by ring
      _ ≤ C*G := mul_le_mul_of_nonneg_right hC' hG₀
      _ ≤ _ := by gcongr; simpa only [pow_one] using pow_le_pow_right₀ hG (by decide : 1 ≤ 2)
  refine ⟨hJ.mono hCG,?_⟩
  intro v hv y hy
  have hyR : y ∈ ball (0:ℝ²) R := ball_subset_ball hRR hy
  have hy₀ := mem_ball_zero_iff.mp hy
  let Y := tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)
  let W := GLSolvability.vortex w y
  let P := Complex.I * (cutPhase ε Φ β v y : ℂ)
  let Q := logPart w (Ξ v) y
  let X := (coreCut y : ℂ)*Ξ v y
  let Z := Complex.I * (a Y v.2 : ℂ) - b Y v.2
  have hPc : ‖P‖ ≤ ε*(U*G) := by
    have H := symbol_bound hφ hv hyR (by omega : 0 ≤ n)
    rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,SymbolCalculus.rescale_zero] at H
    change ‖cutPhase ε Φ β v y‖ ≤ _ at H
    rw [show ‖P‖ = ‖cutPhase ε Φ β v y‖ by simp [P]]
    refine H.trans ?_
    rw [scale,Real.rpow_one]
    dsimp [U]
    nlinarith [mul_nonneg hD hB,mul_nonneg hεG hR₀, mul_le_mul_of_nonneg_left hy₀.le hεG]
  have hQc : ‖Q‖ ≤ ε*(U*G) := by
    have H := symbol_bound hlog hv hyR (by omega : 0 ≤ n)
    rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,SymbolCalculus.rescale_zero,Real.rpow_zero,mul_one] at H
    refine H.trans ?_
    show _ ≤ ε*((1+R₀+D*B)*G)
    nlinarith [mul_nonneg hεG hR₀]
  have hXc : ‖X‖ ≤ ε*(U*G) := by
    have H := symbol_bound hcut hv hyR (by omega : 0 ≤ n)
    rw [norm_iteratedFDerivWithin_zero,Function.comp_apply,SymbolCalculus.rescale_zero,Real.rpow_zero,mul_one] at H
    refine H.trans ?_
    show _ ≤ ε*((1+R₀+D*B)*G)
    nlinarith [mul_nonneg hεG hR₀]
  have hGates : 2*(ε*(U*G))+ε^2*G ≤ 1 := by
    refine le_trans ?_ hGate
    have hCG' : (2*U+1) ≤ C := by dsimp [C]; nlinarith [show 0 ≤ A*(2+R₀) by positivity]
    have hE := mul_le_mul_of_nonneg_left hε₁ hε.le
    have hC' := mul_le_mul_of_nonneg_right hCG' (mul_nonneg hε.le hG₀)
    rw [pow_two]
    nlinarith [mul_le_mul_of_nonneg_right hE hG₀]
  have hW : ‖W‖ ≤ 1 := vortex_norm_le_one hw y
  have hTaylor := inner_value_expansion hW hPc hQc hXc (hZ Y v.2 hv.2)
    (by positivity) (by positivity) hGates
  have hmatch : matchingCutoff (R/2) y = 1 :=
    Matching.cutoff_one (by linarith) (by linarith)
  have hInner := hu.inner v.1 v.2 hv.2 y hyR
  change u Y v.2 = _ at hInner
  have he : V Y v.2 = Complex.exp (Complex.I * β v.1 v.2) * ((W+X)*Complex.exp (P+Q+Z)) := by
    change u Y v.2 * Complex.exp Z = _
    rw [hInner]
    unfold innerExponent innerFactor
    rw [hmatch]
    simp only [sub_self,zero_mul,Complex.ofReal_zero,sub_zero,Complex.ofReal_add]
    change Complex.exp (Complex.I * ((β v.1 v.2 : ℂ) + (cutPhase ε Φ β v y : ℂ))) *
      ((W+X)*Complex.exp Q) * Complex.exp Z = _
    rw [mul_add,Complex.exp_add, Complex.exp_add (P+Q), Complex.exp_add P]
    ring
  have hF : ε*(F v y) = W*(P+Q)+X := by
    change (ε:ℂ)*((ε⁻¹:ℝ) • (Ξ v y+Complex.I*W*(cutPhase ε Φ β v y : ℂ))) = _
    rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ hε.ne',Complex.ofReal_one,one_mul]
    have H := correction_parts_add w (Ξ v) y hw
    change W*Q+X = Ξ v y at H
    rw [← H]
    dsimp [P]
    ring
  change ‖V Y v.2 - Complex.exp (Complex.I * β v.1 v.2)*(W+ε*(F v y))‖ ≤ _
  rw [he,hF,← mul_sub,norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul]
  refine hTaylor.trans ?_
  have hGG : G ≤ G^2 := by rw [pow_two]; exact le_mul_of_one_le_right hG₀ hG
  have hC' : 20*(U^2+1) ≤ C := by dsimp [C]; nlinarith [show 0 ≤ A*(2+R₀) by positivity]
  calc
    _ ≤ 20*((ε*(U*G))^2+ε^2*G^2) := by gcongr
    _ = ε^2*((20*(U^2+1))*G^2) := by ring
    _ ≤ _ := by gcongr

end GPFilament.FirstApproximation
