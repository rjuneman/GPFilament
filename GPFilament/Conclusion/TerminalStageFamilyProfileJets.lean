/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.TerminalFieldJets
import GPFilament.Approximation.MotionFamilyModel
import GPFilament.Approximation.StageResidualSymbols
import GPFilament.Approximation.StageResidualExponent

/-! # Joint jets of the difference from the stationary vortex -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.TerminalStageFamily

open PhaseKernel ProfileUpdate SymbolCalculus
open TerminalField (exp_sub_one_jet)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Joint" => (ℝ × Q) × ℝ²

/-- A local jet bound for the difference between the centred profile and the stationary vortex. -/
theorem profile_difference {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ C ≥ 0, ∀ {R r H A D : ℝ} {K₀ : Set Q} {E : Joint → ℂ} {Ξ : (ℝ × Q) → ℝ² → ℂ},
      UniqueDiffOn ℝ K₀ → 5 ≤ R → r ≤ R → 0 ≤ H → H ≤ 1 → H ≤ A → A ≤ D → 1 ≤ D →
      let S : Set Joint := (univ ×ˢ K₀) ×ˢ ball 0 r
      JetBound n S E A → (∀ p ∈ S, |(E p).re| ≤ 1) →
      IsFieldSymbol w n H 0 (-1) (univ ×ˢ K₀) R Ξ →
      JetBound n S (fun p ↦ Complex.exp (E p)*innerFactor w (Ξ p.1) p.2 -
        GLSolvability.vortex w p.2) (C*D^n*A) := by
  obtain ⟨B,hB,hΞ⟩ := InnerField.complex_field_symbol (P := Q) hw n
  obtain ⟨J,hJ,hParts⟩ := InnerField.correction_parts_symbol (P := Q) hw n
  obtain ⟨V,hV,hVortex⟩ := InnerField.vortex_family_symbol (P := Q) hw n
  let K := J*B
  obtain ⟨P,hP,hDiff⟩ := exp_sub_one_jet (E := Joint) n (show 0 ≤ 1+K by dsimp [K]; positivity)
  obtain ⟨Cexp,hQ,hExp⟩ := StageResidual.exponent_jet (E := Joint) n (show 0 ≤ 1+K by dsimp [K]; positivity)
  let L := ContinuousLinearMap.mul ℝ ℂ
  let C := ‖L‖*(2:ℝ)^n*(1+K)^n*(P*(1+K)*V + Cexp*K)
  refine ⟨C,by dsimp [C,K]; positivity,?_⟩
  intro R r H A D K₀ E Ξ hT hR hr hH hH₁ hHA hAD hD S hE hRe hΞ'
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hUt : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ K₀) := uniqueDiffOn_univ.prod hT
  have hS := hUt.prod (isOpen_ball (x := (0:ℝ²)) (ε := r)).uniqueDiffOn
  have hU := hUt.prod (isOpen_ball (x := (0:ℝ²)) (ε := R)).uniqueDiffOn
  have hs : S ⊆ (univ ×ˢ K₀) ×ˢ ball 0 R := prod_mono_right (ball_subset_ball hr)
  have hξ := hΞ hT hR hH hΞ'
  obtain ⟨hCutS,hLogS⟩ := hParts hT hR (mul_nonneg hB hH) hξ
  have hCut := MotionFamily.jet_restrict
    (StageResidual.symbol_jet le_rfl (by positivity) hUt isOpen_ball hCutS) hS hU hs
  have hLog := MotionFamily.jet_restrict
    (StageResidual.symbol_jet le_rfl (by positivity) hUt isOpen_ball hLogS) hS hU hs
  have hW := StageResidual.symbol_jet le_rfl hV hUt isOpen_ball (hVortex (R := r) hT)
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
        ‖L‖*(2:ℝ)^n*(J*(B*H))*(Cexp*((1+K)*D)^n) ≤ C*D^n*A
    rw [mul_pow]
    dsimp [C,K]
    have h := mul_le_mul_of_nonneg_left hHA (show 0 ≤ J*B*(‖L‖*(2:ℝ)^n*(Cexp*((1+J*B)^n*D^n))) by positivity)
    nlinarith only [h]
  · intro x _
    symm
    change GLSolvability.vortex w x.2 * (Complex.exp (μ x)-1) +
      (coreCut x.2 : ℂ)*Ξ x.1 x.2 * Complex.exp (μ x) =
      Complex.exp (E x)*innerFactor w (Ξ x.1) x.2 - GLSolvability.vortex w x.2
    rw [innerFactor, show μ x = E x + logPart w (Ξ x.1) x.2 from rfl, Complex.exp_add]
    ring

end GPFilament.TerminalStageFamily

end
