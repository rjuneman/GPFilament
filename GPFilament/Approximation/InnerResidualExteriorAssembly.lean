/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualExteriorSplit
public import GPFilament.Approximation.InnerResidualCommutator
public import GPFilament.Approximation.InnerResidualCoreBounds

/-! # The exterior residual after subtracting the curve defect -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.InnerField

open LeadingProfile ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem corrected_exterior_split {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) {ε a T L m R R₁ ρ₀ : ℝ} {M : ℕ → ℝ} {n : ℕ}
    {K : Set P} {lam : ℝ × P → ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ} {𝒯 : TubeCoefficients (ℝ × P)}
    (hL : 0 < L) (hm : 0 < m) (ha : 0 < a) (hT : 0 < T) (hε : 0 < ε)
    (hR : 20 ≤ R) (hRR₁ : R ≤ R₁) (hρ : ε*R ≤ ρ₀)
    (hTube : IsTubeFamily L n M m (Icc 0 T ×ˢ K) lam γ e₁ e₂)
    (hΦ : IsRelativePhase L ρ₀ (Icc 0 T ×ˢ K) γ e₁ e₂ Φ β)
    (hκ : Smooth (Icc 0 T ×ˢ K) (ball 0 R) (uncutExponent ε Φ β))
    (h𝒯 : IsCurveOperator ε a R T K γ e₁ e₂ 𝒯)
    (s : ℝ) {v : ℝ × P} (hv : v ∈ Icc 0 T ×ˢ K) {y : ℝ²} (hy : 2 < ‖y‖) (hRy : ‖y‖ < R)
    (hh : 0 < tubeFactor (lam v) (γ · v) (e₁ · v) (e₂ · v) s (ε • y))
    (hx : ∀ i, tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y) ≠ γ i v) :
    let S := Icc 0 T ×ˢ K
    let κ := innerExponent w ε R Φ β
    let κ₀ := uncutExponent ε Φ β
    let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
    let X := fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) S v (1,0)
    let c := (γ · v)
    let n₁ := (e₁ · v)
    let n₂ := (e₂ · v)
    let z := ε • y
    let p := tubePoint c n₁ n₂ s z
    let k := frameCurvature lam γ e₁ e₂ (s,v)
    let b := frameDrift L ε lam γ e₁ e₂ (s,v)
    let H := tubeFactor (lam v) c n₁ n₂ s z
    let B := loopBiotSavart L c p
    let q := ⟪B,(lam v)⁻¹ • deriv c s⟫_ℝ
    let g := normalComponents n₁ n₂ s B - polarField z
    let E := (2:ℝ) • normalComponents n₁ n₂ s
      (B - biotSavartMain L (lam v) c n₁ n₂ s z)
    let χ := matchingCutoff (R/2)
    let F (z : ℝ²) := (ε : ℂ)*firstCorrection hw R₁ k b z
    let J := curveDefect w L (lam v) ε R₁ c n₁ n₂ X s
    stageResidual w 𝒯 S κ Ξ (s,v) y - Complex.I * ε * fderiv ℝ (vortex w) y J =
      (stageResidual w 𝒯 S κ Ξ (s,v) y - stageResidual w 𝒯 S κ 0 (s,v) y -
        GLSolvability.linearizedOp w (Ξ (s,v)) y) +
      (stageResidual w 𝒯 S κ 0 (s,v) y-stageResidual w 𝒯 S κ₀ 0 (s,v) y) +
      (ε : ℂ) * (1-(χ y : ℂ)) * leadingSource w R₁ k b y +
      Complex.I * ε * fderiv ℝ (vortex w) y E + cutoffCommutator R F y -
      ((ε^2*(|Real.log ε| * relativeRate L c n₁ n₂ X s z + ‖g‖^2 + q^2) : ℝ) : ℂ) * vortex w y -
      ((ε*deriv w ‖y‖*(H⁻¹-1)*⟪k,y⟫_ℝ/‖y‖ : ℝ) : ℂ) * residualUnit y := by
  dsimp only
  have H := exterior_residual_eq hw hL hm ha hT hε hρ hTube hΦ hκ h𝒯 s hv hy hRy hh hx
  dsimp only at H
  have hC := exterior_leading_cancel hw hL hε (by linarith : 0 < R) (by linarith : 8 ≤ R₁) hRR₁
    (hTube.framed v hv) s (frameDrift L ε lam γ e₁ e₂ (s,v)) hy
    (X := fun s ↦ a⁻¹ • fderivWithin ℝ (γ s) (Icc 0 T ×ˢ K) v (1,0))
  dsimp only at hC
  unfold cutoffCommutator
  dsimp only
  change _ = _ at hC
  simp only [frameCurvature,frameDrift] at *
  have he : cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) (s,v) =
      fun z ↦ (matchingCutoff (R/2) z : ℂ) * ((ε : ℂ) * firstCorrection hw R₁
        (frameCurvature lam γ e₁ e₂ (s,v)) (frameDrift L ε lam γ e₁ e₂ (s,v)) z) := rfl
  rw [he]
  simp only [frameCurvature,frameDrift]
  linear_combination H + hC

theorem exterior_projection_add {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {w : ℝ → ℝ} {S : Set Q} {V : Set ℝ²} {n : ℕ} {A B p q : ℝ} {f g : Q → ℝ² → ℂ}
    (hS : UniqueDiffOn ℝ S) (hV : IsOpen V)
    (hf : IsSymbol n A p S V (fun v y ↦ (GLSolvability.psi w (f v) y).re) ∧
      IsSymbol n A q S V (fun v y ↦ (GLSolvability.psi w (f v) y).im))
    (hg : IsSymbol n B p S V (fun v y ↦ (GLSolvability.psi w (g v) y).re) ∧
      IsSymbol n B q S V (fun v y ↦ (GLSolvability.psi w (g v) y).im)) :
    IsSymbol n (A+B) p S V (fun v y ↦ (GLSolvability.psi w ((f+g) v) y).re) ∧
      IsSymbol n (A+B) q S V (fun v y ↦ (GLSolvability.psi w ((f+g) v) y).im) := by
  refine ⟨symbol_congr (hf.1.add hS hV hg.1) ?_,symbol_congr (hf.2.add hS hV hg.2) ?_⟩
  all_goals
    intro z hz
    simp only [uncurry,GLSolvability.psi,Pi.add_apply,add_div,Complex.add_re,Complex.add_im]

theorem exterior_projection_congr {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {w : ℝ → ℝ} {S : Set Q} {V : Set ℝ²} {n : ℕ} {A p q : ℝ} {f g : Q → ℝ² → ℂ}
    (he : EqOn (uncurry f) (uncurry g) (S ×ˢ V))
    (hf : IsSymbol n A p S V (fun v y ↦ (GLSolvability.psi w (f v) y).re) ∧
      IsSymbol n A q S V (fun v y ↦ (GLSolvability.psi w (f v) y).im)) :
    IsSymbol n A p S V (fun v y ↦ (GLSolvability.psi w (g v) y).re) ∧
      IsSymbol n A q S V (fun v y ↦ (GLSolvability.psi w (g v) y).im) := by
  refine ⟨symbol_congr hf.1 ?_,symbol_congr hf.2 ?_⟩
  all_goals
    intro z hz
    have H : f z.1 z.2 = g z.1 z.2 := he hz
    simp only [uncurry,GLSolvability.psi,H]

end GPFilament.InnerField
