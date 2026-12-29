/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerField
public import GPFilament.Inner.LeadingProfileMomentBound

/-! # Cancellation of the leading residual by the first correction -/

@[expose] public noncomputable section

open Set Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.InnerField

open LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} {w : ℝ → ℝ} {L ε R R₁ : ℝ}
variable {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}

theorem linearizedOp_congr_near {f g : ℝ² → ℂ} {y : ℝ²} (he : f =ᶠ[𝓝 y] g) :
    GLSolvability.linearizedOp w f y = GLSolvability.linearizedOp w g y := by
  have hp := he.eq_of_nhds
  unfold GLSolvability.linearizedOp
  rw [hp]
  congr 1
  congr 1
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin 2) ℝ)]
  dsimp only
  rw [(he.iteratedFDeriv ℝ 2).eq_of_nhds]

private theorem planar_cutCorrection_operator (hw : IsVortexProfile w) (hR : 0 < R)
    (hR₁ : 8 ≤ R₁) (hRR₁ : R ≤ R₁) (k b : ℝ²) {y : ℝ²} (hy : ‖y‖ < 7/16 * R) :
    GLSolvability.linearizedOp w
      (fun z ↦ (matchingCutoff (R/2) z : ℂ) * ((ε : ℂ) * firstCorrection hw R₁ k b z)) y =
      -(ε : ℂ) * solvableSource w R₁ (leadingSource w R₁ k b) y := by
  let f := firstCorrection hw R₁ k b
  have he : (fun z ↦ (matchingCutoff (R/2) z : ℂ) * ((ε : ℂ) * f z)) =ᶠ[𝓝 y] ε • f := by
    have H : IsOpen {z : ℝ² | ‖z‖ < 7/16 * R} := isOpen_lt continuous_norm continuous_const
    filter_upwards [H.mem_nhds hy] with z hz
    have hZ : ‖z‖ ≤ 7/8 * (R/2) := by
      change ‖z‖ < 7/16 * R at hz
      linarith
    have hc : matchingCutoff (R/2) z = 1 := Matching.cutoff_one (by linarith) hZ
    rw [hc,Complex.ofReal_one,one_mul]
    exact Complex.real_smul.symm
  have hC := firstCorrection_equation hw hR₁
  have hs : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ ((fun p : (ℝ² × ℝ²) × ℝ² ↦
      firstCorrection hw R₁ p.1.1 p.1.2 p.2) ∘ fun z ↦ ((k,b),z))
    exact hC.1.comp (contDiff_const.prodMk contDiff_id)
  have hy' : ‖y‖ ≤ 7/8 * R₁ := by linarith
  calc
    _ = GLSolvability.linearizedOp w (ε • f) y :=
      linearizedOp_congr_near he
    _ = ε • GLSolvability.linearizedOp w f y :=
      GLSolvability.linearizedOp_smul (hs.contDiffAt.of_le (by simp)) ε
    _ = _ := by
      change ε • GLSolvability.linearizedOp w (firstCorrection hw R₁ k b) y = _
      rw [hC.2.2.2 k b y hy',Complex.real_smul,mul_neg,neg_mul]

theorem cutCorrection_operator (hw : IsVortexProfile w) (hR : 0 < R)
    (hR₁ : 8 ≤ R₁) (hRR₁ : R ≤ R₁) (v : ℝ × P) {y : ℝ²} (hy : ‖y‖ < 7/16 * R) :
    GLSolvability.linearizedOp w (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) v) y =
      -(ε : ℂ) * solvableSource w R₁
        (leadingSource w R₁ (frameCurvature lam γ e₁ e₂ v) (frameDrift L ε lam γ e₁ e₂ v)) y :=
  planar_cutCorrection_operator hw hR hR₁ hRR₁ (ε := ε)
    (frameCurvature lam γ e₁ e₂ v) (frameDrift L ε lam γ e₁ e₂ v) hy

theorem leading_residual_cancel (hw : IsVortexProfile w) (hR : 0 < R)
    (hR₁ : 8 ≤ R₁) (hRR₁ : R ≤ R₁) (X : ℝ → ℝ³) (v : ℝ × P)
    {y : ℝ²} (hy : ‖y‖ < 7/16 * R) :
    let k := frameCurvature lam γ e₁ e₂ v
    let b := frameDrift L ε lam γ e₁ e₂ v
    let u := normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (X v.1)
    let f := curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) X v.1
    (ε : ℂ) * (GLSolvability.linearizedOp w (fun z ↦ Complex.I * (leadingPhase k b z : ℂ) * vortex w z) y -
      Complex.I * fderiv ℝ (vortex w) y (|Real.log ε| • u) - fderiv ℝ (vortex w) y k) +
      GLSolvability.linearizedOp w (cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂) v) y -
      Complex.I * ε * fderiv ℝ (vortex w) y f =
        (ε : ℂ) * dualCutoff y * fderiv ℝ (vortex w) y (dualCoefficients w R₁ (leadingSource w R₁ k b)) := by
  dsimp only
  let k := frameCurvature lam γ e₁ e₂ v
  let b := frameDrift L ε lam γ e₁ e₂ v
  let u := normalComponents (e₁ · v.2) (e₂ · v.2) v.1 (X v.1)
  have he : curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) X v.1 =
      b + coreConstant w R₁ • rotPlane k - |Real.log ε| • u := by
    unfold curveDefect b frameDrift k frameCurvature u
    rw [add_smul,neg_smul]
    abel
  rw [cutCorrection_operator hw hR hR₁ hRR₁ v hy,he]
  unfold solvableSource leadingSource
  rw [map_sub]
  ring

end GPFilament.InnerField
