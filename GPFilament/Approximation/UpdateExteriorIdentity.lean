/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.UpdateIncrement
public import GPFilament.Approximation.UpdateOperatorBounds

/-! # Exact form of the increment outside the support of the core cutoff -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def expError (μ l : ℂ) : ℝ :=
  Real.exp (2*μ.re)*(Real.exp (2*l.re)-1) - 2*l.re

def exteriorTail (w : ℝ → ℝ) (T : TubeCoefficients P) (K : Set P)
    (κ Ξ φ : Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  let W := vortexFamily w
  let μ := κ+logFamily w Ξ
  let l := logFamily w φ
  symGammaError T K l W v y +
    (nonTimeOp T K l v y + symGamma T K μ l v y + gamma T K l l v y) * W v y -
    (expError (μ v y) (l v y) : ℂ) * cubic (W v y)

theorem exterior_eq {w : ℝ → ℝ} (hw : IsVortexProfile w) {T : TubeCoefficients P}
    {K : Set P} {V : Set ℝ²} {κ Ξ φ : Family P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (houter : ∀ y ∈ V, 2 ≤ ‖y‖) (hκ : Smooth K V κ) (hΞ : Smooth K V Ξ) (hφ : Smooth K V φ)
    {v : ℝ × P} (hv : v ∈ uSet K) {y : ℝ²} (hy : y ∈ V) :
    remainder w T K κ Ξ φ v y = exteriorTail w T K κ Ξ φ v y
      + Complex.I * T.σ * D K T.τ .time (logFamily w φ) v y * vortexFamily w v y := by
  let W : Family P := vortexFamily w
  let l := logFamily w φ
  let μ := κ+logFamily w Ξ
  have H := remainder_eq (T := T) hw hK hV hκ hΞ hφ hv hy
  dsimp only at H
  have e (f : Family P) : EqOn (uncurry (cutPart f)) (uncurry (fun _ _ ↦ 0)) (uSet K ×ˢ V) :=
    cutPart_outer houter K f
  have e' : EqOn (uncurry (cutPart Ξ + cutPart φ)) (uncurry (fun _ _ ↦ 0)) (uSet K ×ˢ V) :=
    fun z hz ↦ by
      simp only [uncurry,Pi.add_apply,cutPart,coreCut_zero (houter z.2 hz.2),
        Complex.ofReal_zero,zero_mul,add_zero]
  have zf (f : Family P) : cutPart f v y = 0 := by
    simp only [cutPart,coreCut_zero (houter y hy),Complex.ofReal_zero,zero_mul]
  have eqop (T' : TubeCoefficients P) : op T' K (cutPart φ) v y = 0 :=
    (op_congr (T := T') hV (e φ) (x := (v,y)) ⟨hv,hy⟩).trans (op_zero T' K v y)
  have zg₁ {f g : Family P}
      (he : EqOn (uncurry g) (uncurry (fun _ _ ↦ 0)) (uSet K ×ˢ V)) :
      gamma T K f g v y = 0 :=
    (gamma_congr (T := T) (f := f) (f' := f) hV (fun _ _ ↦ rfl) he (x := (v,y)) ⟨hv,hy⟩).trans (gamma_zero_right T K f v y)
  have zg₂ {f g : Family P}
      (he : EqOn (uncurry f) (uncurry (fun _ _ ↦ 0)) (uSet K ×ˢ V)) :
      gamma T K f g v y = 0 :=
    (gamma_congr (T := T) (g := g) (g' := g) hV he (fun _ _ ↦ rfl) (x := (v,y)) ⟨hv,hy⟩).trans (gamma_zero_left T K g v y)
  have zsym₁ : symGamma T K μ (cutPart φ) v y = 0 := by
    rw [symGamma,zg₁ (f := μ) (e φ),zg₂ (g := μ) (e φ),zero_add]
  have zsym₂ : symGamma T K l (cutPart Ξ + cutPart φ) v y = 0 := by
    rw [symGamma,zg₁ (f := l) e',zg₂ (g := l) e',zero_add]
  have zOp : opError T K (cutPart φ) v y = 0 := by
    change op T K (cutPart φ) v y - op flat K (cutPart φ) v y = 0
    rw [eqop T,eqop flat,sub_zero]
  have hAn : analyticalRemainder (W v y) 0 0 (μ v y) (l v y) =
      -(expError (μ v y) (l v y) : ℂ) * cubic (W v y) := by
    rw [analyticalRemainder_eq]
    simp [cubicChange,cubicError,expError]
    ring
  change remainder w T K κ Ξ φ v y = opError T K (cutPart φ) v y + symGamma T K μ (cutPart φ) v y +
    symGammaError T K l W v y + symGamma T K l (cutPart Ξ + cutPart φ) v y +
    (op T K μ v y + gamma T K μ μ v y) * cutPart φ v y +
    opError T K l v y * W v y + op T K l v y * (cutPart Ξ v y + cutPart φ v y) +
    (symGamma T K μ l v y + gamma T K l l v y) * (W v y + cutPart Ξ v y + cutPart φ v y) +
    analyticalRemainder (W v y) (cutPart Ξ v y) (cutPart φ v y) (μ v y) (l v y) at H
  simp only [zOp,zsym₁,zsym₂,zf Ξ,zf φ,hAn,opError_formula,zero_add,add_zero,mul_zero] at H
  refine H.trans ?_
  change _ = symGammaError T K l W v y +
    (nonTimeOp T K l v y + symGamma T K μ l v y + gamma T K l l v y) * W v y -
    (expError (μ v y) (l v y) : ℂ) * cubic (W v y) +
    Complex.I*T.σ*D K T.τ .time l v y*W v y
  ring

end GPFilament.ProfileUpdate
