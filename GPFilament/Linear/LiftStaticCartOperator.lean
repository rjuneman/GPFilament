/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticTubeOperator
import GPFilament.Linear.ExteriorGeometry

/-! # The Cartesian operator after removal of its longitudinal square -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian InnerProductSpace Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The pullback of a spatial direction to the tube. -/
def pullbackDirection (B : FilamentData) (t : ℝ) (p : Q) (v : ℝ³) : Q :=
  ⟪v,B.tangent t p.1⟫_ℝ • tangentDirection B t p +
    vertical !₂[⟪v,B.e₁ p.1 t⟫_ℝ,⟪v,B.e₂ p.1 t⟫_ℝ] p

theorem fderiv_pullbackDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w K B t} (H : IsStaticBackground w K B t) {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B)
    {f : ℝ³ → E} (hf : DifferentiableAt ℝ f (B.point t p.1 p.2)) (v : ℝ³) :
    fderiv ℝ (f ∘ uncurry (B.point t)) p (pullbackDirection B t p v) =
      fderiv ℝ f (B.point t p.1 p.2) v := by
  let g (s : ℝ) (y : ℝ²) := f (B.point t s y)
  have hg : DifferentiableAt ℝ (uncurry g) p :=
    hf.comp p ((H.tube.framed.hasFDerivAt_tubePoint p.1 p.2).differentiableAt)
  have h := fderiv_tube H.tube.framed (tubeMetric_pos H hp) hf
    (g := g) (Eventually.of_forall (fun _ ↦ rfl)) v
  unfold pullbackDirection tangentDirection
  rw [map_add,map_smul,map_smul]
  change ⟪v,B.tangent t p.1⟫_ℝ • ((Regional.lam B t * tubeMetric B t p)⁻¹ •
    along (horizontal (B.e₁ · t) (B.e₂ · t)) (uncurry g) p) +
    along (vertical !₂[⟪v,B.e₁ p.1 t⟫_ℝ,⟪v,B.e₂ p.1 t⟫_ℝ]) (uncurry g) p = _
  rw [along_horizontal_eq hg,along_vertical_eq _ hg,smul_smul,mul_comm]
  exact h.symm

/-- The part of the Cartesian moving operator remaining after cancellation of the tangential second derivative. -/
def cartTransverse (B : FilamentData) (t : ℝ) (f : Q → ℂ) (p : Q) : ℂ :=
  let x := B.point t p.1 p.2
  let V := B.V x t
  show ℂ from -(Δ (fun y ↦ f (p.1,y))) p.2 - along (curvatureDirection B t) f p +
    (‖V‖ ^ 2 - 1 : ℝ) * f p + (2 * ⟪V,f p⟫_ℝ : ℝ) * V +
    Complex.I * (B.c : ℂ) * (fderiv ℝ f p (pullbackDirection B t p (B.Y x t)) +
      (fieldDivergence (B.Y · t) x / 2 : ℝ) * f p - Complex.I * (B.θ x t : ℂ) * f p)

theorem cartTransverse_eq {w K B t} (H : IsStaticBackground w K B t) {p : Q}
    (hp : ‖p.2‖ < Regional.radius B) {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) :
    cartTransverse B t (f ∘ uncurry (B.point t)) p =
      movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) f (B.point t p.1 p.2) +
      along (tangentDirection B t) (along (tangentDirection B t) (f ∘ uncurry (B.point t))) p := by
  let f₀ := f ∘ uncurry (B.point t)
  have h : (Δ f) (B.point t p.1 p.2) = (Δ (fun y ↦ f₀ (p.1,y))) p.2 +
      along (curvatureDirection B t) f₀ p + along (tangentDirection B t) (along (tangentDirection B t) f₀) p :=
    tube_laplacian_eq H hp hf
  have hf₀ : fderiv ℝ f₀ p (pullbackDirection B t p (B.Y (B.point t p.1 p.2) t)) =
      fderiv ℝ f (B.point t p.1 p.2) (B.Y (B.point t p.1 p.2) t) :=
    fderiv_pullbackDirection H hp.le (hf.differentiable (by simp) _) _
  change cartTransverse B t f₀ p = _ + along (tangentDirection B t) (along (tangentDirection B t) f₀) p
  rw [movingOperator,h]
  unfold cartTransverse transport
  dsimp only
  rw [hf₀]
  have hval : f₀ p = f (B.point t p.1 p.2) := rfl
  rw [hval]
  ring

theorem cartTransverse_mul_coeff {B : FilamentData} {t : ℝ} {a : ℝ → ℝ} {f : Q → ℂ}
    {p : Q} (ha : DifferentiableAt ℝ a p.1) (hf : ContDiffAt ℝ ∞ f p) :
    cartTransverse B t (fun p ↦ a p.1 • f p) p =
      a p.1 • cartTransverse B t f p + Complex.I * (B.c : ℂ) *
        ((pullbackDirection B t p (B.Y (B.point t p.1 p.2) t)).1 * deriv a p.1 : ℝ) * f p := by
  let X := fun q : Q ↦ pullbackDirection B t q (B.Y (B.point t q.1 q.2) t)
  have hy : ContDiffAt ℝ 2 (fun y ↦ f (p.1,y)) p.2 :=
    (hf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp p.2 (contDiff_prodMk_right p.1).contDiffAt
  have hL : (Δ (fun y ↦ a p.1 • f (p.1,y))) p.2 =
      a p.1 • (Δ (fun y ↦ f (p.1,y))) p.2 :=
    InnerProductSpace.laplacian_smul (a p.1) hy
  have hN := axial_mul_coefficient (X := curvatureDirection B t) ha (hf.differentiableAt (by simp))
  have hY := axial_mul_coefficient (X := X) ha (hf.differentiableAt (by simp))
  unfold cartTransverse
  dsimp only
  rw [hL,hN]
  change _ + Complex.I * (B.c : ℂ) * (along X (fun p ↦ a p.1 • f p) p + _ - _) = _
  rw [hY]
  have hh : ⟪B.V (B.point t p.1 p.2) t, a p.1 • f p⟫_ℝ =
      a p.1 * ⟪B.V (B.point t p.1 p.2) t,f p⟫_ℝ := real_inner_smul_right _ _ _
  rw [hh]
  simp only [curvatureDirection,zero_mul,zero_smul,add_zero,Complex.real_smul,Complex.ofReal_mul]
  unfold along X
  ring

end GPFilament.LiftStatic

end
