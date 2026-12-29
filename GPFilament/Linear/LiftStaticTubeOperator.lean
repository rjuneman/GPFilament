/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticDirections
public import GPFilament.Linear.LiftData
public import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.ExteriorGeometry
import GPFilament.Linear.ExteriorPullback

/-! # The spatial operators on the support of a lift -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian InnerProductSpace Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

/-- The tube metric in the horizontal direction. -/
def tubeMetric (B : FilamentData) (t : ℝ) (p : Q) : ℝ :=
  tubeFactor (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) p.1 p.2

/-- The horizontal coordinate direction corresponding to the unit tangent. -/
def tangentDirection (B : FilamentData) (t : ℝ) (p : Q) : Q :=
  (Regional.lam B t * tubeMetric B t p)⁻¹ • horizontal (B.e₁ · t) (B.e₂ · t) p

/-- The coefficient of the curvature term in the Laplacian. -/
def curvatureDirection (B : FilamentData) (t : ℝ) (p : Q) : Q :=
  (0,-(tubeMetric B t p)⁻¹ • normalCurvature (Regional.lam B t) (B.curve t)
    (B.e₁ · t) (B.e₂ · t) p.1)

theorem tubeMetric_pos {w K B t} (H : IsStaticBackground w K B t)
    {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B) :
    0 < tubeMetric B t p :=
  (by norm_num : (0 : ℝ) < 1 / 2).trans_le (Exterior.tubeFactor_bounds H.tube p.1 hp).1

theorem along_tangentDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w K B t} (H : IsStaticBackground w K B t) {p : Q} (hp : ‖p.2‖ ≤ Regional.radius B)
    {f : ℝ³ → E} (hf : DifferentiableAt ℝ f (B.point t p.1 p.2)) :
    along (tangentDirection B t) (f ∘ uncurry (B.point t)) p =
      fderiv ℝ f (B.point t p.1 p.2) (B.tangent t p.1) := by
  let g (s : ℝ) (y : ℝ²) := f (B.point t s y)
  have hg : DifferentiableAt ℝ (uncurry g) p :=
    hf.comp p ((H.tube.framed.hasFDerivAt_tubePoint p.1 p.2).differentiableAt)
  have h := fderiv_tube H.tube.framed (tubeMetric_pos H hp) hf
    (g := g) (Eventually.of_forall (fun _ ↦ rfl)) (B.tangent t p.1)
  have hv : ‖B.tangent t p.1‖ = 1 := H.tube.framed.norm_tangent _
  have hor₀ : ⟪B.tangent t p.1,B.e₁ p.1 t⟫_ℝ = 0 := H.tube.framed.inner_tangent_fst _
  have hor₁ : ⟪B.tangent t p.1,B.e₂ p.1 t⟫_ℝ = 0 := H.tube.framed.inner_tangent_snd _
  have ht : ⟪B.tangent t p.1,(Regional.lam B t)⁻¹ • deriv (B.curve t) p.1⟫_ℝ = 1 := by
    change ⟪B.tangent t p.1,B.tangent t p.1⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq,hv,one_pow]
  change fderiv ℝ f (B.point t p.1 p.2) (B.tangent t p.1) =
    ((Regional.lam B t * tubeMetric B t p)⁻¹ * _) • _ + _ at h
  rw [ht,hor₀,hor₁,mul_one,show (!₂[(0 : ℝ),0] : ℝ²) = 0 by
    ext j; fin_cases j <;> simp,map_zero,add_zero] at h
  unfold along tangentDirection
  rw [map_smul]
  change (Regional.lam B t * tubeMetric B t p)⁻¹ • along (horizontal (B.e₁ · t) (B.e₂ · t))
    (uncurry g) p = _
  rw [along_horizontal_eq hg]
  exact h.symm

/-- A derivative along a field depends only on the value of the field at the point. -/
private theorem along_eq_of_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Q → Q} {f : Q → E} {p : Q}
    (h : X p = Y p) : along X f p = along Y f p := congrArg (fderiv ℝ f p) h

theorem tube_laplacian_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w K B t} (H : IsStaticBackground w K B t) {p : Q} (hp : ‖p.2‖ < Regional.radius B)
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) :
    let g (s : ℝ) (y : ℝ²) := f (B.point t s y)
    (Δ f) (B.point t p.1 p.2) =
      (Δ (g p.1)) p.2 + along (curvatureDirection B t) (uncurry g) p +
        along (tangentDirection B t) (along (tangentDirection B t) (uncurry g)) p := by
  intro g
  let g₁ (s : ℝ) (y : ℝ²) := along (tangentDirection B t) (uncurry g) (s,y)
  let A (s : ℝ) (y : ℝ²) := (Regional.lam B t * tubeMetric B t (s,y))⁻¹ •
    horizontalDeriv (B.e₁ · t) (B.e₂ · t) g s y
  have hc : ContDiff ℝ ∞ (uncurry (B.point t)) := Regional.point_smooth H
  have hg : Differentiable ℝ (uncurry g) := (hf.comp hc).differentiable (by simp)
  have he (z : Q) : g₁ z.1 z.2 = A z.1 z.2 := by
    unfold g₁ A tangentDirection
    change along (fun p ↦ (Regional.lam B t * tubeMetric B t p)⁻¹ •
      horizontal (B.e₁ · t) (B.e₂ · t) p) (uncurry g) z = _
    change fderiv ℝ (uncurry g) z ((Regional.lam B t * tubeMetric B t z)⁻¹ •
      horizontal (B.e₁ · t) (B.e₂ · t) z) = _
    rw [map_smul]
    exact congrArg ((Regional.lam B t * tubeMetric B t z)⁻¹ • ·) (along_horizontal_eq (hg z))
  have h : (Δ f) (B.point t p.1 p.2) =
      (Δ (g p.1)) p.2 - (tubeMetric B t p)⁻¹ •
        fderiv ℝ (g p.1) p.2 (normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) p.1) +
        (Regional.lam B t * tubeMetric B t p)⁻¹ • horizontalDeriv (B.e₁ · t) (B.e₂ · t) A p.1 p.2 :=
    laplacian_tube H.tube.framed (tubeMetric_pos H hp.le) ((hf.of_le (by simp)).contDiffAt)
      (g := g) (Eventually.of_forall (fun _ ↦ rfl))
  have hN : along (curvatureDirection B t) (uncurry g) p =
      -((tubeMetric B t p)⁻¹ • fderiv ℝ (g p.1) p.2
        (normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) p.1)) := by
    let k := normalCurvature (Regional.lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) p.1
    rw [along_eq_of_direction (X := curvatureDirection B t) (Y := vertical (-(tubeMetric B t p)⁻¹ • k)) (p := p) rfl,
      along_vertical_eq _ (hg p),map_smul,neg_smul]
  have hgd : DifferentiableAt ℝ (uncurry g₁) p := by
    have theoremEq : uncurry g₁ =ᶠ[𝓝 p] fun z ↦
        fderiv ℝ f (B.point t z.1 z.2) (B.tangent t z.1) := by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with z hz
      exact along_tangentDirection H hz.le (hf.differentiable (by simp) _)
    have hτ : ContDiff ℝ ∞ (B.tangent t) :=
      (H.tube.framed.smooth.deriv' (n := ∞)).const_smul _
    exact (((hf.fderiv_right (m := ∞) (by simp)).comp hc).clm_apply
      (hτ.comp contDiff_fst)).differentiable (by simp) p |>.congr_of_eventuallyEq theoremEq
  have heq : A = g₁ := funext fun s ↦ funext fun y ↦ (he (s,y)).symm
  have hT : along (tangentDirection B t) (along (tangentDirection B t) (uncurry g)) p =
      (Regional.lam B t * tubeMetric B t p)⁻¹ • horizontalDeriv (B.e₁ · t) (B.e₂ · t) A p.1 p.2 := by
    rw [heq,← along_horizontal_eq hgd]
    change fderiv ℝ (uncurry g₁) p ((Regional.lam B t * tubeMetric B t p)⁻¹ •
      horizontal (B.e₁ · t) (B.e₂ · t) p) = _
    rw [map_smul]
    rfl
  rw [hN,hT,← sub_eq_add_neg]
  exact h

end GPFilament.LiftStatic

end
