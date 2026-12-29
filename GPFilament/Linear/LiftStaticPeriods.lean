/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticRadialDirections
import GPFilament.Curve.FieldChart

/-! # Periodicity of the localized longitudinal fluxes -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem along_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {D : Q → Q} {f : Q → E}
    (hD : ∀ y, Periodic (fun s ↦ D (s,y)) L) (hf : ∀ y, Periodic (fun s ↦ f (s,y)) L)
    (hd : Differentiable ℝ f) (y : ℝ²) : Periodic (fun s ↦ along D f (s,y)) L := by
  intro s
  let p : Q := (s,y)
  let a : Q := (L,0)
  have he : f ∘ (fun p : Q ↦ p + a) = f := by
    funext p
    have H := hf p.2 p.1
    change f (p.1 + L,p.2) = f p at H
    rcases p with ⟨s,y⟩
    simpa only [Function.comp_apply,Prod.mk_add_mk,add_zero,a] using H
  have hh : fderiv ℝ f (p + a) = fderiv ℝ f p := by
    have H := (hd (p + a)).hasFDerivAt.comp p ((hasFDerivAt_id p).add_const a)
    have H' := H.fderiv.symm
    change _ = fderiv ℝ (f ∘ fun p ↦ p + a) p at H'
    simpa only [he,ContinuousLinearMap.comp_id] using H' 
  have hD' : D (s + L,y) = D p := hD y s
  change fderiv ℝ f (s + L,y) (D (s + L,y)) = fderiv ℝ f p (D p)
  rw [hD']
  simpa only [p,a,Prod.mk_add_mk,add_zero] using congrArg (fun A : Q →L[ℝ] E ↦ A (D p)) hh

theorem tubeMetric_periodic {w K B t} (H : IsStaticBackground w K B t) (y : ℝ²) :
    Periodic (fun s ↦ tubeMetric B t (s,y)) B.L := by
  intro s
  unfold tubeMetric tubeFactor normalCurvature
  dsimp only
  have he₁ : B.e₁ (s + B.L) t = B.e₁ s t := H.tube.periodic.2.1 s
  have he₂ : B.e₂ (s + B.L) t = B.e₂ s t := H.tube.periodic.2.2 s
  rw [FieldChart.periodic_deriv (FieldChart.periodic_deriv H.tube.periodic.1) s,
    he₁,he₂]

theorem smoothTangentDirection_periodic {w K B t} (H : IsStaticBackground w K B t) (y : ℝ²) :
    Periodic (fun s ↦ smoothTangentDirection B t (s,y)) B.L := by
  intro s
  unfold smoothTangentDirection horizontal frameConnection
  dsimp only
  have he₂ : B.e₂ (s + B.L) t = B.e₂ s t := H.tube.periodic.2.2 s
  have hm : tubeMetric B t (s + B.L,y) = tubeMetric B t (s,y) := tubeMetric_periodic H y s
  rw [hm,FieldChart.periodic_deriv H.tube.periodic.2.1 s,he₂]

theorem point_periodic {w K B t} (H : IsStaticBackground w K B t) (y : ℝ²) :
    Periodic (fun s ↦ B.point t s y) B.L := by
  intro s
  unfold FilamentData.point tubePoint
  dsimp only
  have he₁ : B.e₁ (s + B.L) t = B.e₁ s t := H.tube.periodic.2.1 s
  have he₂ : B.e₂ (s + B.L) t = B.e₂ s t := H.tube.periodic.2.2 s
  rw [H.tube.periodic.1 s,he₁,he₂]

end GPFilament.LiftStatic

end
