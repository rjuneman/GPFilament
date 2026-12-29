/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.ResidualChart

@[expose] public noncomputable section

open Set Filter Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace Laplacian Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private def directional (v : ℝ³) (f : ℝ³ → ℂ) (x : ℝ³) : ℂ := fderiv ℝ f x v

private theorem partial_mul {f g : ℝ³ → ℂ} {x v : ℝ³}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional v (fun x ↦ f x * g x) x = directional v f x * g x + f x * directional v g x := by
  change directional v (f * g) x = _
  simpa [directional, add_comm, mul_comm, smul_eq_mul] using
    congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D v) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv

private theorem partial_twice {f : ℝ³ → ℂ} {x v : ℝ³} (hf : ContDiffAt ℝ 2 f x) :
    iteratedFDeriv ℝ 2 f x ![v,v] = directional v (directional v f) x := by
  rw [iteratedFDeriv_two_apply]
  have H := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  exact congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D v) H.fderiv |>.symm

theorem residual_laplacian_mul {f g : ℝ³ → ℂ} {x : ℝ³}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (b : OrthonormalBasis (Fin 3) ℝ ℝ³) :
    Δ (fun x ↦ f x * g x) x = Δ f x * g x + f x * Δ g x +
      2 * ∑ j, fderiv ℝ f x (b j) * fderiv ℝ g x (b j) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let v := b j
  rw [partial_twice (hf.mul hg), partial_twice hf, partial_twice hg]
  have hd := hf.differentiableAt (by norm_num)
  have he := hg.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (directional v f) x :=
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have hdg : DifferentiableAt ℝ (directional v g) x :=
    (ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp x
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
  have H : directional v (fun x ↦ f x * g x) =ᶠ[𝓝 x]
      fun x ↦ directional v f x * g x + f x * directional v g x := by
    filter_upwards [hf.eventually (by norm_num),
      hg.eventually (by norm_num)] with y hy hy'
    exact partial_mul (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  change directional v (directional v (fun x ↦ f x * g x)) x = _
  have H' := congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D v) (H.fderiv_eq (𝕜 := ℝ))
  change directional v (directional v (fun x ↦ f x * g x)) x =
    directional v (fun x ↦ directional v f x * g x + f x * directional v g x) x at H'
  rw [H']
  have Ha := congrArg (fun D : ℝ³ →L[ℝ] ℂ ↦ D v) (fderiv_fun_add (hdf.mul he) (hd.mul hdg))
  simp only [add_apply] at Ha
  rw [show directional v (fun x ↦ directional v f x * g x + f x * directional v g x) x = _ from Ha]
  change directional v (fun x ↦ directional v f x * g x) x +
      directional v (fun x ↦ f x * directional v g x) x = _
  rw [partial_mul hdf he, partial_mul hd hdg]
  simp only [directional]
  ring

end GPFilament
