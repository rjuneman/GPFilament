/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Moving
public import GPFilament.Conclusion.NonlinearAlgebra
import GPFilament.Linear.MovingTime
import GPFilament.Linear.MovingVariation
import GPFilament.Analysis.SobolevBasic
import Mathlib.Analysis.InnerProductSpace.Calculus

import GPFilament.Approximation.CutSourceCalculus

/-! # The Jacobi identity expressed by the spatial commutator -/

@[expose] public noncomputable section

open Set Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament.LiftStatic

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem time_along {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {ξ : ℝ³ → ℝ → ℝ³}
    (hV : ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T))
    (hξ : ContDiffOn ℝ ∞ (uncurry ξ) (univ ×ˢ Icc 0 T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dt T (fun x t ↦ fderiv ℝ (V · t) x (ξ x t)) x t =
      fderiv ℝ (dt T V · t) x (ξ x t) + fderiv ℝ (V · t) x (dt T ξ x t) := by
  have hξt : HasDerivWithinAt (ξ x) (dt T ξ x t) (Icc 0 T) t :=
    (((hξ.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun r hr ↦ ⟨mem_univ x,hr⟩)) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hj (j : Fin 3) : HasDerivWithinAt (fun r ↦ ξ x r j) (dt T ξ x t j) (Icc 0 T) t :=
    (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hξt
  have hs := HasDerivWithinAt.sum (u := Finset.univ) (fun j _ ↦ (hj j).smul (time_smooth_dx hT hV j ht x))
  have hd := hs.derivWithin (uniqueDiffOn_Icc hT t ht)
  change derivWithin (fun r ↦ ∑ j : Fin 3, ξ x r j • dx j (V · r) x) (Icc 0 T) t = _ at hd
  change derivWithin (fun r ↦ fderiv ℝ (V · r) x (ξ x r)) (Icc 0 T) t = _
  rw [show (fun r ↦ fderiv ℝ (V · r) x (ξ x r)) =
      fun r ↦ ∑ j : Fin 3, ξ x r j • dx j (V · r) x from funext fun r ↦ along_eq_sum _ _,hd]
  rw [along_eq_sum (fderiv ℝ (dt T V · t) x),along_eq_sum (fderiv ℝ (V · t) x),Finset.sum_add_distrib]
  rfl

private theorem potential_dx {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (x v : ℝ³) :
    fderiv ℝ (fun y ↦ (1-‖f y‖^2) • f y) x v =
      (1-‖f x‖^2) • fderiv ℝ f x v - (2*⟪f x,fderiv ℝ f x v⟫_ℝ) • f x := by
  have hD := (hf.differentiable (by simp) x).hasFDerivAt
  have hN := (hasStrictFDerivAt_norm_sq (f x)).hasFDerivAt.comp x hD
  have h := ((hN.const_sub 1).smul hD).fderiv
  change (fderiv ℝ ((fun y ↦ 1 - ((fun z ↦ ‖z‖^2) ∘ f) y) • f) x) v = _
  rw [h]
  simp [sub_eq_add_neg]
  ring

theorem jacobi_spatial_commutator {c T : ℝ} (hT : 0 < T)
    {V : ℝ³ → ℝ → ℂ} {Y ξ : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (hV : ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T))
    (hξ : ContDiffOn ℝ ∞ (uncurry ξ) (univ ×ˢ Icc 0 T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let h : ℝ³ → ℝ → ℂ := fun x t ↦ fderiv ℝ (V · t) x (ξ x t)
    movingOperator c (V · t) (Y · t) (θ · t) (h · t) x =
      Complex.I * c * movingDeriv T Y θ h x t -
        fderiv ℝ (rescaledResidual c T V · t) x (ξ x t) -
        Complex.I * c * fderiv ℝ (V · t) x (derivWithin (ξ x) (Icc 0 T) t) +
        fderiv ℝ (Δ (V · t)) x (ξ x t) - (Δ (h · t)) x := by
  dsimp only
  let h (z : ℝ³) (r : ℝ) := fderiv ℝ (V · r) z (ξ z r)
  let v := ξ x t
  let f := (V · t)
  let A := fderiv ℝ f x
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℝ³ → ℝ → E}
      (hF : ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ Icc 0 T)) : ContDiff ℝ ∞ (F · t) :=
    contDiffOn_univ.mp (hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz ↦ ⟨hz,ht⟩))
  have hf : ContDiff ℝ ∞ f := slice (F := V) hV
  have hdt : ContDiff ℝ ∞ (dt T V · t) := by
    have H : ContDiffOn ℝ ∞ (uncurry (time T V)) (univ ×ˢ Icc 0 T) :=
      (hV.fderivWithin (Sobolev.slab_uniqueDiff hT) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const
    have he : (time T V · t) = (dt T V · t) := funext (time_eq hT hV ht)
    exact he ▸ slice H
  have hlap : ContDiff ℝ ∞ (Δ f) :=
    slice (F := fun y r ↦ (Δ (V · r)) y) (CutSource.laplacian_smooth hT hV)
  have hres : fderiv ℝ (rescaledResidual c T V · t) x v =
      Complex.I*c*fderiv ℝ (dt T V · t) x v+fderiv ℝ (Δ f) x v+
        (1-‖f x‖^2) • A v-(2*⟪f x,A v⟫_ℝ) • f x := by
    let g (y : ℝ³) := Complex.I*c*dt T V y t
    let P (y : ℝ³) := (1-‖f y‖^2) • f y
    have hg : Differentiable ℝ g := (differentiable_const (c := Complex.I*(c:ℂ))).mul (hdt.differentiable (by simp))
    have hn : Differentiable ℝ (fun y ↦ ‖f y‖^2) := fun y ↦
      ((hasStrictFDerivAt_norm_sq (f y)).hasFDerivAt.comp y
        (hf.differentiable (by simp) y).hasFDerivAt).differentiableAt
    have hP : Differentiable ℝ P :=
      ((differentiable_const (c := (1:ℝ))).sub hn).smul (hf.differentiable (by simp))
    change fderiv ℝ ((g+(Δ f))+P) x v = _
    rw [fderiv_add ((hg.add (hlap.differentiable (by simp))) x) (hP x),
      fderiv_add (hg x) (hlap.differentiable (by simp) x)]
    have he : fderiv ℝ g x v = Complex.I*c*fderiv ℝ (dt T V · t) x v := by
      exact congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A v)
        (((hdt.differentiable (by simp) x).hasFDerivAt.const_mul (Complex.I*c)).fderiv)
    simp [he,show fderiv ℝ P x v = _ from potential_dx hf x v,A]
    abel
  change movingOperator c f (Y · t) (θ · t) (h · t) x = _
  unfold movingOperator movingDeriv
  have htime : dt T h x t = fderiv ℝ (dt T V · t) x v + A (dt T ξ x t) :=
    time_along hT hV hξ x ht
  change derivWithin (h x) (Icc 0 T) t = _ at htime
  rw [htime,hres]
  simp only [h,f,A,v,dt,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end GPFilament.LiftStatic

end
