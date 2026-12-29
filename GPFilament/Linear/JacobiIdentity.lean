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

/-! # The Jacobi identity for an Eulerian directional derivative -/

@[expose] public noncomputable section

open Set Function InnerProductSpace
open scoped ContDiff InnerProductSpace Laplacian

namespace GPFilament

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

private theorem dx_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (dx i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem dx_const_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x v : ℝ³) :
    fderiv ℝ (dx i f) x v = fderiv ℝ (fderiv ℝ f) x v (e i) := by
  have H := ((ContinuousLinearMap.apply ℝ E (e i)).hasFDerivAt.comp x
    (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x).hasFDerivAt).fderiv
  exact congrArg (fun A : ℝ³ →L[ℝ] E ↦ A v) H

private theorem lap_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) :
    Δ f = fun x ↦ ∑ i, dx i (dx i f) x := by
  funext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply, ← iteratedFDerivWithin_univ,
    iteratedFDerivWithin_two_apply _ uniqueDiffOn_univ (mem_univ _)]
  simpa only [fderivWithin_univ,Matrix.cons_val_zero,Matrix.cons_val_one,dx] using
    (dx_const_dir hf i x (e i)).symm

private theorem lap_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Δ f) := by
  rw [lap_eq_sum hf]
  simpa only [Finset.sum_apply] using (ContDiff.sum (s := Finset.univ) fun i _ ↦ dx_smooth (dx_smooth hf i) i)

private theorem lap_dx {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) (x : ℝ³) :
    (Δ (dx j f)) x = dx j (Δ f) x := by
  rw [lap_eq_sum (dx_smooth hf j),lap_eq_sum hf,
    dx_sum _ (fun i _ ↦ (dx_smooth (dx_smooth hf i) i).differentiable (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  have he : dx i (dx j f) = dx j (dx i f) := funext (dx_comm hf i j)
  rw [he,dx_comm (dx_smooth hf i) i j]

private theorem dx_smul_scalar {a : ℝ³ → ℝ} {f : ℝ³ → ℂ}
    (ha : Differentiable ℝ a) (hf : Differentiable ℝ f) (i : Fin 3) (x : ℝ³) :
    dx i (fun x ↦ a x • f x) x = a x • dx i f x + dx i a x • f x := by
  exact congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (e i)) (((ha x).hasFDerivAt.smul (hf x).hasFDerivAt).fderiv)

private theorem lap_smul_scalar {a : ℝ³ → ℝ} {f : ℝ³ → ℂ}
    (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f) (x : ℝ³) :
    (Δ (fun x ↦ a x • f x)) x =
      a x • (Δ f) x + (Δ a) x • f x + 2 • ∑ i, dx i a x • dx i f x := by
  have hs : ContDiff ℝ ∞ (fun x ↦ a x • f x) := ha.smul hf
  rw [lap_eq_sum hs,lap_eq_sum hf,lap_eq_sum ha,Finset.smul_sum,Finset.sum_smul,
    Finset.smul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have haD := ha.differentiable (by simp)
  have hfD := hf.differentiable (by simp)
  have ha' := (dx_smooth ha i).differentiable (by simp)
  have hf' := (dx_smooth hf i).differentiable (by simp)
  rw [show dx i (fun x ↦ a x • f x) = fun x ↦ a x • dx i f x + dx i a x • f x from
      funext (dx_smul_scalar haD hfD i),
    show dx i (fun x ↦ a x • dx i f x + dx i a x • f x) x = _ from
      dx_add (haD.smul hf') (ha'.smul hfD) i x]
  change dx i (fun y ↦ a y • dx i f y) x + dx i (fun y ↦ dx i a y • f y) x = _
  rw [dx_smul_scalar haD hf',dx_smul_scalar ha' hfD]
  simp only [two_nsmul]
  abel

private theorem coord_smooth {ξ : ℝ³ → ℝ³} (hξ : ContDiff ℝ ∞ ξ) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ ξ x j) := (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.comp hξ

private theorem dx_coord' {ξ : ℝ³ → ℝ³} (hξ : ContDiff ℝ ∞ ξ) (i j : Fin 3) (x : ℝ³) :
    dx i (fun x ↦ ξ x j) x = dx i ξ x j :=
  dx_coord (hξ.differentiable (by simp)) i j x

private theorem lap_coord {ξ : ℝ³ → ℝ³} (hξ : ContDiff ℝ ∞ ξ) (j : Fin 3) (x : ℝ³) :
    (Δ (fun x ↦ ξ x j)) x = ((Δ ξ) x) j := by
  rw [lap_eq_sum (coord_smooth hξ j),lap_eq_sum hξ]
  change _ = (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ) (∑ i, dx i (dx i ξ) x)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show dx i (fun x ↦ ξ x j) = fun x ↦ dx i ξ x j from funext (dx_coord' hξ i j)]
  exact dx_coord' (dx_smooth hξ i) i j x

private theorem lap_sum {ι : Type*} [Fintype ι] {F : ι → ℝ³ → ℂ}
    (hF : ∀ j, ContDiff ℝ ∞ (F j)) (x : ℝ³) :
    (Δ (fun y ↦ ∑ j, F j y)) x = ∑ j, (Δ (F j)) x := by
  have hc : ContDiff ℝ ∞ (fun y ↦ ∑ j, F j y) := by
    simpa only [Finset.sum_apply] using (ContDiff.sum (s := Finset.univ) fun j _ ↦ hF j)
  rw [lap_eq_sum hc]
  simp_rw [lap_eq_sum (hF _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [show dx i (fun y ↦ ∑ j, F j y) = fun y ↦ ∑ j, dx i (F j) y from
    funext (dx_sum _ (fun j _ ↦ (hF j).differentiable (by simp)) i)]
  exact dx_sum _ (fun j _ ↦ (dx_smooth (hF j) i).differentiable (by simp)) i x

private theorem lap_along {f : ℝ³ → ℂ} {ξ : ℝ³ → ℝ³}
    (hf : ContDiff ℝ ∞ f) (hξ : ContDiff ℝ ∞ ξ) (x : ℝ³) :
    (Δ (fun y ↦ fderiv ℝ f y (ξ y))) x =
      fderiv ℝ (Δ f) x (ξ x) + fderiv ℝ f x ((Δ ξ) x) +
        2 * ∑ i, fderiv ℝ (fderiv ℝ f) x (e i) (fderiv ℝ ξ x (e i)) := by
  have hs (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ ξ y j • dx j f y) :=
    (coord_smooth hξ j).smul (dx_smooth hf j)
  rw [show (fun y ↦ fderiv ℝ f y (ξ y)) = fun y ↦ ∑ j : Fin 3, ξ y j • dx j f y from
    funext fun y ↦ along_eq_sum _ _,lap_sum hs]
  simp_rw [lap_smul_scalar (coord_smooth hξ _) (dx_smooth hf _) x,lap_dx hf,lap_coord hξ]
  rw [along_eq_sum (fderiv ℝ (Δ f) x),along_eq_sum (fderiv ℝ f x)]
  have hK (i : Fin 3) : fderiv ℝ (fderiv ℝ f) x (e i) (fderiv ℝ ξ x (e i)) =
      ∑ j, dx i ξ x j • dx i (dx j f) x := by
    rw [along_eq_sum (fderiv ℝ (fderiv ℝ f) x (e i))]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun u : ℂ ↦ dx i ξ x j • u) (dx_const_dir hf j x (e i)).symm
  simp_rw [hK,dx_coord' hξ]
  rw [Finset.sum_comm (f := fun i j : Fin 3 ↦ dx i ξ x j • dx i (dx j f) x),
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dx,two_nsmul,two_mul]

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

/-- L10, first part (compare (8.67)): the linearised operator, with the derivative along the motion, on the derivative of `V` along a smooth vector field `ξ`. The transport drops out. -/
theorem jacobi_identity {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y ξ : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (hV : ContDiffOn ℝ ∞ (uncurry V) (univ ×ˢ Icc 0 T))
    (hξ : ContDiffOn ℝ ∞ (uncurry ξ) (univ ×ˢ Icc 0 T)) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let h : ℝ³ → ℝ → ℂ := fun x t ↦ fderiv ℝ (V · t) x (ξ x t)
    movingOperator c (V · t) (Y · t) (θ · t) (h · t) x - Complex.I * c * movingDeriv T Y θ h x t =
      -(fderiv ℝ (rescaledResidual c T V · t) x (ξ x t) + Complex.I * c * fderiv ℝ (V · t) x (derivWithin (ξ x) (Icc 0 T) t) + fderiv ℝ (V · t) x ((Δ (ξ · t)) x)
        + 2 * ∑ i : Fin 3, fderiv ℝ (fun x ↦ fderiv ℝ (V · t) x) x (EuclideanSpace.single i 1) (fderiv ℝ (ξ · t) x (EuclideanSpace.single i 1))) := by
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
  have hξs : ContDiff ℝ ∞ (ξ · t) := slice (F := ξ) hξ
  have hdt : ContDiff ℝ ∞ (dt T V · t) := by
    have H : ContDiffOn ℝ ∞ (uncurry (time T V)) (univ ×ˢ Icc 0 T) :=
      (hV.fderivWithin (Sobolev.slab_uniqueDiff hT) (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const
    have he : (time T V · t) = (dt T V · t) := funext (time_eq hT hV ht)
    exact he ▸ slice H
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
    rw [fderiv_add ((hg.add ((lap_smooth hf).differentiable (by simp))) x) (hP x),
      fderiv_add (hg x) ((lap_smooth hf).differentiable (by simp) x)]
    have he : fderiv ℝ g x v = Complex.I*c*fderiv ℝ (dt T V · t) x v := by
      exact congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A v)
        (((hdt.differentiable (by simp) x).hasFDerivAt.const_mul (Complex.I*c)).fderiv)
    simp [he,show fderiv ℝ P x v = _ from potential_dx hf x v,A]
    abel
  change movingOperator c f (Y · t) (θ · t) (h · t) x - Complex.I*c*movingDeriv T Y θ h x t = _
  unfold movingOperator movingDeriv
  have hlap := lap_along hf hξs x
  have hlap' : (Δ (h · t)) x = fderiv ℝ (Δ f) x v+A ((Δ (ξ · t)) x) +
      2*∑ i, fderiv ℝ (fderiv ℝ f) x (e i) (fderiv ℝ (ξ · t) x (e i)) := hlap
  have htime : dt T h x t = fderiv ℝ (dt T V · t) x v+A (dt T ξ x t) := time_along hT hV hξ x ht
  change derivWithin (h x) (Icc 0 T) t = _ at htime
  rw [hlap',htime,hres]
  change _ = -(Complex.I*c*fderiv ℝ (dt T V · t) x v + fderiv ℝ (Δ f) x v +
      (1-‖f x‖^2) • A v-(2*⟪f x,A v⟫_ℝ) • f x + _ + _ + _)
  simp only [h,f,A,v,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

end GPFilament
