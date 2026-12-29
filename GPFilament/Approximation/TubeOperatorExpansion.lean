/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperatorModel

@[expose] public noncomputable section

open Set Function Metric EuclideanSpace
open scoped ContDiff InnerProductSpace Matrix Real BigOperators

namespace GPFilament.TubeOperator

open SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def spatial (f : ℝ → ℝ² → E) (s : ℝ) (y : ℝ²) : E := deriv (f · y) s

def normal (j : Fin 2) (f : ℝ → ℝ² → E) := normalOp (single j 1) f

def alongVector (conn : ℝ → ℝ) (j : Fin 2) (s : ℝ) (y : ℝ²) : ℝ := -conn s * rotate y j

def horizontal (conn : ℝ → ℝ) (f : ℝ → ℝ² → E) (s : ℝ) (y : ℝ²) : E :=
  spatial f s y + ∑ j : Fin 2, alongVector conn j s y • normal j f s y

abbrev Smooth (D : Set ℝ²) (f : ℝ → ℝ² → E) :=
  ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ D)

theorem fderiv_coordinates (f : ℝ² → E) (y v : ℝ²) :
    fderiv ℝ f y v = ∑ j : Fin 2, v j • fderiv ℝ f y (single j 1) := by
  have H := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at H
  conv_lhs => rw [← H]
  simp only [map_sum,map_smul]

theorem spatial_eq_param (f : ℝ → ℝ² → E) : spatial f = paramOp univ 1 f := by
  funext s y
  simp [spatial,paramOp]

theorem horizontal_eq (e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3))
    (f : ℝ → ℝ² → E) :
    horizontalDeriv e₁ e₂ f = horizontal (frameConnection e₁ e₂) f := by
  ext s y
  unfold horizontalDeriv horizontal spatial angularDeriv alongVector normal normalOp
  rw [fderiv_coordinates]
  simp only [Finset.smul_sum,smul_smul,neg_mul,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg,rotate]

theorem spatial_smooth {D : Set ℝ²} (hD : IsOpen D) {f : ℝ → ℝ² → E}
    (hf : Smooth D f) : Smooth D (spatial f) := by
  rw [spatial_eq_param]
  exact smooth_paramOp uniqueDiffOn_univ hD hf (1:ℝ)

theorem normal_smooth {D : Set ℝ²} (hD : IsOpen D) {f : ℝ → ℝ² → E}
    (hf : Smooth D f) (j : Fin 2) : Smooth D (normal j f) :=
  smooth_normalOp uniqueDiffOn_univ hD hf _

theorem normal_spatial {D : Set ℝ²} (hD : IsOpen D) {f : ℝ → ℝ² → E}
    (hf : Smooth D f) {y : ℝ²} (hy : y ∈ D) (s : ℝ) (j : Fin 2) :
    normal j (spatial f) s y = spatial (normal j f) s y := by
  rw [spatial_eq_param f,spatial_eq_param (normal j f)]
  exact normal_param_comm uniqueDiffOn_univ hD hf (mem_univ s) hy (1:ℝ) (single j 1)

theorem alongVector_smooth {D : Set ℝ²} {conn : ℝ → ℝ} (hconn : ContDiff ℝ ∞ conn) (j : Fin 2) :
    Smooth D (alongVector conn j) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ² ↦ rotate z j) := by
    fin_cases j <;> simp [rotate] <;> fun_prop
  change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ -conn p.1 * rotate p.2 j) (univ ×ˢ D)
  exact ((hconn.comp contDiff_fst).neg.mul (h.comp contDiff_snd)).contDiffOn

theorem horizontal_smooth {D : Set ℝ²} (hD : IsOpen D) {conn : ℝ → ℝ} (hconn : ContDiff ℝ ∞ conn)
    {f : ℝ → ℝ² → E} (hf : Smooth D f) : Smooth D (horizontal conn f) :=
  (spatial_smooth hD hf).add (ContDiffOn.sum (fun j _ ↦
    (alongVector_smooth hconn j).smul (normal_smooth hD hf j)))

theorem spatial_differentiable {D : Set ℝ²} {f : ℝ → ℝ² → E}
    (hf : Smooth D f) {y : ℝ²} (hy : y ∈ D) (s : ℝ) :
    DifferentiableAt ℝ (f · y) s :=
  (contDiffOn_univ.mp (smooth_section_right hf hy)).differentiable (by simp) s

theorem normal_differentiable {D : Set ℝ²} (hD : IsOpen D) {f : ℝ → ℝ² → E}
    (hf : Smooth D f) (s : ℝ) {y : ℝ²} (hy : y ∈ D) :
    DifferentiableAt ℝ (f s) y :=
  ((smooth_section_left hf (mem_univ s)).contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)

theorem horizontal_add {D : Set ℝ²} (hD : IsOpen D) {conn : ℝ → ℝ}
    {f g : ℝ → ℝ² → E} (hf : Smooth D f) (hg : Smooth D g)
    (s : ℝ) {y : ℝ²} (hy : y ∈ D) :
    horizontal conn (f+g) s y = horizontal conn f s y + horizontal conn g s y := by
  have hs : spatial (f+g) s y = spatial f s y + spatial g s y :=
    deriv_add (spatial_differentiable hf hy s) (spatial_differentiable hg hy s)
  have hn (j : Fin 2) : normal j (f+g) s y = normal j f s y + normal j g s y :=
    congrArg (fun A : ℝ² →L[ℝ] E ↦ A (single j 1))
      (fderiv_add (normal_differentiable hD hf s hy) (normal_differentiable hD hg s hy))
  simp only [horizontal,hs,hn,smul_add,Finset.sum_add_distrib]
  abel

theorem horizontal_sum {D : Set ℝ²} (hD : IsOpen D) {conn : ℝ → ℝ}
    {ι : Type} (I : Finset ι) {f : ι → ℝ → ℝ² → E} (hf : ∀ i ∈ I, Smooth D (f i))
    (s : ℝ) {y : ℝ²} (hy : y ∈ D) :
    horizontal conn (∑ i ∈ I, f i) s y = ∑ i ∈ I, horizontal conn (f i) s y := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [horizontal,spatial,normal,normalOp]
  | insert j I hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    rw [horizontal_add hD (hf j (Finset.mem_insert_self _ _))
      (by
        change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ (∑ i ∈ I, f i) p.1 p.2) (univ ×ˢ D)
        simp only [Finset.sum_apply]
        exact ContDiffOn.sum (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))) s hy]
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

theorem horizontal_smul {D : Set ℝ²} (hD : IsOpen D) {conn : ℝ → ℝ}
    {f : ℝ → ℝ² → E} {b : ℝ → ℝ² → ℝ} (hf : Smooth D f) (hb : Smooth D b)
    (s : ℝ) {y : ℝ²} (hy : y ∈ D) :
    horizontal conn (fun x z ↦ b x z • f x z) s y =
      horizontal conn b s y • f s y + b s y • horizontal conn f s y := by
  have hs : spatial (fun x z ↦ b x z • f x z) s y =
      b s y • spatial f s y + spatial b s y • f s y :=
    deriv_smul (spatial_differentiable hb hy s) (spatial_differentiable hf hy s)
  have hn (j : Fin 2) : normal j (fun x z ↦ b x z • f x z) s y =
      b s y • normal j f s y + normal j b s y • f s y :=
    congrArg (fun A : ℝ² →L[ℝ] E ↦ A (single j 1))
      (fderiv_smul (normal_differentiable hD hb s hy) (normal_differentiable hD hf s hy))
  simp only [horizontal,hs,hn,smul_add,Finset.sum_add_distrib,add_smul,Finset.sum_smul,
    Finset.smul_sum,smul_smul]
  simp only [mul_comm (alongVector conn _ _ _) (b _ _)]
  abel

theorem horizontal_square {D : Set ℝ²} (hD : IsOpen D) {conn : ℝ → ℝ} (hconn : ContDiff ℝ ∞ conn)
    {f : ℝ → ℝ² → ℂ} (hf : Smooth D f) (s : ℝ) {y : ℝ²} (hy : y ∈ D) :
    horizontal conn (horizontal conn f) s y =
      spatial (spatial f) s y +
        ∑ j : Fin 2, (2 * alongVector conn j s y) • spatial (normal j f) s y +
        ∑ j : Fin 2, ∑ l : Fin 2, (alongVector conn j s y * alongVector conn l s y) •
          normal j (normal l f) s y +
        ∑ j : Fin 2, horizontal conn (alongVector conn j) s y • normal j f s y := by
  let V (j : Fin 2) (x : ℝ) (z : ℝ²) := alongVector conn j x z • normal j f x z
  have hV (j : Fin 2) : Smooth D (V j) := (alongVector_smooth hconn j).smul (normal_smooth hD hf j)
  have he : horizontal conn f = spatial f + ∑ j : Fin 2, V j := by
    funext x z
    simp [horizontal,V]
  conv_lhs => rw [he]
  rw [horizontal_add hD (spatial_smooth hD hf)
    (by
      change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ (∑ j, V j) p.1 p.2) (univ ×ˢ D)
      simp only [Finset.sum_apply]
      exact ContDiffOn.sum (fun j _ ↦ hV j)) s hy,
    horizontal_sum hD _ (fun j _ ↦ hV j) s hy]
  have h (j : Fin 2) := horizontal_smul (conn := conn) hD (normal_smooth hD hf j)
    (alongVector_smooth hconn j) s hy
  simp only [V,h]
  conv_lhs =>
    enter [1]
    rw [horizontal]
  simp only [normal_spatial hD hf hy s]
  rw [Fin.sum_univ_two]
  simp only [horizontal,Fin.sum_univ_two,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end GPFilament.TubeOperator
