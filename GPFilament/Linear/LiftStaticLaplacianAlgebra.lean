/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticTubeOperator

/-! # The Jacobi commutator in the normal and tangential directions -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Laplacian Topology

namespace GPFilament.LiftStatic

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The tube Laplacian written as two normal squares, the curvature drift and the tangential square. -/
def tubeLaplacian (B : FilamentData) (t : ℝ) (f : Q → E) (p : Q) : E :=
  (∑ i : Fin 2, along (vertical (en i)) (along (vertical (en i)) f) p) +
    along (curvatureDirection B t) f p + along (tangentDirection B t) (along (tangentDirection B t) f) p

theorem along_congr_nhds {p : Q} {f g : Q → E} {X : Q → Q}
    (h : f =ᶠ[𝓝 p] g) : along X f p = along X g p :=
  congrArg (fun A : Q →L[ℝ] E ↦ A (X p)) h.fderiv_eq

theorem along_eventuallyEq {p : Q} {f g : Q → E} {X : Q → Q}
    (h : f =ᶠ[𝓝 p] g) : along X f =ᶠ[𝓝 p] along X g := by
  have he : ∀ᶠ z in 𝓝 p, f =ᶠ[𝓝 z] g := eventually_eventually_nhds.mpr h
  exact he.mono fun _ hz ↦ along_congr_nhds hz

theorem tubeLaplacian_congr {B : FilamentData} {t : ℝ} {p : Q} {f g : Q → E}
    (h : f =ᶠ[𝓝 p] g) : tubeLaplacian B t f p = tubeLaplacian B t g p := by
  unfold tubeLaplacian
  rw [along_congr_nhds (X := curvatureDirection B t) h,
    along_congr_nhds (X := tangentDirection B t) (along_eventuallyEq h)]
  congr 2
  exact Finset.sum_congr rfl fun _ _ ↦ along_congr_nhds (along_eventuallyEq h)

theorem normal_laplacian_eq {f : Q → E} {s : ℝ} {y : ℝ²}
    (hf : ContDiffAt ℝ ∞ f (s,y)) :
    (Δ (fun z ↦ f (s,z))) y =
      ∑ i : Fin 2, along (vertical (en i)) (along (vertical (en i)) f) (s,y) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [EuclideanSpace.basisFun_apply,iteratedFDeriv_two_apply]
  have hN := along_smooth (X := vertical (en i)) contDiffAt_const hf
  have hv : along (vertical (en i)) (along (vertical (en i)) f) (s,y) =
      fderiv ℝ (fun z ↦ along (vertical (en i)) f (s,z)) y (en i) := by
    exact along_vertical_eq (g := fun s y ↦ along (vertical (en i)) f (s,y)) (p := (s,y)) _
      (hN.differentiableAt (by simp))
  rw [hv]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have hmap : Tendsto (fun z : ℝ² ↦ (s,z)) (𝓝 y) (𝓝 (s,y)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have he : (fun z ↦ along (vertical (en i)) f (s,z)) =ᶠ[𝓝 y]
      fun z ↦ fderiv ℝ (fun z' ↦ f (s,z')) z (en i) := by
    filter_upwards [hmap.eventually ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by norm_num))] with z hz
    exact along_vertical_eq (g := fun s y ↦ f (s,y)) (p := (s,z)) _ (hz.differentiableAt (by norm_num))
  rw [he.fderiv_eq]
  let S := (ContinuousLinearMap.apply ℝ E) (en i)
  have hc : ContDiffAt ℝ ∞ (fun z ↦ f (s,z)) y :=
    hf.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hD := ((hc.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have heD := (S.hasFDerivAt.comp y hD).fderiv
  exact (congrArg (fun L : ℝ² →L[ℝ] E ↦ L (en i)) heD).symm

theorem tubeLaplacian_eq {w K B t} (H : IsStaticBackground w K B t) {p : Q}
    (hp : ‖p.2‖ < Regional.radius B) {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) :
    (Δ f) (B.point t p.1 p.2) = tubeLaplacian B t (f ∘ uncurry (B.point t)) p := by
  have hg := hf.comp (Regional.point_smooth H)
  have h := tube_laplacian_eq H hp hf
  change _ = (Δ (fun z ↦ (f ∘ uncurry (B.point t)) (p.1,z))) p.2 + _ + _ at h
  rw [normal_laplacian_eq (s := p.1) (y := p.2) hg.contDiffAt] at h
  exact h

theorem tubeLaplacian_normal_comm {B : FilamentData} {t : ℝ} {f : Q → E} {p : Q} {v : ℝ²}
    (hf : ContDiffAt ℝ ∞ f p) (hC : ContDiffAt ℝ ∞ (curvatureDirection B t) p)
    (hT : ContDiffAt ℝ ∞ (tangentDirection B t) p) :
    let N := vertical v
    let T := tangentDirection B t
    let R := directionBracket N T
    along N (tubeLaplacian B t f) p - tubeLaplacian B t (along N f) p =
      along (directionBracket N (curvatureDirection B t)) f p +
        along R (along T f) p + along T (along R f) p := by
  intro N T R
  let C := curvatureDirection B t
  let S (i : Fin 2) := vertical (en i)
  have hN : ContDiffAt ℝ ∞ N p := contDiffAt_const
  have hS (i : Fin 2) : ContDiffAt ℝ ∞ (S i) p := contDiffAt_const
  have hh (i : Fin 2) :
      along N (along (S i) (along (S i) f)) p =
        along (S i) (along (S i) (along N f)) p := by
    have hc : directionBracket N (S i) = 0 := by
      funext x
      unfold directionBracket along N S vertical
      simp
    have hh := along_square_comm hN (hS i) hf
    rw [hc] at hh
    have hz : along (0 : Q → Q) f = 0 := by
      funext q
      simp [along]
    rw [hz] at hh
    have hz' : along (S i) (0 : Q → E) p = 0 := by unfold along; simp
    have hz'' : along (0 : Q → Q) (along (S i) f) p = 0 := by simp [along]
    rw [hz',hz'',add_zero] at hh
    exact sub_eq_zero.mp hh
  have hCeq : along N (along C f) p =
      along C (along N f) p + along (directionBracket N C) f p := by
    have h := along_comm (hN.differentiableAt (by simp)) (hC.differentiableAt (by simp))
      (hf.of_le (by simp))
    exact (eq_add_of_sub_eq h).trans (add_comm _ _)
  have hTeq : along N (along T (along T f)) p =
      along T (along T (along N f)) p +
        (along R (along T f) p + along T (along R f) p) :=
    (eq_add_of_sub_eq (along_square_comm hN hT hf)).trans (add_comm _ _)
  have ha {g h : Q → E} (hg : ContDiffAt ℝ ∞ g p) (hh : ContDiffAt ℝ ∞ h p) :
      along N (fun x ↦ g x + h x) p = along N g p + along N h p := by
    exact congrArg (fun A : Q →L[ℝ] E ↦ A (N p))
      (fderiv_fun_add (hg.differentiableAt (by simp)) (hh.differentiableAt (by simp)))
  have hF (i : Fin 2) := along_smooth (hS i) (along_smooth (hS i) hf)
  have he : along N (tubeLaplacian B t f) p =
      along N (along (S 0) (along (S 0) f)) p +
        along N (along (S 1) (along (S 1) f)) p +
        along N (along C f) p + along N (along T (along T f)) p := by
    unfold tubeLaplacian
    simp only [Fin.sum_univ_two]
    exact (ha (((hF 0).add (hF 1)).add (along_smooth hC hf)) (along_smooth hT (along_smooth hT hf))).trans
      (by rw [ha ((hF 0).add (hF 1)) (along_smooth hC hf),ha (hF 0) (hF 1)])
  rw [he,hh 0,hh 1,hCeq,hTeq]
  unfold tubeLaplacian
  simp only [Fin.sum_univ_two]
  change ((along (S 0) (along (S 0) (along N f)) p + along (S 1) (along (S 1) (along N f)) p) +
    (along C (along N f) p + along (directionBracket N C) f p) +
      (along T (along T (along N f)) p + (along R (along T f) p + along T (along R f) p))) - _ = _
  abel

end GPFilament.LiftStatic

end
