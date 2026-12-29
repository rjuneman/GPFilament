/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingOperator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The chain rule for the density of the moving form -/

@[expose] public noncomputable section

open MeasureTheory Set Function InnerProductSpace
open scoped ContDiff

namespace GPFilament.Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

/-- The diagonal density expressed in the value and the three first derivatives of the field. -/
def diagonal (c : ℝ) (V z : ℂ) (y : Fin 3 → ℝ) (θ : ℝ) (g : Fin 3 → ℂ) : ℝ :=
  (∑ i, ⟪g i,g i⟫_ℝ) + (⟪V,V⟫_ℝ - 1) * ⟪z,z⟫_ℝ + 2 * ⟪V,z⟫_ℝ ^ 2 -
  c * (∑ i, y i * ⟪Complex.I * z,g i⟫_ℝ) + c * θ * ⟪z,z⟫_ℝ

/-- The differential of `diagonal`, evaluated on derivatives of its arguments. -/
def diagonalRate (c : ℝ) (V z V' z' : ℂ) (y y' : Fin 3 → ℝ) (θ θ' : ℝ)
    (g g' : Fin 3 → ℂ) : ℝ :=
  2 * (∑ i, ⟪g i,g' i⟫_ℝ) + (2 * ⟪V,V'⟫_ℝ + c * θ') * ⟪z,z⟫_ℝ +
  (2 * (⟪V,V⟫_ℝ - 1) + 2 * c * θ) * ⟪z,z'⟫_ℝ +
  4 * (⟪V,z⟫_ℝ * (⟪V',z⟫_ℝ + ⟪V,z'⟫_ℝ)) - c * (∑ i,
    (y' i * ⟪Complex.I * z,g i⟫_ℝ + y i * (⟪Complex.I * z',g i⟫_ℝ + ⟪Complex.I * z,g' i⟫_ℝ)))

theorem density_eq_diagonal (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h : ℝ³ → ℂ)
    (x : ℝ³) : movingDensity c V Y θ h h x =
      diagonal c (V x) (h x) (Y x) (θ x) (fun i ↦ dx i h x) := by
  have ha := along_eq_sum (fderiv ℝ h x) (Y x)
  simp only [diagonal,movingDensity,dx,real_inner_self_eq_norm_sq,ha,Fin.sum_univ_three]
  simp only [inner_add_right,real_inner_smul_right]
  ring

theorem diagonal_hasDeriv {c : ℝ} {S : Set ℝ} {t : ℝ} {V z : ℝ → ℂ} {V' z' : ℂ}
    {y : Fin 3 → ℝ → ℝ} {y' : Fin 3 → ℝ} {θ : ℝ → ℝ} {θ' : ℝ}
    {g : Fin 3 → ℝ → ℂ} {g' : Fin 3 → ℂ}
    (hV : HasDerivWithinAt V V' S t) (hz : HasDerivWithinAt z z' S t)
    (hy : ∀ i, HasDerivWithinAt (y i) (y' i) S t) (hθ : HasDerivWithinAt θ θ' S t)
    (hg : ∀ i, HasDerivWithinAt (g i) (g' i) S t) :
    HasDerivWithinAt (fun r ↦ diagonal c (V r) (z r) (fun i ↦ y i r) (θ r) (fun i ↦ g i r))
      (diagonalRate c (V t) (z t) V' z' (fun i ↦ y i t) y' (θ t) θ' (fun i ↦ g i t) g') S t := by
  have hkin := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
    (fun i _ ↦ (hg i).inner ℝ (hg i))
  have hap := ((hV.inner ℝ hV).sub_const 1).mul (hz.inner ℝ hz)
  have hrank := ((hV.inner ℝ hz).fun_pow 2).const_mul 2
  have hcur := (HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
    (fun i _ ↦ (hy i).mul ((hz.const_mul Complex.I).inner ℝ (hg i)))).const_mul c
  have hphase := (hθ.mul (hz.inner ℝ hz)).const_mul c
  have hd := (((hkin.add hap).add hrank).sub hcur).add hphase
  convert hd using 1
  · funext r
    simp only [diagonal,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    rw [mul_assoc c]
  · simp only [diagonalRate,Fin.sum_univ_three,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    simp only [real_inner_complex]
    ring

theorem dx_as_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ³ → E}
    (hf : Differentiable ℝ f) (i : Fin 3) (x : ℝ³) :
    HasDerivAt (fun r : ℝ ↦ f (x + r • e i)) (dx i f x) 0 := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • e i) (e i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e i)).const_add x
  have hd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • e i) := by
    simpa only [zero_smul,add_zero] using (hf x).hasFDerivAt
  exact hd.comp_hasDerivAt 0 hline

theorem dx_diagonal {c : ℝ} {V : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} {θ : ℝ³ → ℝ} {h : ℝ³ → ℂ}
    (hV : Differentiable ℝ V) (hY : Differentiable ℝ Y) (hθ : Differentiable ℝ θ)
    (hh : ContDiff ℝ ∞ h) (i : Fin 3) (x : ℝ³) :
    dx i (movingDensity c V Y θ h h) x = diagonalRate c (V x) (h x) (dx i V x) (dx i h x)
      (Y x) (fun j ↦ dx i (fun x ↦ Y x j) x) (θ x) (dx i θ x) (fun j ↦ dx j h x)
      (fun j ↦ dx i (dx j h) x) := by
  have hs : Differentiable ℝ (movingDensity c V Y θ h h) := by
    change Differentiable ℝ (fun x ↦ movingDensity c V Y θ h h x)
    have hd := hh.differentiable (by simp)
    have hg (j : Fin 3) := (smooth_dx hh j).differentiable (by simp)
    have hYj (j : Fin 3) : Differentiable ℝ (fun x ↦ Y x j) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiable.comp hY
    simp_rw [density_eq_diagonal,diagonal,real_inner_complex]
    fun_prop (disch := assumption)
  have h₁ := dx_as_deriv hs i x
  have h₂ := diagonal_hasDeriv (c := c) (S := univ) (dx_as_deriv hV i x).hasDerivWithinAt
    (dx_as_deriv (hh.differentiable (by simp)) i x).hasDerivWithinAt
    (fun j ↦ (dx_as_deriv ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiable.comp hY)
      i x).hasDerivWithinAt)
    (dx_as_deriv hθ i x).hasDerivWithinAt
    (fun j ↦ (dx_as_deriv ((smooth_dx hh j).differentiable (by simp)) i x).hasDerivWithinAt)
  have h₃ := (hasDerivWithinAt_univ.mp h₂).deriv
  simp only [zero_smul,add_zero] at h₃
  have he : deriv (fun r : ℝ ↦ diagonal c (V (x + r • e i)) (h (x + r • e i))
      (Y (x + r • e i)) (θ (x + r • e i)) (fun j ↦ dx j h (x + r • e i))) 0 = _ := h₃
  simp_rw [← density_eq_diagonal] at he
  exact h₁.deriv.symm.trans he

theorem dx_comm {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : ℝ³) :
    dx i (dx j f) x = dx j (dx i f) x := by
  have H (k : Fin 3) : fderiv ℝ (fun y ↦ fderiv ℝ f y (e k)) x =
      (ContinuousLinearMap.apply ℝ ℂ (e k)).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ ℂ (e k)).hasFDerivAt.comp x
    (((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x).hasFDerivAt).fderiv
  unfold dx
  rw [H j,H i]
  exact ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq _ _

end GPFilament.Moving
