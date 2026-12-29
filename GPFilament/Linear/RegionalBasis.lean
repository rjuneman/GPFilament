/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalCutoff
import Mathlib.Analysis.InnerProductSpace.Dual
import GPFilament.Inner.RelativePhaseNormal

/-! # The tangent-normal decomposition in the static form -/

@[expose] public noncomputable section

open Set Function Filter MeasureTheory InnerProductSpace ContinuousLinearMap GPFilament.Exterior
open scoped ContDiff InnerProductSpace Matrix Topology

namespace GPFilament.Regional

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem frame_pair (H : IsStaticBackground w K B t) (s : ℝ) (P Q : ℝ³ →L[ℝ] ℝ) :
    (∑ i, P (e i) * Q (e i)) = P (B.tangent t s) * Q (B.tangent t s) +
      (P (B.e₁ s t) * Q (B.e₁ s t) + P (B.e₂ s t) * Q (B.e₂ s t)) := by
  obtain ⟨p,hp⟩ := (toDual ℝ ℝ³).surjective P
  obtain ⟨q,hq⟩ := (toDual ℝ ℝ³).surjective Q
  have he (b : OrthonormalBasis (Fin 3) ℝ ℝ³) : (∑ i, P (b i) * Q (b i)) = ⟪p,q⟫_ℝ := by
    rw [← hp,← hq,← b.sum_inner_mul_inner p q]
    simp only [toDual_apply_apply,real_inner_comm q]
  have h₁ := he (EuclideanSpace.basisFun (Fin 3) ℝ)
  have h₂ := he (H.tube.framed.basis s)
  rw [← h₂] at h₁
  simp only [EuclideanSpace.basisFun_apply,H.tube.framed.basis_coe,Fin.sum_univ_three,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at h₁
  change _ = P (B.tangent t s) * Q (B.tangent t s) + P (B.e₁ s t) * Q (B.e₁ s t) +
    P (B.e₂ s t) * Q (B.e₂ s t) at h₁
  simpa only [Fin.sum_univ_three,add_assoc] using h₁

theorem frame_norm_sq (H : IsStaticBackground w K B t) (s : ℝ) (P : ℝ³ →L[ℝ] ℂ) :
    (∑ i, ‖P (e i)‖^2) = ‖P (B.tangent t s)‖^2 +
      (‖P (B.e₁ s t)‖^2 + ‖P (B.e₂ s t)‖^2) := by
  have hr := frame_pair H s (Complex.reCLM.comp P) (Complex.reCLM.comp P)
  have hi := frame_pair H s (Complex.imCLM.comp P) (Complex.imCLM.comp P)
  simp only [ContinuousLinearMap.comp_apply,Complex.reCLM_apply] at hr
  simp only [ContinuousLinearMap.comp_apply,Complex.imCLM_apply] at hi
  simp only [Fin.sum_univ_three] at hr hi ⊢
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  linarith only [hr,hi]

def slopeCLM (U : ℝ³ → ℂ) (x : ℝ³) (z : ℂ) : ℝ³ →L[ℝ] ℝ :=
  (‖U x‖^2)⁻¹ • (innerSL ℝ z).comp (fderiv ℝ U x)

def driftCLM (c : ℝ) (U : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (x : ℝ³) : ℝ³ →L[ℝ] ℝ :=
  (2:ℝ) • slopeCLM U x (Complex.I * U x) - c • innerSL ℝ (Y x)

@[simp] theorem slopeCLM_apply (U : ℝ³ → ℂ) (x v : ℝ³) (z : ℂ) :
    slopeCLM U x z v = ⟪z,fderiv ℝ U x v⟫_ℝ / ‖U x‖^2 := by
  simp only [slopeCLM,smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,smul_eq_mul,div_eq_mul_inv]
  ring

@[simp] theorem driftCLM_apply (c : ℝ) (U : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (x v : ℝ³) :
    driftCLM c U Y x v = phaseDrift c U Y x v := by
  simp only [driftCLM,sub_apply,smul_apply,slopeCLM_apply,innerSL_apply_apply,smul_eq_mul]
  rfl

theorem cutSpace_directions (H : IsStaticBackground w K B t)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) (hy₀ : 0 < ‖y‖) :
    let da := fderiv ℝ (aSpace B t) (B.point t s y)
    da (B.tangent t s) = 0 ∧
      da (B.e₁ s t) = deriv B.cut ‖y‖ * (y 0 / ‖y‖) ∧
      da (B.e₂ s t) = deriv B.cut ‖y‖ * (y 1 / ‖y‖) := by
  let da := fderiv ℝ (aSpace B t) (B.point t s y)
  let X := uncurry (B.point t)
  let A := tubeLinear (deriv (B.curve t) s + y 0 • deriv (B.e₁ · t) s + y 1 • deriv (B.e₂ · t) s)
    (B.e₁ s t) (B.e₂ s t)
  have hX : HasFDerivAt X A (s,y) := H.tube.framed.hasFDerivAt_tubePoint s y
  have hcomp := ((aSpace_smooth H).differentiable (by simp) (B.point t s y)).hasFDerivAt.comp (s,y) hX
  have he : aSpace B t ∘ X =ᶠ[𝓝 (s,y)] fun q : ℝ × ℝ² ↦ B.cut ‖q.2‖ := by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hy] with q hq
    exact congrArg B.cut (dist_point H q.1 hq)
  have hnorm := (RelativePhase.norm_hasFDeriv hy₀).comp (s,y)
    (snd ℝ ℝ ℝ²).hasFDerivAt
  have hcut := ((cut_smooth B).differentiable (by simp) ‖y‖).hasDerivAt.comp_hasFDerivAt (s,y) hnorm
  have hd (v : ℝ × ℝ²) : da (A v) = deriv B.cut ‖y‖ * (⟪y,v.2⟫_ℝ / ‖y‖) := by
    have H₀ := congrArg (fun l : (ℝ × ℝ²) →L[ℝ] ℝ ↦ l v)
      ((hcomp.congr_of_eventuallyEq he.symm).fderiv.symm.trans hcut.fderiv)
    simpa [Real.norm_eq_abs, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using H₀
  let σ := frameConnection (B.e₁ · t) (B.e₂ · t) s
  let J := !₂[-y 1,y 0]
  have htan : A (1,-σ • J) = (lam B t * tubeFactor (lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y) • B.tangent t s := by
    change tubeLinear _ _ _ _ = _
    rw [tubeLinear_apply,one_smul,H.tube.framed.tubeVelocity]
    change ((lam B t * tubeFactor (lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y) •
      B.tangent t s + (-(σ * y 1)) • B.e₁ s t + (σ * y 0) • B.e₂ s t) +
      (-σ * -y 1) • B.e₁ s t + (-σ * y 0) • B.e₂ s t = _
    module
  have htan₀ : 0 < lam B t * tubeFactor (lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y :=
    mul_pos H.tube.framed.pos ((by norm_num : (0:ℝ) < 1/2).trans_le (tubeFactor_bounds H.tube s hy.le).1)
  have horth : ⟪y,-σ • J⟫_ℝ = 0 := by
    rw [real_inner_smul_right,innerPlane]
    change -σ * (y 0 * -y 1 + y 1 * y 0) = 0
    ring
  have hz := hd (1,-σ • J)
  rw [htan,map_smul,horth,zero_div,mul_zero,smul_eq_mul] at hz
  have h₁ := hd (0,EuclideanSpace.single 0 1)
  have h₂ := hd (0,EuclideanSpace.single 1 1)
  refine ⟨(mul_eq_zero.mp hz).resolve_left htan₀.ne',?_,?_⟩
  · simpa [A,tubeLinear_apply,innerPlane,EuclideanSpace.single] using h₁
  · simpa [A,tubeLinear_apply,innerPlane,EuclideanSpace.single] using h₂

end GPFilament.Regional

end
