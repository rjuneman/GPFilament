/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.DividedDifference
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The kernel of the finite-part field as a smooth function -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

noncomputable section

namespace GPFilament.Field

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " w:75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp w)
local notation "P" => ℝ³ × ℝ³
local notation "J" => ℝ³ × ℝ³ × ℝ³

def cross : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  (LinearMap.mk₂ ℝ (fun x y : ℝ³ ↦ x ×ₑ y)
    (fun x y z ↦ by simp)
    (fun r x y ↦ by change WithLp.toLp 2 (crossProduct (WithLp.ofLp (r • x)) (WithLp.ofLp y)) = _; simp)
    (fun x y z ↦ by simp)
    (fun r x y ↦ by change WithLp.toLp 2 (crossProduct (WithLp.ofLp x) (WithLp.ofLp (r • y))) = _; simp)).toContinuousBilinearMap

@[simp] theorem cross_apply (x y : ℝ³) : cross x y = x ×ₑ y := rfl

theorem cross_self (x : ℝ³) : cross x x = 0 := by simp [cross_apply, _root_.cross_self]

theorem cross_flip (x y : ℝ³) : cross x y = -cross y x := by
  simp only [cross_apply, ← WithLp.toLp_neg]
  rw [cross_anticomm]

def sourceDomain : Set P := {p | p.1 ≠ 0}

theorem sourceDomain_open : IsOpen sourceDomain :=
  isOpen_compl_singleton.preimage continuous_fst

def source (p : P) : ℝ³ := (‖p.1‖^3)⁻¹ • cross p.1 p.2

theorem source_smooth : ContDiffOn ℝ ∞ source sourceDomain := by
  have hn := (contDiff_fst.contDiffOn (s := sourceDomain) (n := ∞)).norm ℝ fun _ h ↦ h
  exact ((hn.pow 3).inv fun _ h ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr h)).smul
    ((cross.contDiff.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn

set_option maxHeartbeats 800000 in
theorem source_deriv (p v : P) (hp : p ∈ sourceDomain) :
    fderiv ℝ source p v =
      (‖p.1‖^3)⁻¹ • (cross v.1 p.2 + cross p.1 v.2) -
      (3 * ⟪p.1, v.1⟫_ℝ * (‖p.1‖^5)⁻¹) • cross p.1 p.2 := by
  have hnorm := (hasFDerivAt_norm_rpow p.1 (p := 3) (by norm_num)).comp p
    (ContinuousLinearMap.fst ℝ ℝ³ ℝ³).hasFDerivAt
  have hn : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hpow := hnorm
  simp only [← show ∀ x : ℝ, x ^ (3 : ℕ) = x ^ (3 : ℝ) from fun x ↦ (Real.rpow_natCast x 3).symm] at hpow
  simp only [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at hpow
  have hx := (ContinuousLinearMap.fst ℝ ℝ³ ℝ³).hasFDerivAt (x := p)
  have hy := (ContinuousLinearMap.snd ℝ ℝ³ ℝ³).hasFDerivAt (x := p)
  have hi := (hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt p hpow
  have h := hi.smul ((cross.hasFDerivAt.comp p hx).clm_apply hy)
  have e : HasFDerivAt source _ p := h
  rw [e.fderiv]
  simp [sub_eq_add_neg, ← neg_smul]
  congr 1
  · abel
  · congr 1
    field_simp

def jetDomain : Set J := {p | p.1 ≠ 0}

def jetValue (p : J) : P := (p.1, p.2.1)

def jetOffset (p : J) : P := p.2

def offsetSource (p : J) : ℝ³ := fderiv ℝ source (jetValue p) (jetOffset p)

theorem jetDomain_open : IsOpen jetDomain := isOpen_compl_singleton.preimage continuous_fst

theorem offsetSource_smooth : ContDiffOn ℝ ∞ offsetSource jetDomain := by
  have hv : ContDiff ℝ ∞ jetValue := by unfold jetValue; fun_prop
  have ho : ContDiff ℝ ∞ jetOffset := contDiff_snd
  have h : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ source (jetValue x)) jetDomain :=
    (source_smooth.fderiv_of_isOpen sourceDomain_open (by simp)).comp hv.contDiffOn (fun _ h ↦ h)
  exact h.clm_apply ho.contDiffOn

theorem offsetSource_deriv (p v : J) (hp : p ∈ jetDomain) :
    fderiv ℝ offsetSource p v =
      fderiv ℝ (fderiv ℝ source) (jetValue p) (jetOffset p) (jetValue v) +
      fderiv ℝ source (jetValue p) (jetOffset v) := by
  let V : J →L[ℝ] P := (ContinuousLinearMap.fst ℝ ℝ³ P).prod
    ((ContinuousLinearMap.fst ℝ ℝ³ ℝ³).comp (ContinuousLinearMap.snd ℝ ℝ³ P))
  let D := ContinuousLinearMap.snd ℝ ℝ³ P
  have hs := source_smooth.contDiffAt (sourceDomain_open.mem_nhds (show jetValue p ∈ sourceDomain from hp))
  have hd := (hs.fderiv_right (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiableAt (by simp)
  have h := (hd.hasFDerivAt.comp p V.hasFDerivAt).clm_apply (D.hasFDerivAt (x := p))
  change HasFDerivAt offsetSource _ p at h
  rw [h.fderiv]
  change fderiv ℝ source (jetValue p) (jetOffset v) +
      fderiv ℝ (fderiv ℝ source) (jetValue p) (jetValue v) (jetOffset p) = _
  rw [add_comm, hs.isSymmSndFDerivAt (by simp) (jetValue v) (jetOffset p)]

end GPFilament.Field
