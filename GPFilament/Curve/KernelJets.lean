/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SymbolDerivatives

/-! # Finite-dimensional data for the spatial and offset derivatives of the normal kernels -/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Derivatives of the curve's velocity together with the first normal vector. -/
abbrev CurvePointJet (n : ℕ) := (Fin (n + 2) → ℝ³) × ℝ³

/-- Base, shifted and averaged chord jets, followed by speed, connection and offset. -/
abbrev KernelJet (n : ℕ) :=
  (CurvePointJet n × CurvePointJet n) × (Fin (n + 1) × Fin (n + 1) → ℝ³) × ℝ × ℝ × ℝ

def pointTangent {n : ℕ} (lam : ℝ) (u : CurvePointJet n) : ℝ³ := lam⁻¹ • u.1 0

def pointFrameSecond {n : ℕ} (lam : ℝ) (u : CurvePointJet n) : ℝ³ := Field.cross (pointTangent lam u) u.2

def pointCurvature {n : ℕ} (lam : ℝ) (u : CurvePointJet n) : ℝ² :=
  (lam^2)⁻¹ • readComponents u.2 (pointFrameSecond lam u) (u.1 1)

/-- The open set on which all the finite-dimensional kernel coefficients are smooth. -/
def kernelJetDomain (n : ℕ) : Set (KernelJet n) := {u | 0 < u.2.2.1 ∧ u.2.1 (0, 0) ≠ 0}

theorem isOpen_kernelJetDomain (n : ℕ) : IsOpen (kernelJetDomain n) := by
  have hl : IsOpen {u : KernelJet n | 0 < u.2.2.1} := isOpen_lt continuous_const (by fun_prop)
  have hq : IsOpen {u : KernelJet n | u.2.1 (0, 0) ≠ 0} := isOpen_ne.preimage (by fun_prop)
  exact hl.inter hq

def kernelJetData {n : ℕ} (u : KernelJet n) : Data :=
  let base := u.1.1
  let shifted := u.1.2
  let lam := u.2.2.1
  let a := u.2.2.2.1
  let h := u.2.2.2.2
  let e₂ := pointFrameSecond lam base
  let e₂h := pointFrameSecond lam shifted
  { offset := lam * h
    tangentBase := pointTangent lam base
    tangentShift := pointTangent lam shifted
    frameBase := columns base.2 e₂
    frameShift := (columns shifted.2 e₂h).comp (rotate (-a * h))
    projectBase := readComponents base.2 e₂
    chord := lam⁻¹ • u.2.1 (0, 0)
    curvatureShift := rotate (a * h) (pointCurvature lam shifted) }

def restrictPointJet {n : ℕ} (u : CurvePointJet (n + 1)) : CurvePointJet n :=
  (fun j => u.1 j.castSucc, u.2)

def pointJetDirection {n : ℕ} (lam a : ℝ) (u : CurvePointJet (n + 1)) : CurvePointJet n :=
  (fun j => u.1 j.succ, frameVelocity a (pointTangent lam u) (lam⁻¹ • u.1 1) u.2)

def restrictKernelJet {n : ℕ} (u : KernelJet (n + 1)) : KernelJet n :=
  ((restrictPointJet u.1.1, restrictPointJet u.1.2),
    (fun j => if (j.1 : ℕ) + j.2 ≤ n then u.2.1 (j.1.castSucc, j.2.castSucc) else 0), u.2.2)

/-- Differentiation in the curve parameter at fixed offset. -/
def kernelJetSpatialDirection {n : ℕ} (u : KernelJet (n + 1)) : KernelJet n :=
  ((pointJetDirection u.2.2.1 u.2.2.2.1 u.1.1, pointJetDirection u.2.2.1 u.2.2.2.1 u.1.2),
    (fun j => if (j.1 : ℕ) + j.2 ≤ n then u.2.1 (j.1.succ, j.2.castSucc) else 0), 0, 0, 0)

/-- Differentiation in the offset at fixed base point. -/
def kernelJetOffsetDirection {n : ℕ} (u : KernelJet (n + 1)) : KernelJet n :=
  ((0, pointJetDirection u.2.2.1 u.2.2.2.1 u.1.2),
    (fun j => if (j.1 : ℕ) + j.2 ≤ n then u.2.1 (j.1.castSucc, j.2.succ) else 0), 0, 0, 1)

theorem restrictKernelJet_mapsTo (n : ℕ) : MapsTo (@restrictKernelJet n) (kernelJetDomain (n + 1)) (kernelJetDomain n) := by
  intro u hu
  refine ⟨hu.1, ?_⟩
  have hn := hu.2
  simpa only [restrictKernelJet, Fin.val_zero, Fin.castSucc_zero, add_zero, zero_le, ite_eq_left] using hn

theorem restrictKernelJet_smooth (n : ℕ) : ContDiff ℝ ∞ (@restrictKernelJet n) := by
  have hm : ContDiff ℝ ∞ (fun u : KernelJet (n + 1) => fun j : Fin (n + 1) × Fin (n + 1) =>
      if (j.1 : ℕ) + j.2 ≤ n then u.2.1 (j.1.castSucc, j.2.castSucc) else 0) := by
    apply contDiff_pi.mpr
    intro j
    split <;> fun_prop
  have hr : ContDiff ℝ ∞ (fun u : KernelJet (n + 1) => (restrictPointJet u.1.1, restrictPointJet u.1.2)) := by
    unfold restrictPointJet
    fun_prop
  exact hr.prodMk (hm.prodMk (contDiff_snd.comp contDiff_snd))

theorem pointJetDirection_smooth (n : ℕ) : ContDiffOn ℝ ∞
    (fun p : ℝ × ℝ × CurvePointJet (n + 1) => pointJetDirection (n := n) p.1 p.2.1 p.2.2)
    {p : ℝ × ℝ × CurvePointJet (n + 1) | 0 < p.1} := by
  let S := ℝ × ℝ × CurvePointJet (n + 1)
  let U : Set S := {p | 0 < p.1}
  have hl : ContDiffOn ℝ ∞ (fun p : S => p.1⁻¹) U :=
    contDiff_fst.contDiffOn.inv (fun p hp => (show 0 < p.1 from hp).ne')
  have hp : ContDiff ℝ ∞ (fun p : S => p.2.2) := contDiff_snd.comp contDiff_snd
  have hp₁ : ContDiff ℝ ∞ (fun p : S => p.2.2.1) := contDiff_fst.comp hp
  have hv (j : Fin (n + 3)) : ContDiff ℝ ∞ (fun p : S => p.2.2.1 j) := (contDiff_pi.mp hp₁) j
  have ha : ContDiff ℝ ∞ (fun p : S => p.2.1) := contDiff_fst.comp contDiff_snd
  have hm : ContDiff ℝ ∞ (fun p : S => (p.2.2.2, p.2.1)) := (contDiff_snd.comp hp).prodMk ha
  let g (p : S) : (ℝ³ × ℝ³) × ℝ³ × ℝ := ((p.1⁻¹ • p.2.2.1 0, p.1⁻¹ • p.2.2.1 1), p.2.2.2, p.2.1)
  have hr : ContDiffOn ℝ ∞ g U :=
    ((hl.smul (hv 0).contDiffOn).prodMk (hl.smul (hv 1).contDiffOn)).prodMk hm.contDiffOn
  have hj : ContDiff ℝ ∞ (fun p : S => fun j : Fin (n + 2) => p.2.2.1 j.succ) :=
    contDiff_pi.mpr fun j => hv j.succ
  have hg : ContDiffOn ℝ ∞ ((fun p : (ℝ³ × ℝ³) × ℝ³ × ℝ => frameVelocity p.2.2 p.1.1 p.1.2 p.2.1) ∘ g) U :=
    frameVelocity_smooth.comp_contDiffOn hr
  unfold pointJetDirection pointTangent
  exact hj.contDiffOn.prodMk hg

theorem kernelJetSpatialDirection_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (@kernelJetSpatialDirection n) (kernelJetDomain (n + 1)) := by
  unfold kernelJetSpatialDirection
  let a (u : KernelJet (n + 1)) : ℝ × ℝ × CurvePointJet (n + 1) := (u.2.2.1, u.2.2.2.1, u.1.1)
  let b (u : KernelJet (n + 1)) : ℝ × ℝ × CurvePointJet (n + 1) := (u.2.2.1, u.2.2.2.1, u.1.2)
  have ha₀ : ContDiff ℝ ∞ a := by unfold a; fun_prop
  have hb₀ : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have ha : ContDiffOn ℝ ∞ (fun u : KernelJet (n + 1) => pointJetDirection u.2.2.1 u.2.2.2.1 u.1.1)
      (kernelJetDomain (n + 1)) := (pointJetDirection_smooth n).comp ha₀.contDiffOn (fun u hu => hu.1)
  have hb : ContDiffOn ℝ ∞ (fun u : KernelJet (n + 1) => pointJetDirection u.2.2.1 u.2.2.2.1 u.1.2)
      (kernelJetDomain (n + 1)) := (pointJetDirection_smooth n).comp hb₀.contDiffOn (fun u hu => hu.1)
  have hm : ContDiff ℝ ∞ (fun u : KernelJet (n + 1) => fun j : Fin (n + 1) × Fin (n + 1) =>
      if (j.1 : ℕ) + j.2 ≤ n then u.2.1 (j.1.succ, j.2.castSucc) else 0) := by
    apply contDiff_pi.mpr
    intro j
    split <;> fun_prop
  exact (ha.prodMk hb).prodMk (hm.contDiffOn.prodMk contDiffOn_const)

theorem kernelJetOffsetDirection_smooth (n : ℕ) :
    ContDiffOn ℝ ∞ (@kernelJetOffsetDirection n) (kernelJetDomain (n + 1)) := by
  unfold kernelJetOffsetDirection
  let b (u : KernelJet (n + 1)) : ℝ × ℝ × CurvePointJet (n + 1) := (u.2.2.1, u.2.2.2.1, u.1.2)
  have hb₀ : ContDiff ℝ ∞ b := by unfold b; fun_prop
  have hb : ContDiffOn ℝ ∞ (fun u : KernelJet (n + 1) => pointJetDirection u.2.2.1 u.2.2.2.1 u.1.2)
      (kernelJetDomain (n + 1)) := (pointJetDirection_smooth n).comp hb₀.contDiffOn (fun u hu => hu.1)
  have hm : ContDiff ℝ ∞ (fun u : KernelJet (n + 1) => fun j : Fin (n + 1) × Fin (n + 1) =>
      if (j.1 : ℕ) + j.2 ≤ n then u.2.1 (j.1.castSucc, j.2.succ) else 0) := by
    apply contDiff_pi.mpr
    intro j
    split <;> fun_prop
  exact (contDiffOn_const.prodMk hb).prodMk (hm.contDiffOn.prodMk contDiffOn_const)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def kernelSpatialDeriv {n : ℕ} (f : KernelJet n → F) (u : KernelJet (n + 1)) : F :=
  fderiv ℝ f (restrictKernelJet u) (kernelJetSpatialDirection u)

def kernelOffsetDeriv {n : ℕ} (f : KernelJet n → F) (u : KernelJet (n + 1)) : F :=
  fderiv ℝ f (restrictKernelJet u) (kernelJetOffsetDirection u)

theorem kernelSpatialDeriv_smooth {n : ℕ} {f : KernelJet n → F} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) :
    ContDiffOn ℝ ∞ (kernelSpatialDeriv f) (kernelJetDomain (n + 1)) :=
  ((hf.fderiv_of_isOpen (isOpen_kernelJetDomain n) (by simp)).comp
    (restrictKernelJet_smooth n).contDiffOn (restrictKernelJet_mapsTo n)).clm_apply (kernelJetSpatialDirection_smooth n)

theorem kernelOffsetDeriv_smooth {n : ℕ} {f : KernelJet n → F} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) :
    ContDiffOn ℝ ∞ (kernelOffsetDeriv f) (kernelJetDomain (n + 1)) :=
  ((hf.fderiv_of_isOpen (isOpen_kernelJetDomain n) (by simp)).comp
    (restrictKernelJet_smooth n).contDiffOn (restrictKernelJet_mapsTo n)).clm_apply (kernelJetOffsetDirection_smooth n)

private theorem average_base_hasDerivAt {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f) (j : ℕ) (s h : ℝ) :
    HasDerivAt (fun t => Field.average f j t h) (Field.average (deriv f) j s h) s := by
  let g (t r : ℝ) := r^j • f (t + r*h)
  have hd (t r : ℝ) : HasDerivAt (g · r) (r^j • deriv f (t + r*h)) t := by
    have h₀ : HasDerivAt (fun x => x + r*h) 1 t := (hasDerivAt_id t).add_const (r*h)
    have hs : HasDerivAt (fun x => f (x + r*h)) (deriv f (t + r*h)) t := by
      have hh := (hf.differentiable (by simp) (t + r*h)).hasDerivAt.scomp t h₀
      rw [one_smul] at hh
      exact hh
    exact hs.const_smul (r^j)
  have hc : Continuous (uncurry g) := by unfold g uncurry; fun_prop
  have hc' : Continuous (fun p : ℝ × ℝ => fderiv ℝ (g · p.2) p.1) := by
    simp_rw [(hd _ _).hasFDerivAt.fderiv]
    have hf' := (Field.smooth_deriv hf).continuous
    exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ³).continuous.comp (by fun_prop)
  have hi := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (univ_mem (f := 𝓝 s)) hc.continuousOn
    (fun r _ t _ => (hd t r).differentiableAt.differentiableWithinAt) hc'.continuousOn
  convert hi.hasDerivAt using 1
  · rfl
  · let A := ContinuousLinearMap.apply ℝ ℝ³ (1 : ℝ)
    change _ = A (∫ r in (0 : ℝ)..1, fderiv ℝ (g · r) s)
    have hi' : IntervalIntegrable (fun r => fderiv ℝ (g · r) s) MeasureTheory.volume 0 1 :=
      (hc'.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [← A.intervalIntegral_comp_comm hi']
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [(hd s r).hasFDerivAt.fderiv]
    simp [A]

def actualPointJet (n : ℕ) (Γ e₁ : ℝ → ℝ³) (s : ℝ) : CurvePointJet n :=
  (fun j => iteratedDeriv ((j : ℕ) + 1) Γ s, e₁ s)

def actualChordJet (n : ℕ) (Γ : ℝ → ℝ³) (s h : ℝ) (j : Fin (n + 1) × Fin (n + 1)) : ℝ³ :=
  if (j.1 : ℕ) + j.2 ≤ n then Field.average (iteratedDeriv ((j.1 : ℕ) + j.2 + 1) Γ) j.2 s h else 0

def actualKernelJet (n : ℕ) (lam a : ℝ) (Γ e₁ : ℝ → ℝ³) (s h : ℝ) : KernelJet n :=
  ((actualPointJet n Γ e₁ s, actualPointJet n Γ e₁ (s + h)), actualChordJet n Γ s h, lam, a, h)

theorem restrictKernelJet_actual (n : ℕ) (lam a : ℝ) (Γ e₁ : ℝ → ℝ³) (s h : ℝ) :
    restrictKernelJet (actualKernelJet (n + 1) lam a Γ e₁ s h) = actualKernelJet n lam a Γ e₁ s h := by
  unfold restrictKernelJet actualKernelJet
  congr 1
  apply Prod.ext
  · funext j
    simp only [actualChordJet, Fin.val_castSucc]
    split
    · rw [ite_eq_left (le_trans ‹_› (Nat.le_succ n))]
    · rfl
  · rfl

theorem actualKernelJet_mem_domain {n : ℕ} {lam a s h : ℝ} {Γ e₁ : ℝ → ℝ³} (hlam : 0 < lam)
    (hn : dividedDiff Γ s h ≠ 0) : actualKernelJet n lam a Γ e₁ s h ∈ kernelJetDomain n := by
  refine ⟨hlam, ?_⟩
  simpa only [actualKernelJet, actualChordJet, Fin.val_zero, add_zero, zero_add, zero_le, ite_eq_left,
    iteratedDeriv_one, Field.average, pow_zero, one_smul, dividedDiff] using hn

private theorem pointFrameSecond_actual {n : ℕ} {lam : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) : pointFrameSecond lam (actualPointJet n Γ e₁ s) = e₂ s := by
  have ht := cross_tangent_columns F s !₂[1, 0]
  simp only [pointFrameSecond, pointTangent, actualPointJet, Fin.val_zero, zero_add, iteratedDeriv_one]
  simpa only [columns_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, zero_smul,
    zero_add, add_zero, rotR_apply, neg_zero, framedTangent] using ht

private theorem pointCurvature_actual {n : ℕ} {lam : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedCurve lam Γ e₁ e₂) (s : ℝ) :
    pointCurvature lam (actualPointJet n Γ e₁ s) = normalCurvature lam Γ e₁ e₂ s := by
  rw [pointCurvature, pointFrameSecond_actual F]
  simp only [actualPointJet, Fin.val_one, iteratedDeriv_succ (n := 1), iteratedDeriv_one, readComponents_apply, normalCurvature]
  ext i
  fin_cases i <;> simp [div_eq_mul_inv, mul_comm]

theorem kernelJetData_actual {n : ℕ} {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (s h : ℝ) :
    kernelJetData (actualKernelJet n lam a Γ e₁ s h) = framedData lam a s Γ e₁ e₂ h := by
  unfold kernelJetData actualKernelJet
  dsimp only
  rw [pointFrameSecond_actual F.framed, pointFrameSecond_actual F.framed, pointCurvature_actual F.framed]
  simp only [
    pointTangent, actualPointJet, Fin.val_zero, zero_add, iteratedDeriv_one, parallelCurvature, parallelFrame,
    actualChordJet, add_zero, zero_le, ite_eq_left, Field.average, pow_zero, one_smul, dividedDiff,
    framedData, framedTangent]

theorem actualPointJet_hasDerivAt {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (n : ℕ) (s : ℝ) :
    HasDerivAt (actualPointJet n Γ e₁) (pointJetDirection lam a (actualPointJet (n + 1) Γ e₁ s)) s := by
  have hr : HasDerivAt (fun t : ℝ => fun j : Fin (n + 2) => iteratedDeriv ((j : ℕ) + 1) Γ t)
      (fun j => iteratedDeriv ((j : ℕ) + 1 + 1) Γ s) s := by
    apply hasDerivAt_pi.mpr
    intro j
    rw [iteratedDeriv_succ (n := (j : ℕ) + 1)]
    have hs := contDiffOn_univ.mp (smoothOn_iteratedDeriv isOpen_univ F.framed.smooth.contDiffOn ((j : ℕ) + 1))
    exact (hs.differentiable (by simp) s).hasDerivAt
  have ht : deriv (framedTangent lam Γ) s = lam⁻¹ • iteratedDeriv 2 Γ s := by
    have hd := (((Field.smooth_deriv F.framed.smooth).differentiable (by simp) s).hasDerivAt.const_smul lam⁻¹).deriv
    change deriv (framedTangent lam Γ) s = _ at hd
    rw [hd, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have he := hasDerivAt_frameVelocity F s
  rw [ht] at he
  unfold actualPointJet
  simpa only [pointJetDirection, pointTangent, Fin.val_zero, Fin.val_one, Fin.val_succ, zero_add,
    iteratedDeriv_one, framedTangent, Nat.reduceAdd] using hr.prodMk he

theorem actualChordJet_hasDerivAt_spatial {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ ∞ Γ) (n : ℕ) (s h : ℝ) :
    HasDerivAt (fun t => actualChordJet n Γ t h)
      (fun j => if (j.1 : ℕ) + j.2 ≤ n then actualChordJet (n + 1) Γ s h (j.1.succ, j.2.castSucc) else 0) s := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : (j.1 : ℕ) + j.2 ≤ n
  · have hj' : (j.1 : ℕ) + 1 + (j.2 : ℕ) ≤ n + 1 := by omega
    simp only [actualChordJet, hj, ite_eq_left, Fin.val_succ, Fin.val_castSucc, hj']
    rw [show (j.1 : ℕ) + 1 + (j.2 : ℕ) + 1 = (j.1 : ℕ) + j.2 + 1 + 1 by omega,
      iteratedDeriv_succ (n := (j.1 : ℕ) + j.2 + 1)]
    have hs := contDiffOn_univ.mp (smoothOn_iteratedDeriv isOpen_univ hΓ.contDiffOn ((j.1 : ℕ) + j.2 + 1))
    exact average_base_hasDerivAt hs (j.2 : ℕ) s h
  · simp only [actualChordJet, hj]
    exact hasDerivAt_const s 0

theorem actualChordJet_hasDerivAt_offset {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ ∞ Γ) (n : ℕ) (s h : ℝ) :
    HasDerivAt (fun t => actualChordJet n Γ s t)
      (fun j => if (j.1 : ℕ) + j.2 ≤ n then actualChordJet (n + 1) Γ s h (j.1.castSucc, j.2.succ) else 0) h := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : (j.1 : ℕ) + j.2 ≤ n
  · have hj' : (j.1 : ℕ) + ((j.2 : ℕ) + 1) ≤ n + 1 := by omega
    simp only [actualChordJet, hj, ite_eq_left, Fin.val_succ, Fin.val_castSucc, hj']
    rw [show (j.1 : ℕ) + ((j.2 : ℕ) + 1) + 1 = (j.1 : ℕ) + j.2 + 1 + 1 by omega,
      iteratedDeriv_succ (n := (j.1 : ℕ) + j.2 + 1)]
    have hs := contDiffOn_univ.mp (smoothOn_iteratedDeriv isOpen_univ hΓ.contDiffOn ((j.1 : ℕ) + j.2 + 1))
    exact Field.average_deriv hs (j.2 : ℕ) s h
  · simp only [actualChordJet, hj]
    exact hasDerivAt_const h 0

theorem actualKernelJet_hasDerivAt_spatial {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (n : ℕ) (s h : ℝ) :
    HasDerivAt (fun t => actualKernelJet n lam a Γ e₁ t h)
      (kernelJetSpatialDirection (actualKernelJet (n + 1) lam a Γ e₁ s h)) s := by
  have ht : HasDerivAt (fun t => t + h) 1 s := (hasDerivAt_id s).add_const h
  have h₀ := actualPointJet_hasDerivAt F n s
  have h₁ := (actualPointJet_hasDerivAt F n (s + h)).scomp s ht
  have h₂ := actualChordJet_hasDerivAt_spatial F.framed.smooth n s h
  have hd := (h₀.prodMk h₁).prodMk (h₂.prodMk ((hasDerivAt_const s lam).prodMk
    ((hasDerivAt_const s a).prodMk (hasDerivAt_const s h))))
  simpa only [Function.comp_def, one_smul, actualKernelJet, kernelJetSpatialDirection] using hd

theorem actualKernelJet_hasDerivAt_offset {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (n : ℕ) (s h : ℝ) :
    HasDerivAt (fun t => actualKernelJet n lam a Γ e₁ s t)
      (kernelJetOffsetDirection (actualKernelJet (n + 1) lam a Γ e₁ s h)) h := by
  have ht : HasDerivAt (fun t => s + t) 1 h := (hasDerivAt_id h).const_add s
  have h₀ := hasDerivAt_const h (actualPointJet n Γ e₁ s)
  have h₁ := (actualPointJet_hasDerivAt F n (s + h)).scomp h ht
  have h₂ := actualChordJet_hasDerivAt_offset F.framed.smooth n s h
  have hd := (h₀.prodMk h₁).prodMk (h₂.prodMk ((hasDerivAt_const h lam).prodMk
    ((hasDerivAt_const h a).prodMk (hasDerivAt_id h))))
  simpa only [Function.comp_def, one_smul, actualKernelJet, kernelJetOffsetDirection, id_eq] using hd

theorem kernelSpatialDeriv_actual {n : ℕ} {f : KernelJet n → F} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n))
    {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂) (s h : ℝ)
    (hQ : dividedDiff Γ s h ≠ 0) :
    kernelSpatialDeriv f (actualKernelJet (n + 1) lam a Γ e₁ s h) =
      deriv (fun s' => f (actualKernelJet n lam a Γ e₁ s' h)) s := by
  have hm := actualKernelJet_mem_domain (n := n) (a := a) (e₁ := e₁) F.framed.pos hQ
  have hd := (hf.differentiableOn (by simp) _ hm).differentiableAt ((isOpen_kernelJetDomain n).mem_nhds hm)
  rw [kernelSpatialDeriv, restrictKernelJet_actual]
  exact (hd.hasFDerivAt.comp_hasDerivAt s (actualKernelJet_hasDerivAt_spatial F n s h)).deriv.symm

theorem kernelOffsetDeriv_actual {n : ℕ} {f : KernelJet n → F} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n))
    {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂) (s h : ℝ)
    (hQ : dividedDiff Γ s h ≠ 0) :
    kernelOffsetDeriv f (actualKernelJet (n + 1) lam a Γ e₁ s h) =
      deriv (fun h' => f (actualKernelJet n lam a Γ e₁ s h')) h := by
  have hm := actualKernelJet_mem_domain (n := n) (a := a) (e₁ := e₁) F.framed.pos hQ
  have hd := (hf.differentiableOn (by simp) _ hm).differentiableAt ((isOpen_kernelJetDomain n).mem_nhds hm)
  rw [kernelOffsetDeriv, restrictKernelJet_actual]
  exact (hd.hasFDerivAt.comp_hasDerivAt h (actualKernelJet_hasDerivAt_offset F n s h)).deriv.symm

end GPFilament.NormalKernel
