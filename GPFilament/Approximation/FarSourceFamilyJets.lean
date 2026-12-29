/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarSourceFamilyDirections
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # The chain and product rules for parameter jets of slab families -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.FarSourceFamily

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {V : Set P} {T : ℝ} {f g : P → ℝ³ → ℝ → ℝ}

theorem jet_congr {p : P} (hp : p ∈ V) (j : ℕ) (u : Fin j → P)
    (h : ∀ p ∈ V, ∀ x, ∀ t ∈ Icc 0 T, f p x t = g p x t)
    (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V f j u p x t = paramJet V g j u p x t :=
  congrArg (fun A : P [×j]→L[ℝ] ℝ ↦ A u)
    ((show EqOn (fun p ↦ f p x t) (fun p ↦ g p x t) V from
      fun p hp ↦ h p hp x t ht).iteratedFDerivWithin j hp)

theorem jet_add (hV : IsOpen V) (hf : IsSmoothSlabFamily V T f) (hg : IsSmoothSlabFamily V T g)
    {p : P} (hp : p ∈ V) (j : ℕ) (u : Fin j → P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V (f + g) j u p x t = paramJet V f j u p x t + paramJet V g j u p x t := by
  have hh := iteratedFDerivWithin_add_apply (i := j)
    ((hf.parameter x ht p hp).of_le (by simp))
    ((hg.parameter x ht p hp).of_le (by simp)) hV.uniqueDiffOn hp
  exact congrArg (fun A : P [×j]→L[ℝ] ℝ ↦ A u) hh

theorem jet_scale (hV : IsOpen V) (hf : IsSmoothSlabFamily V T f)
    {p : P} (hp : p ∈ V) (j : ℕ) (u : Fin j → P) (c : ℝ) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V (c • f) j u p x t = c * paramJet V f j u p x t := by
  have hh := iteratedFDerivWithin_const_smul_apply (i := j) (a := c)
    ((hf.parameter x ht p hp).of_le (by simp)) hV.uniqueDiffOn hp
  exact congrArg (fun A : P [×j]→L[ℝ] ℝ ↦ A u) hh

def pdir (V : Set P) (f : P → ℝ³ → ℝ → ℝ) (h : P) (p : P) (x : ℝ³) (t : ℝ) : ℝ :=
  fderivWithin ℝ (fun a ↦ f a x t) V p h

theorem pdir_smooth (hV : IsOpen V) (hT : 0 < T) (hf : IsSmoothSlabFamily V T f) (h : P) :
    IsSmoothSlabFamily V T (pdir V f h) := by
  have hh := hf.paramJet hV.uniqueDiffOn hT 1 ![h]
  refine hh.congr fun z hz ↦ ?_
  unfold pdir paramJet
  rw [iteratedFDerivWithin_one_apply (hV.uniqueDiffOn z.1 hz.1)]
  rfl

theorem jet_pdir (hV : IsOpen V) (hf : IsSmoothSlabFamily V T f)
    {p : P} (hp : p ∈ V) (j : ℕ) (u : Fin (j+1) → P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    paramJet V f (j+1) u p x t =
      paramJet V (pdir V f (u (Fin.last j))) j (Fin.init u) p x t := by
  let L : (P →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (u (Fin.last j))
  have hd : ContDiffWithinAt ℝ (j : ℕ∞ω)
      (fun a ↦ fderivWithin ℝ (fun b ↦ f b x t) V a) V p :=
    ((hf.parameter x ht).fderivWithin hV.uniqueDiffOn (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
      p hp).of_le (by simp)
  have he := L.iteratedFDerivWithin_comp_left hd hV.uniqueDiffOn hp le_rfl
  change iteratedFDerivWithin ℝ j (fun a ↦ pdir V f (u (Fin.last j)) a x t) V p =
    _ at he
  unfold paramJet
  rw [he,iteratedFDerivWithin_succ_apply_right hV.uniqueDiffOn hp]
  rfl

theorem pdir_mul (hV : IsOpen V) (hf : IsSmoothSlabFamily V T f) (hg : IsSmoothSlabFamily V T g)
    {p : P} (hp : p ∈ V) (h : P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pdir V (f*g) h p x t = (pdir V f h*g + f*pdir V g h) p x t := by
  have ha := ((hf.parameter x ht p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hb := ((hg.parameter x ht p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hh := (ha.mul' hb).fderivWithin (hV.uniqueDiffOn p hp)
  change fderivWithin ℝ (fun z ↦ f z x t * g z x t) V p = _ at hh
  unfold pdir
  change (fderivWithin ℝ (fun z ↦ f z x t * g z x t) V p) h = _
  rw [hh]
  simp [mul_comm,add_comm]

theorem pdir_comp (hV : IsOpen V) (hf : IsSmoothSlabFamily V T f) {g g' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x)
    {p : P} (hp : p ∈ V) (h : P) (x : ℝ³) {t : ℝ} (ht : t ∈ Icc 0 T) :
    pdir V (fun p x t ↦ g (f p x t)) h p x t = g' (f p x t) * pdir V f h p x t := by
  have hd := ((hf.parameter x ht p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hh := ((hg (f p x t)).hasFDerivAt.comp_hasFDerivWithinAt p hd).fderivWithin (hV.uniqueDiffOn p hp)
  change fderivWithin ℝ (fun z ↦ g (f z x t)) V p = _ at hh
  unfold pdir
  rw [hh]
  simp [ContinuousLinearMap.toSpanSingleton_apply,mul_comm]

end GPFilament.FarSourceFamily

end
