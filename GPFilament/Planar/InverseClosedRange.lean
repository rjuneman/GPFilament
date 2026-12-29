/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import all Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Extend

/-! # Smooth maps into closed subspaces -/

@[expose] public section

open Set Filter Function Metric
open scoped ContDiff Topology

set_option autoImplicit false

noncomputable section

namespace GPFilament

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem derivative_mem_closedSubmodule (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    {U : Set P} {a : P} (ha : a ∈ U) (hu : UniqueDiffWithinAt ℝ U a)
    {f : P → F} (hf : MapsTo f U S) {L : P →L[ℝ] F} (hL : HasFDerivWithinAt f L U a) :
    ∀ v, L v ∈ S := by
  let T := S.comap L.toLinearMap
  have hc : IsClosed (T : Set P) := hS.preimage L.continuous
  have hs : Submodule.span ℝ (tangentConeAt ℝ U a) ≤ T := by
    refine Submodule.span_le.mpr (fun v hv => ?_)
    obtain ⟨ι, l, hl, c, d, _, hd, ht⟩ := exists_fun_of_mem_tangentConeAt (hL.mapsTo_tangent_cone hv)
    let _ := hl
    exact hS.mem_of_tendsto ht (hd.mono (fun j hj => by
      obtain ⟨p, hp, hpd⟩ := hj
      exact S.smul_mem (c j) (by
        have hmem : f a + d j ∈ S := hpd ▸ hf hp
        have hdiff := S.sub_mem hmem (hf ha)
        rw [add_comm, add_sub_cancel_right] at hdiff
        exact hdiff)))
  have hd : Dense (T : Set P) := hu.dense_tangentConeAt.mono hs
  intro v
  change v ∈ (T : Set P)
  rw [← hc.closure_eq]
  exact hd v

private theorem hasFDerivWithinAt_submodule {S : Submodule ℝ F} {U : Set P} {a : P} (ha : a ∈ U)
    {f : P → F} {g : P → S} (he : ∀ x ∈ U, (g x : F) = f x)
    {L : P →L[ℝ] F} (hL : HasFDerivWithinAt f L U a) (hm : ∀ v, L v ∈ S) :
    HasFDerivWithinAt g (L.codRestrict S hm) U a := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff] at hL ⊢
  intro ε hε
  filter_upwards [hL hε, self_mem_nhdsWithin] with b hb hbu
  change ‖(g b : F) - (g a : F) - L (b - a)‖ ≤ _
  rw [he b hbu, he a ha]
  exact hb

theorem contDiffOn_closedSubmodule (S : Submodule ℝ F) (hS : IsClosed (S : Set F))
    {U : Set P} (hu : UniqueDiffOn ℝ U) (n : ℕ) {f : P → F} {g : P → S}
    (hf : ContDiffOn ℝ n f U) (he : ∀ x ∈ U, (g x : F) = f x) :
    ContDiffOn ℝ n g U := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (Topology.IsInducing.continuousOn_iff Topology.IsInducing.subtypeVal).2 (hf.continuousOn.congr he)
  | succ n ih =>
    let T : Submodule ℝ (P →L[ℝ] F) := {
      carrier := {L | ∀ v, L v ∈ S}
      zero_mem' := fun v => S.zero_mem
      add_mem' := fun h k v => S.add_mem (h v) (k v)
      smul_mem' := fun c L h v => S.smul_mem c (h v) }
    have hT : IsClosed (T : Set (P →L[ℝ] F)) := by
      change IsClosed {L : P →L[ℝ] F | ∀ v, L v ∈ S}
      rw [show {L : P →L[ℝ] F | ∀ v, L v ∈ S} = ⋂ v : P, (fun L : P →L[ℝ] F => L v) ⁻¹' (S : Set F) by
        ext L; simp]
      exact isClosed_iInter fun v => hS.preimage (continuous_id.clm_apply continuous_const)
    let C₀ : T →ₗ[ℝ] (P →L[ℝ] S) :=
      { toFun := fun L => L.1.codRestrict S L.2
        map_add' := fun L M => by ext v; rfl
        map_smul' := fun c L => by ext v; rfl }
    have hC (L : ↥T) : ‖C₀ L‖ ≤ 1 * ‖L‖ := by
      rw [one_mul]
      change ‖L.1.codRestrict S L.2‖ ≤ ‖L.1‖
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
        L.1.le_opNorm v
    let C : T →L[ℝ] (P →L[ℝ] S) :=
      { toLinearMap := C₀, cont := AddMonoidHomClass.continuous_of_bound C₀ 1 hC }
    have hfd := hf.fderivWithin hu (by rw [Nat.cast_succ])
    have hd {x : P} (hx : x ∈ U) : HasFDerivWithinAt f (fderivWithin ℝ f U x) U x :=
      ((hf x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have hm (x : P) (hx : x ∈ U) : fderivWithin ℝ f U x ∈ T :=
      derivative_mem_closedSubmodule S hS hx (hu x hx)
        (fun y hy => he y hy ▸ (g y).2) (hd hx)
    classical
    let D (x : P) : T := if hx : x ∈ U then ⟨fderivWithin ℝ f U x, hm x hx⟩ else 0
    have hD (x : P) (hx : x ∈ U) : D x = ⟨fderivWithin ℝ f U x, hm x hx⟩ := by simp [D, hx]
    have hDs : ContDiffOn ℝ n D U :=
      ih T hT hfd (fun x hx => congrArg Subtype.val (hD x hx))
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    have hCs : ContDiff ℝ (n : ℕ∞ω) (fun v : ↥T => C v) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := ↥T) (F := P →L[ℝ] ↥S) C
    refine ⟨by simp, C ∘ D, hCs.comp_contDiffOn hDs, fun x hx => ?_⟩
    change HasFDerivWithinAt g (C (D x)) U x
    rw [hD x hx]
    exact hasFDerivWithinAt_submodule hx he (hd hx) (hm x hx)

end GPFilament
