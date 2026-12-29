/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CurveStepBounds
import GPFilament.Approximation.MotionFamilyUniform
import GPFilament.Approximation.MotionFamilySolve
public import GPFilament.Approximation.MotionFamilyPath
import GPFilament.Curve.Inverse
import GPFilament.Curve.CurveMapMain
import GPFilament.Curve.CurveMapField

/-! # The common linear increment used in the estimates at every order -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.CurveStep

open ModulationTime MotionFamily CurveMap PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
abbrev State := ℝ² × ℝ

abbrev PeriodicState (L T : ℝ) (u : ℝ → ℝ → State) : Prop :=
  ∀ t ∈ Icc 0 T, Periodic (u · t) L ∧ ∀ s, (u s t).2 = (u 0 t).2

structure SmoothState (L T : ℝ) (u : ℝ → ℝ → State) : Prop where
  smooth : ContDiffOn ℝ ∞ (uncurry u) (Slab T)
  periodic : PeriodicState L T u

def chartJet (L δ 𝔠 : ℝ) (b : Background) (u : ℝ → State) :
    C(AddCircle L,StateJet × BackgroundJet) :=
  toCircle L fun s ↦ (stateJet (fun x ↦ (u x).1) (u 0).2 s,backgroundJet b δ 𝔠 s)

def directionJet (L : ℝ) (u : ℝ → State) : C(AddCircle L,StateJet × BackgroundJet) :=
  toCircle L fun s ↦ (stateJet (fun x ↦ (u x).1) (u 0).2 s,0)

structure LinearIncrement (L T δ 𝔠 : ℝ)
    (𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)) (b : ℝ → Background)
    (u F g : ℝ → ℝ → State) : Prop where
  state : SmoothState L T g
  initial : ∀ s, g s 0 = 0
  equation : ∀ t ∈ Icc 0 T, ∀ s, derivWithin (g s) (Icc 0 T) t =
    fderiv ℝ 𝔾 (chartJet L δ 𝔠 (b t) (u · t)) (directionJet L (g · t)) (s : AddCircle L) + F s t

abbrev SmoothState.packed {L T : ℝ} {u : ℝ → ℝ → State} (h : SmoothState L T u) : graphSpace L T :=
  ofPath u h.smooth h.periodic

theorem packed_at {L T : ℝ} {u : ℝ → ℝ → State} (h : SmoothState L T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    (graphOf h.packed t s,meanOf h.packed t) = u s t := by
  rw [← split_graph]
  exact (congrArg split (ofPath_apply (L := L) (hs := h.smooth) (hf := h.periodic) s ht)).trans
    (split.apply_symm_apply _)

private theorem packed_rate {L T : ℝ} (hT : 0 < T) {u : ℝ → ℝ → State} (h : SmoothState L T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    rateOf h.packed t s = derivWithin (u s) (Icc 0 T) t := by
  let V := Icc (0:ℝ) T
  have he : EqOn (fun τ ↦ (graphOf h.packed τ s,meanOf h.packed τ)) (u s) V :=
    fun τ hτ ↦ packed_at h hτ s
  have hd := ((time_slice h.smooth s).differentiableOn (by simp) _ ht).hasDerivWithinAt
  have hd' := hd.congr_of_mem (fun τ hτ ↦ he hτ) ht
  have hf := (fst ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd'
  have hg := (snd ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd'
  exact Prod.ext (hf.derivWithin (uniqueDiffOn_Icc hT t ht)) (hg.derivWithin (uniqueDiffOn_Icc hT t ht))

private theorem increment_data {L T : ℝ} [Fact (0 < L)] {hT : 0 < T} (J : Setup (L := L) hT)
    {u F g : ℝ → ℝ → State} (hu : SmoothState L T u) (hF : SmoothState L T F)
    (hus : graphSeminorm Fact.out hT 0 hu.packed ≤ J.r) {δ 𝔠 : ℝ}
    (hδ : δ ∈ Icc (0:ℝ) 1) (h𝔠 : |𝔠| ≤ J.c₀) (hg : LinearIncrement L T δ 𝔠 J.G J.b u F g) :
    J.firstDerivative hδ h𝔠 hu.packed hg.state.packed = sourceData hF.packed := by
  let z := hu.packed
  let w := hg.state.packed
  let d := J.firstDerivative hδ h𝔠 z w
  have hD := J.derivative_spec hδ h𝔠 z w hus
  apply Prod.ext
  · apply Subtype.ext
    apply circleAt_ext
    intro t ht
    apply ContinuousMap.ext
    intro p
    obtain ⟨s,rfl⟩ := Quotient.exists_rep p
    apply split.injective
    have hu1 : graphOf z t = fun x ↦ (u x t).1 := funext fun x ↦ congrArg Prod.fst (packed_at hu ht x)
    have hu2 : meanOf z t = (u 0 t).2 := congrArg Prod.snd (packed_at hu ht 0)
    have hw1 : graphOf w t = fun x ↦ (g x t).1 := funext fun x ↦ congrArg Prod.fst (packed_at hg.state ht x)
    have hw2 : meanOf w t = (g 0 t).2 := congrArg Prod.snd (packed_at hg.state ht 0)
    have HR := congrArg (fun x : C(AddCircle L, State) ↦ x (s : AddCircle L)) (hD.2 t ht)
    have hG := hg.equation t ht s
    have hrate : toCircle L (rateOf w t) (s : AddCircle L) = derivWithin (g s) (Icc 0 T) t := by
      have H := congrArg (fun x : C(AddCircle L, State) ↦ x (s : AddCircle L))
        (unpackState_rate hT w ht)
      change split (circleAt (graphRate hT w).1 t (s : AddCircle L)) =
        (toCircle L (rateOf w t)) (s : AddCircle L) at H
      rw [← H,circleAt_apply]
      change split (derivWithin ((w.1 : ℝ → ℝ → StateValue) s) (Icc 0 T) t) = _
      have HS := ((time_slice hg.state.smooth s).differentiableOn (by simp) _ ht).hasDerivWithinAt
      have hp := split.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t HS
      have he := derivWithin_congr (fun τ hτ ↦ ofPath_apply (L := L) (hs := hg.state.smooth)
        (hf := hg.state.periodic) s hτ) (ofPath_apply (L := L) (hs := hg.state.smooth)
          (hf := hg.state.periodic) s ht)
      change split (derivWithin (fun τ ↦ ((ofPath g hg.state.smooth hg.state.periodic :
        graphSpace L T) : ℝ → ℝ → StateValue) s τ) (Icc 0 T) t) = _
      rw [he,show derivWithin (fun τ ↦ split.symm (g s τ)) (Icc 0 T) t = _ from
        hp.derivWithin (uniqueDiffOn_Icc hT _ ht)]
      exact split.apply_symm_apply _
    rw [hrate] at HR
    simp only [jetOf,hu1,hu2,hw1,hw2] at HR
    change derivWithin (g s) (Icc 0 T) t = _ +
      (toCircle L fun s ↦ (graphOf d.1 t s,meanOf d.1 t)) (s : AddCircle L) at HR
    rw [← unpackState_circleAt] at HR
    change _ = _ + split (circleAt d.1.1 t (s : AddCircle L)) at HR
    have hOut : split (circleAt d.1.1 t (s : AddCircle L)) = F s t :=
      add_left_cancel (HR.symm.trans hG)
    change split (circleAt d.1.1 t (s : AddCircle L)) =
      split (circleAt hF.packed.1 t (s : AddCircle L))
    rw [hOut,circleAt_apply]
    exact ((congrArg split (ofPath_apply (L := L) (hs := hF.smooth) (hf := hF.periodic) s ht)).trans
      (split.apply_symm_apply _)).symm
  · apply Subtype.ext
    funext s
    change (d.2 : ℝ → StateValue) s = 0
    rw [hD.1 s]
    exact (ofPath_apply (L := L) (hs := hg.state.smooth) (hf := hg.state.periodic) s
      ⟨le_rfl,hT.le⟩).trans (by rw [hg.initial,map_zero])

theorem increment_unique {L T R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {U : Set C(AddCircle L,StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L,StateJet × BackgroundJet) → C(AddCircle L,State)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0:ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T R 𝔞 δ 𝔠 b)
    (hc₀ : 0 ≤ c₀) :
    ∃ r > 0, ∃ d > 0, ∀ {δ 𝔠 : ℝ} {u F g g' : ℝ → ℝ → State},
      0 < δ → δ ≤ d → |𝔠| ≤ c₀ → JetBound 60 (Slab T) (uncurry u) r →
      PeriodicState L T u → SmoothState L T F →
      LinearIncrement L T δ 𝔠 𝔾 b u F g → LinearIncrement L T δ 𝔠 𝔾 b u F g' →
      EqOn (uncurry g) (uncurry g') (Slab T) := by
  have hL : 0 < L := Fact.out
  obtain ⟨rC,hrC,hrC₁,hSmall⟩ := CurveMap.graph_small (L := L) hL hT h𝔾.pos.1
  let J : Setup (L := L) hT := ⟨R,ρ,ρ₁,𝔞,c₀,U,𝔾,h𝔾,b,hb,hc₀,rC,hrC,hrC₁,hSmall⟩
  obtain ⟨rI,hrI,dI,hdI,_,hInv⟩ := linear_curve_inverse hT h𝔾 hb
  let B := ((pathIndices 40).card*√L)*‖split.symm.toContinuousLinearMap‖
  let r := min rC rI/(B+1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hr : 0 < r := div_pos (lt_min hrC hrI) (by positivity)
  have hbr : B*r ≤ min rC rI := by
    dsimp only [r]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith only [lt_min hrC hrI]
  refine ⟨r,hr,min 1 dI,lt_min zero_lt_one hdI,?_⟩
  intro δ 𝔠 u F g g' hδ hd h𝔠 hu hp hF hg hg'
  let hu' : SmoothState L T u := ⟨hu.smooth,hp⟩
  have hU : graphSeminorm hL hT 0 hu'.packed ≤ min rC rI :=
    (graph_small_slice (hT := hT) hu hp).trans hbr
  have hδ₁ : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.le,hd.trans (min_le_left _ _)⟩
  have hDer : IsCurveDerivative hT 𝔾 δ 𝔠 (min rC rI) b (J.firstDerivative hδ₁ h𝔠) :=
    fun z w hz ↦ J.derivative_spec hδ₁ h𝔠 z w (hz.trans (min_le_left _ _))
  obtain ⟨w,_,hUnique,_⟩ := hInv (min_le_right _ _) hδ (hd.trans (min_le_right _ _)) h𝔠
    (dataSeminorm_spec hL hT) hDer hu'.packed hU (sourceData hF.packed)
  have hEq : hg.state.packed = hg'.state.packed :=
    (hUnique _ (increment_data J hu' hF (hU.trans (min_le_left _ _)) hδ₁ h𝔠 hg)).trans
      (hUnique _ (increment_data J hu' hF (hU.trans (min_le_left _ _)) hδ₁ h𝔠 hg')).symm
  intro x hx
  change g x.1 x.2 = g' x.1 x.2
  rw [← packed_at hg.state hx.2 x.1, ← packed_at hg'.state hx.2 x.1,hEq]

end GPFilament.CurveStep
