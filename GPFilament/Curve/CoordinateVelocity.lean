/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFieldDerivative
public import GPFilament.Curve.CoordinateLoopFrame

/-! # The lifted ambient velocity as a function of graph jets -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps FieldVelocity FieldResult

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Multiply two circle fields pointwise and remember the translation law. -/
theorem built_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set (Path L X)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Path L X → Path L ℝ} {w : Path L X → Path L E} (hc : Built D c) (hw : Built D w) :
    Built D (fun u ↦ c u • w u) := by
  have h : Built (L := L) univ (superposition univ (fun p : ℝ × E ↦ p.1 • p.2)) :=
    Built.global (contDiff_fst.smul contDiff_snd)
  have he (u : Path L X) (hu : u ∈ D) :
      superposition univ (fun p : ℝ × E ↦ p.1 • p.2) ((c u).prodMk (w u)) = c u • w u := by
    apply ContinuousMap.ext
    intro x
    have hs : Continuous (fun p : ℝ × E ↦ p.1 • p.2) := continuous_fst.smul continuous_snd
    rw [superposition_apply hs.continuousOn (fun _ ↦ mem_univ _)]
    rfl
  have hcomp := h.comp (hc.pair hw) (mapsTo_univ _ _)
  refine ⟨hcomp.1.congr (fun u hu ↦ (he u hu).symm),fun a u hu ↦ ?_⟩
  apply ContinuousMap.ext
  intro x
  change (c (translateCircle a u) • w (translateCircle a u)) x =
    translateCircle a (c u • w u) x
  rw [hc.2 a u hu, hw.2 a u hu]
  rfl

def graphSpeedField (u : Path L InputJet) : Path L ℝ :=
  ContinuousMap.const (AddCircle L) (S.speed (read L u))

theorem graphSpeedField_built : Built (chartReady S) (graphSpeedField S) := by
  let e : ℝ →L[ℝ] Path L ℝ := ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)
  have hm : MapsTo (read L) (chartReady S) (chartDomain L σ (R+1)) := fun _ hu ↦ hu.1
  refine ⟨e.contDiff.comp_contDiffOn (S.speed_smooth.comp (read_smooth L).contDiffOn hm), fun a u hu ↦ ?_⟩
  unfold graphSpeedField
  rw [read_translate, S.speed_translate a _ hu.1]
  rfl

def graphTangent (u : Path L InputJet) : Path L ℝ³ :=
  ContinuousMap.const (AddCircle L) (S.speed (read L u))⁻¹ • graphRows S 0 (by decide) u

theorem graphTangent_built : Built (chartReady S) (graphTangent S) := by
  have hread : MapsTo (read L) (chartReady S) (chartDomain L σ (R+1)) := fun _ hu ↦ hu.1
  have hs : ContDiffOn ℝ ∞ (fun u ↦ (S.speed (read L u))⁻¹) (chartReady S) :=
    (S.speed_smooth.comp (read_smooth L).contDiffOn hread).inv fun u hu ↦ hu.2.1.ne'
  let e : ℝ →L[ℝ] Path L ℝ := ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)
  apply built_smul (w := graphRows S 0 (by decide)) _ (graphRows_built S 0 (by decide))
  refine ⟨e.contDiff.comp_contDiffOn hs,fun a u hu ↦ ?_⟩
  change ContinuousMap.const _ (S.speed (read L (translateCircle a u)))⁻¹ =
    translateCircle a (ContinuousMap.const _ (S.speed (read L u))⁻¹)
  rw [read_translate,S.speed_translate a _ hu.1]
  rfl

def normalVelocityField (u : Path L InputJet) : Path L ℝ³ :=
  ContinuousLinearMap.compLeftContinuous ℝ _ (ContinuousLinearMap.fst ℝ ℝ³ ℝ)
    (FieldVelocity.normalMap S (finitePart L) u)

def tangentVelocityField (u : Path L InputJet) : Path L ℝ :=
  primitiveMap (FieldVelocity.normalMap S (finitePart L) u)

def ambientVelocityField (u : Path L InputJet) : Path L ℝ³ :=
  normalVelocityField S u + tangentVelocityField S u • graphTangent S u

theorem normalVelocityField_built : Built (ready S) (normalVelocityField S) := by
  let P : Path L (ℝ³ × ℝ) →L[ℝ] Path L ℝ³ :=
    ContinuousLinearMap.compLeftContinuous ℝ _ (ContinuousLinearMap.fst ℝ _ _)
  have h := normalMap_built S finitePart_smooth finitePart_translate
  refine ⟨P.contDiff.comp_contDiffOn h.1,fun a u hu ↦ ?_⟩
  unfold normalVelocityField
  rw [h.2 a u hu]
  rfl

theorem tangentVelocityField_built : Built (ready S) (tangentVelocityField S) :=
  primitive_built.comp (normalMap_built S finitePart_smooth finitePart_translate) (mapsTo_univ _ _)

theorem ambientVelocityField_built : Built (ready S) (ambientVelocityField S) := by
  have h := normalVelocityField_built S
  have hg := built_smul (tangentVelocityField_built S) ((graphTangent_built S).mono fun _ hu ↦ hu.1)
  refine ⟨h.1.add hg.1,fun a u hu ↦ ?_⟩
  unfold ambientVelocityField
  have hg' := hg.2 a u hu
  dsimp only at hg'
  rw [h.2 a u hu,hg']
  rfl

theorem normalVelocityField_eval {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (hgsm : IsSmoothPeriodic L g)
    {u : Path L InputJet} (hu : u = input L b f β δ 𝔠) (hur : u ∈ ready S)
    (hg : ∀ s : ℝ, S.graph (read L u) (s : AddCircle L) = g s) (hl : S.speed (read L u) = lam)
    (hgd : ∀ s, HasDerivAt g (FieldPoint.rhs (FieldPoint.actual 0 b f g lam s)) s)
    (hdom : ∀ s, FieldPoint.actual 0 b f g lam s ∈ FieldPoint.domain 0)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff (b.graph f g) s h ≠ 0) (s : ℝ) :
    FieldVelocity.normalMap S (finitePart L) u (s : AddCircle L) =
      (loopVelocity L δ 𝔠 lam (b.graph f g) s,
        ⟪deriv (deriv (b.graph f g)) s,loopVelocity L δ 𝔠 lam (b.graph f g) s⟫_ℝ / lam) := by
  let Γ := b.graph f g
  have hΓ : IsSmoothPeriodic L Γ := ⟨FieldChart.graph_smooth hb hf hgsm.smooth,
    FieldChart.graph_periodic hb hp hgsm.periodic⟩
  have he (x : ℝ) : addChart S u (x : AddCircle L) =
      ((stateJet f β x,backgroundJet b δ 𝔠 x),g x,lam) := by
    rw [hu,addChart_eval S hb hf hp,← hu,hg,hl]
  have hj (x : ℝ) : jets S u (x : AddCircle L) = fieldJet Γ x := by
    have hge : (fun x : ℝ ↦ S.graph (read L (input L b f β δ 𝔠)) (x : AddCircle L)) = g := by
      rw [← hu]
      exact funext hg
    rw [hu]
    change jets S (input L b f β δ 𝔠) (x : AddCircle L) = fieldJet (b.graph f g) x
    rw [← hge]
    exact jets_eval S hb hf hp β δ 𝔠 (by rw [hge,← hu,hl]; exact hgd)
      (by rw [hge,← hu,hl]; exact hdom) x
  have hj' : jets S u = toCircle L (fieldJet Γ) := (toCircle_of_eval hj).symm
  have hn := (finitePart_eval hΓ hne).2
  suffices hh : FieldVelocity.normalMap S (finitePart L) u (s : AddCircle L) =
      normalData L (((stateJet f β s, backgroundJet b δ 𝔠 s),g s,lam),fieldJet Γ s,loopField L Γ s) from
    hh.trans normalData_eq
  unfold FieldVelocity.normalMap
  rw [superposition_apply (normalData_smooth (L := L)).continuousOn (fun _ ↦ hur.1.2.1),
    ContinuousMap.prod_eval,ContinuousMap.prod_eval,he s,hj s,hj',hn s]

theorem ambientVelocityField_eval {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L) (hgsm : IsSmoothPeriodic L g)
    {u : Path L InputJet} (hu : u = input L b f β δ 𝔠) (hur : u ∈ ready S)
    (hg : ∀ s : ℝ, S.graph (read L u) (s : AddCircle L) = g s) (hl : S.speed (read L u) = lam)
    (hgd : ∀ s, HasDerivAt g (FieldPoint.rhs (FieldPoint.actual 0 b f g lam s)) s)
    (hdom : ∀ s, FieldPoint.actual 0 b f g lam s ∈ FieldPoint.domain 0)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff (b.graph f g) s h ≠ 0) (s : ℝ) :
    ambientVelocityField S u (s : AddCircle L) =
      constantSpeedLift L lam (b.graph f g) (loopVelocity L δ 𝔠 lam (b.graph f g)) s := by
  let Γ := b.graph f g
  let w := FieldVelocity.normalMap S (finitePart L) u
  let Y := loopVelocity L δ 𝔠 lam Γ
  have hn (x : ℝ) : w (x : AddCircle L) = (Y x,⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam) :=
    normalVelocityField_eval S hb hf hp hgsm hu hur hg hl hgd hdom hne x
  have ht : graphTangent S u (s : AddCircle L) = lam⁻¹ • deriv Γ s := by
    change (S.speed (read L u))⁻¹ • graphRows S 0 (by decide) u (s : AddCircle L) = _
    rw [hl,graphRows_actual S hb hf hp hu hur.1 hg hl hgd hdom,iteratedDeriv_one]
  have ha : tangentVelocityField S u (s : AddCircle L) = liftComponent L lam Γ Y s := by
    have hP (x : ℝ) : superposition univ Prod.snd w (x : AddCircle L) = ⟪deriv (deriv Γ) x,Y x⟫_ℝ / lam := by
      have h := superposition_apply (u := w) (continuous_snd : Continuous (Prod.snd : ℝ³ × ℝ → ℝ)).continuousOn
        (fun _ ↦ mem_univ _) (x : AddCircle L)
      exact h.trans (congrArg Prod.snd (hn x))
    change ChartPrimitive.primitive (superposition univ Prod.snd w) (s : AddCircle L) = _
    rw [ChartPrimitive.primitive_apply,funext hP]
    rfl
  change (w (s : AddCircle L)).1 + tangentVelocityField S u (s : AddCircle L) • graphTangent S u (s : AddCircle L) = _
  rw [hn,ha,ht,constantSpeedLift,smul_smul]
  rfl

end GPFilament.Coordinate
