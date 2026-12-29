/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldRecovery
import all GPFilament.Curve.Chart

/-! # Smooth circle maps used to assemble the reduced velocity -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.FieldMaps

open FieldChart FieldRecovery FieldPoint

variable {L : ℝ} [Fact (0 < L)]

abbrev J := InputJet × (ℝ × ℝ)

def Built {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (Path L E)) (A : Path L E → Path L F) : Prop :=
  ContDiffOn ℝ ∞ A U ∧ ∀ a u, u ∈ U → A (translateCircle a u) = translateCircle a (A u)

namespace Built

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U V : Set (Path L E)} {A : Path L E → Path L F} {B : Path L E → Path L G}

theorem mono (h : Built U A) (hV : V ⊆ U) : Built V A :=
  ⟨h.1.mono hV,fun a u hu ↦ h.2 a u (hV hu)⟩

theorem id : Built (L := L) U (id : Path L E → Path L E) :=
  ⟨contDiffOn_id, fun _ _ _ ↦ rfl⟩

theorem comp {W : Set (Path L F)} {C : Path L F → Path L G} (hC : Built W C) (hA : Built U A)
    (h : MapsTo A U W) : Built U (C ∘ A) := by
  refine ⟨hC.1.comp hA.1 h,fun a u hu ↦ ?_⟩
  simp only [Function.comp_apply,hA.2 a u hu,hC.2 a (A u) (h hu)]

theorem pair (hA : Built U A) (hB : Built U B) :
    Built U (fun u ↦ (A u).prodMk (B u)) := by
  let P : Path L F × Path L G →L[ℝ] Path L (F × G) := ChartPrimitive.pair
  refine ⟨P.contDiff.comp_contDiffOn (hA.1.prodMk hB.1),fun a u hu ↦ ?_⟩
  apply ContinuousMap.ext
  intro x
  simp only [ContinuousMap.prod_eval,translateCircle_apply, hA.2 a u hu,hB.2 a u hu]

section Superposition

universe v

variable {P Q : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem pointwise {O : Set P} {p : P → Q} (hO : IsOpen O) (hp : ContDiffOn ℝ ∞ p O) :
    Built (L := L) {u | ∀ x, u x ∈ O} (superposition O p) := by
  refine ⟨contDiffOn_superposition hO hp (fun (u : Path L P) hu x ↦
    superposition_apply hp.continuousOn hu x),fun a u hu ↦ ?_⟩
  apply ContinuousMap.ext
  intro x
  rw [superposition_apply hp.continuousOn (fun y ↦ hu (y+(a:AddCircle L))) x,
    translateCircle_apply,translateCircle_apply,superposition_apply hp.continuousOn hu]

theorem global {p : P → Q} (hp : ContDiff ℝ ∞ p) :
    Built (L := L) univ (superposition univ p) :=
  (pointwise isOpen_univ hp.contDiffOn).mono fun _ _ _ ↦ mem_univ _

end Superposition

end Built

def chartSet (L : ℝ) [Fact (0 < L)] (ρ R : ℝ) : Set (Path L InputJet) :=
  read L ⁻¹' chartDomain L ρ R

theorem chartSet_open (ρ R : ℝ) : IsOpen (chartSet L ρ R) := by
  exact (GPFilament.domain_open (L := L) (ρ := ρ) (R := R)).preimage (read_smooth L).continuous

def addChart {r ρ R K : ℝ} (S : Solver L r ρ R K) (u : Path L InputJet) : Path L J :=
  u.prodMk ((S.graph (read L u)).prodMk (ContinuousMap.const _ (S.speed (read L u))))

theorem addChart_built {r ρ R K : ℝ} (S : Solver L r ρ R K) :
    Built (chartSet L ρ R) (addChart S) := by
  apply Built.pair Built.id
  apply Built.pair
  · exact ⟨S.graph_smooth.comp (read_smooth L).contDiffOn (mapsTo_preimage _ _),
      fun a u hu ↦ by
        dsimp only
        rw [read_translate]
        exact (S.graph_translate a _ hu).2⟩
  · refine ⟨(ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L) : ℝ →L[ℝ] Path L ℝ).contDiff.comp_contDiffOn
      (S.speed_smooth.comp (read_smooth L).contDiffOn (mapsTo_preimage _ _)),fun a u hu ↦ ?_⟩
    dsimp only
    rw [read_translate,S.speed_translate a _ hu]
    ext x
    rfl

def pointDomain : Set J := truncate ⁻¹' domain 2

def pointJet (u : J) : FieldJet := velocityJet (truncate u)

theorem pointDomain_open : IsOpen pointDomain := (FieldPoint.domain_open 2).preimage truncate_smooth.continuous

theorem pointJet_smooth : ContDiffOn ℝ ∞ pointJet pointDomain :=
  velocityJet_smooth.comp truncate_smooth.contDiffOn (mapsTo_preimage _ _)

def jets {r ρ R K : ℝ} (S : Solver L r ρ R K) (u : Path L InputJet) : Path L FieldJet :=
  superposition pointDomain pointJet (addChart S u)

def chartReady {r ρ R K : ℝ} (S : Solver L r ρ R K) : Set (Path L InputJet) :=
  {u ∈ chartSet L ρ R | 0 < S.speed (read L u) ∧ ∀ x, addChart S u x ∈ pointDomain}

theorem chartReady_open {r ρ R K : ℝ} (S : Solver L r ρ R K) : IsOpen (chartReady S) := by
  have ho : IsOpen (chartSet L ρ R) := chartSet_open _ _
  have hs : ContinuousOn (fun u ↦ S.speed (read L u)) (chartSet L ρ R) :=
    (S.speed_smooth.comp (read_smooth L).contDiffOn (mapsTo_preimage _ _)).continuousOn
  have hs' := hs.isOpen_inter_preimage ho (isOpen_Ioi (a := (0 : ℝ)))
  have hj := (addChart_built S).1.continuousOn.isOpen_inter_preimage ho (isOpen_forall_mem pointDomain_open)
  convert hs'.inter hj using 1
  ext u
  change _ ∧ _ ∧ _ ↔ (_ ∧ _) ∧ _ ∧ _
  tauto

theorem jets_built {r ρ R K : ℝ} (S : Solver L r ρ R K) : Built (chartReady S) (jets S) :=
  (Built.pointwise pointDomain_open pointJet_smooth).comp
    ((addChart_built S).mono fun _ hu ↦ hu.1) (fun _ hu ↦ hu.2.2)

def ready {r ρ R K : ℝ} (S : Solver L r ρ R K) : Set (Path L InputJet) :=
  {u ∈ chartReady S | jets S u ∈ fieldDomain L}

theorem ready_open {r ρ R K : ℝ} (S : Solver L r ρ R K) (hO : IsOpen (fieldDomain L)) :
    IsOpen (ready S) :=
  (jets_built S).1.continuousOn.isOpen_inter_preimage (chartReady_open S) hO

theorem ready_translate {r ρ R K : ℝ} (S : Solver L r ρ R K) {N : Path L FieldJet → Path L (EuclideanSpace ℝ (Fin 3))}
    (hN : TranslationEquivariant (fieldDomain L) N) (a : ℝ) {u : Path L InputJet} (hu : u ∈ ready S) :
    translateCircle a u ∈ ready S := by
  have hc : read L u ∈ chartDomain L ρ R := hu.1.1
  have hc' : translateCircle a u ∈ chartSet L ρ R := by
    change read L (translateCircle a u) ∈ chartDomain L ρ R
    rw [read_translate]
    exact (S.graph_translate a _ hc).1
  refine ⟨⟨hc',?_,?_⟩,?_⟩
  · rw [read_translate,S.speed_translate a _ hc]
    exact hu.1.2.1
  · rw [(addChart_built S).2 a u hc]
    exact fun x ↦ hu.1.2.2 _
  · rw [(jets_built S).2 a u hu.1]
    exact (hN a _ hu.2).1

end GPFilament.FieldMaps

end
