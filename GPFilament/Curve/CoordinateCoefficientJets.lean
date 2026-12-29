/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateFrameRows
public import GPFilament.Curve.CoordinateLoopFrame
public import GPFilament.Curve.CoordinateDifferential

/-! # The spatial coefficient jets of the coordinate maps -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Group three fields into a fixed finite product. -/
def vectorTriple (u v w : Path L ℝ³) : Path L (Fin 3 → ℝ³) :=
  superposition univ (fun p : (ℝ³ × ℝ³) × ℝ³ ↦ ![p.1.1,p.1.2,p.2]) ((u.prodMk v).prodMk w)

theorem vectorTriple_built {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set (Path L X)}
    {u v w : Path L X → Path L ℝ³} (hu : Built D u) (hv : Built D v) (hw : Built D w) :
    Built D (fun x ↦ vectorTriple (u x) (v x) (w x)) := by
  have h : ContDiff ℝ ∞ (fun p : (ℝ³ × ℝ³) × ℝ³ ↦ ![p.1.1,p.1.2,p.2]) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact contDiff_fst.fst
    · exact contDiff_fst.snd
    · exact contDiff_snd
  exact (Built.global h).comp ((hu.pair hv).pair hw) (mapsTo_univ _ _)

omit [Fact (0 < L)] in
theorem vectorTriple_apply (u v w : Path L ℝ³) (x : AddCircle L) :
    vectorTriple u v w x = ![u x,v x,w x] := by
  have h : Continuous (fun p : (ℝ³ × ℝ³) × ℝ³ ↦ ![p.1.1,p.1.2,p.2]) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst.fst
    · exact continuous_fst.snd
    · exact continuous_snd
  rw [vectorTriple, superposition_apply h.continuousOn (fun _ ↦ mem_univ _)]
  rfl

def backgroundFrameRows (u : Path L InputJet) : Path L (Fin 3 → ℝ³) :=
  superposition univ (fun p : InputJet ↦ ![p.2.1 0 1,p.2.1 0 2,p.2.1 0 0]) u

theorem backgroundFrameRows_built : Built (L := L) univ backgroundFrameRows := by
  have h (i : Fin 6) : ContDiff ℝ ∞ (fun p : InputJet ↦ p.2.1 0 i) :=
    (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ³) i).comp
      ((contDiff_apply ℝ (fun _ : Fin 11 ↦ Fin 6 → ℝ³) 0).comp contDiff_snd.fst)
  refine Built.global (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact h 1
  · exact h 2
  · exact h 0

def loopFrameRows (u : Path L InputJet) : Path L (Fin 3 → ℝ³) :=
  vectorTriple (loopFirst S u) (loopSecond S u) (loopTangent S u)

theorem loopFrameRows_built : Built (loopFrameDomain S) (loopFrameRows S) :=
  vectorTriple_built (loopFirst_built S) (loopSecond_built S) (loopTangent_built S)

def speedField (u : Path L InputJet) : Path L ℝ :=
  ContinuousMap.const (AddCircle L) (S.speed (read L u))

theorem speedField_built : Built (chartReady S) (speedField S) := by
  let e : ℝ →L[ℝ] Path L ℝ := ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)
  have hm : MapsTo (read L) (chartReady S) (chartDomain L σ (R+1)) := fun _ hu ↦ hu.1
  refine ⟨e.contDiff.comp_contDiffOn
    (S.speed_smooth.comp (read_smooth L).contDiffOn hm), fun a u hu ↦ ?_⟩
  unfold speedField
  rw [read_translate, S.speed_translate a _ hu.1]
  rfl

abbrev RecoveryInput := (Fin 3 → ℝ³) × (Fin 3 → ℝ³) × ℝ³ × ℝ

abbrev RecoveryCoefficients := EndC × EndC × EndC

def recoveryAt (p : RecoveryInput) : RecoveryCoefficients :=
  (frameCorrectionAt p.1 p.2.1,tangentCorrectionAt p.1 (p.2.1 2),liftRowAt p.2.1 p.2.2.1 p.2.2.2)

def recoveryInputDomain : Set RecoveryInput := {p | 0 < p.2.2.2}

theorem recoveryInputDomain_open : IsOpen recoveryInputDomain :=
  isOpen_lt continuous_const continuous_snd.snd.snd

theorem recoveryAt_smooth : ContDiffOn ℝ ∞ recoveryAt recoveryInputDomain := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun p : RecoveryInput ↦ p.2.1 i) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ³) i).comp contDiff_snd.fst
  exact ((frameCorrectionAt_smooth.comp (contDiff_fst.prodMk contDiff_snd.fst)).contDiffOn).prodMk
    (((tangentCorrectionAt_smooth.comp (contDiff_fst.prodMk (h 2))).contDiffOn).prodMk
      (liftRowAt_smooth.comp contDiff_snd.contDiffOn fun _ hp ↦ hp))

def recoveryInput (u : Path L InputJet) : Path L RecoveryInput :=
  (backgroundFrameRows u).prodMk ((loopFrameRows S u).prodMk
    ((graphRows S 1 (by decide) u).prodMk (speedField S u)))

theorem recoveryInput_built : Built (loopFrameDomain S) (recoveryInput S) :=
  (backgroundFrameRows_built.mono (subset_univ _)).pair ((loopFrameRows_built S).pair
    (((graphRows_built S 1 (by decide)).mono inter_subset_left).pair ((speedField_built S).mono inter_subset_left)))

def recoveryValues (u : Path L InputJet) : Path L RecoveryCoefficients :=
  superposition recoveryInputDomain recoveryAt (recoveryInput S u)

theorem recoveryValues_built : Built (loopFrameDomain S) (recoveryValues S) :=
  (Built.pointwise recoveryInputDomain_open recoveryAt_smooth).comp (recoveryInput_built S) fun _ hu _ ↦ hu.1.2.1

def coefficientProjection (i : Fin 3) : RecoveryCoefficients →L[ℝ] EndC :=
  ![ContinuousLinearMap.fst ℝ EndC (EndC × EndC),
    (ContinuousLinearMap.fst ℝ EndC EndC).comp (ContinuousLinearMap.snd ℝ EndC (EndC × EndC)),
    (ContinuousLinearMap.snd ℝ EndC EndC).comp (ContinuousLinearMap.snd ℝ EndC (EndC × EndC))] i

def coefficientValue (i : Fin 3) (u : Path L InputJet) : Path L EndC :=
  superposition univ (coefficientProjection i) (recoveryValues S u)

theorem coefficientValue_built (i : Fin 3) : Built (loopFrameDomain S) (coefficientValue S i) :=
  (Built.global (coefficientProjection i).contDiff).comp (recoveryValues_built S) (mapsTo_univ _ _)

def buildCoordinateCorrection (u du : Path L InputJet) : Mat :=
  recoveryCorrection L (coefficientJet (coefficientValue S 0) u du)
    (coefficientJet (coefficientValue S 1) u du) (coefficientJet (coefficientValue S 2) u du)

theorem buildCoordinateCorrection_smooth :
    ContDiffOn ℝ ∞ (fun p : Path L InputJet × Path L InputJet ↦ buildCoordinateCorrection S p.1 p.2)
      (Prod.fst ⁻¹' loopFrameDomain S) := by
  apply recoveryCorrection_smooth <;> apply coefficientJet_smooth (loopFrameDomain_open S)
  · exact (coefficientValue_built S 0).1
  · exact contDiff_fst.contDiffOn
  · exact contDiff_snd.contDiffOn
  · exact mapsTo_preimage _ _
  · exact (coefficientValue_built S 1).1
  · exact contDiff_fst.contDiffOn
  · exact contDiff_snd.contDiffOn
  · exact mapsTo_preimage _ _
  · exact (coefficientValue_built S 2).1
  · exact contDiff_fst.contDiffOn
  · exact contDiff_snd.contDiffOn
  · exact mapsTo_preimage _ _

theorem buildCoordinateCorrection_translate (a : ℝ) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S)
    (du : Path L InputJet) : OpMatrix.IsTranslate L a (buildCoordinateCorrection S u du)
      (buildCoordinateCorrection S (translateCircle a u) (translateCircle a du)) := by
  have hh (i : Fin 3) := coefficientJet_translate (loopFrameDomain_open S) (coefficientValue_built S i).1
    (fun s z hz ↦ ⟨loopFrameDomain_translate S s hz,(coefficientValue_built S i).2 s z hz⟩) a hu du
  unfold buildCoordinateCorrection
  rw [hh 0,hh 1,hh 2]
  exact recoveryCorrection_translate a _ _ _

omit [Fact (0 < L)] in
theorem backgroundFrameRows_apply (u : Path L InputJet) (x : AddCircle L) :
    backgroundFrameRows u x = ![(u x).2.1 0 1,(u x).2.1 0 2,(u x).2.1 0 0] := by
  have h : Continuous (fun p : InputJet ↦ ![p.2.1 0 1,p.2.1 0 2,p.2.1 0 0]) := by
    refine continuous_pi fun i ↦ ?_
    have h' (j : Fin 6) : Continuous (fun p : InputJet ↦ p.2.1 0 j) := by fun_prop
    fin_cases i
    · exact h' 1
    · exact h' 2
    · exact h' 0
  exact superposition_apply h.continuousOn (fun _ ↦ mem_univ _) _

theorem dotTriple_background (b : Background) (s : ℝ) (v : ℝ³) :
    dotTriple ![b.e₁ s,b.e₂ s,deriv b.c s] v = backgroundComponents b s v := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

theorem recoveryValues_eval {u : Path L InputJet} (hu : u ∈ loopFrameDomain S)
    {a δ 𝔠 β lam : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (hp : Periodic f L)
    (heu : u = input L b f β δ 𝔠) (hl : S.speed (read L u) = lam)
    {Γ T e₁ e₂ : ℝ → ℝ³} (hD : ∀ s : ℝ, graphRows S 1 (by decide) u (s : AddCircle L) =
      deriv (deriv Γ) s)
    (hFrame : ∀ s : ℝ, loopTangent S u (s : AddCircle L) = T s ∧ loopFirst S u (s : AddCircle L) = e₁ s ∧
      loopSecond S u (s : AddCircle L) = e₂ s) (s : ℝ) :
    recoveryValues S u (s : AddCircle L) =
      (frameCorrection b e₁ e₂ T s, tangentCorrection b T s, liftRow lam Γ e₁ e₂ s) := by
  have hbg : backgroundFrameRows u (s : AddCircle L) = ![b.e₁ s,b.e₂ s,deriv b.c s] := by
    rw [backgroundFrameRows_apply, heu,input_apply L hb hf hp]
    simp only [backgroundJet, Fin.val_zero, iteratedDeriv_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    rfl
  obtain ⟨ht,h₁,h₂⟩ := hFrame s
  have hl' : speedField S u (s : AddCircle L) = lam := hl
  rw [recoveryValues,superposition_apply recoveryAt_smooth.continuousOn (fun _ ↦ hu.1.2.1)]
  unfold recoveryInput loopFrameRows
  simp only [ContinuousMap.prod_eval, hbg, vectorTriple_apply, ht,h₁,h₂, hD s, hl']
  unfold recoveryAt frameCorrectionAt tangentCorrectionAt liftRowAt frameCorrection tangentCorrection liftRow
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, dotTriple_background]
  rfl

theorem coefficientValue_eval {u : Path L InputJet} {A B C : ℝ → EndC}
    (h : ∀ s : ℝ, recoveryValues S u (s : AddCircle L) = (A s,B s,C s)) (s : ℝ) (i : Fin 3) :
    coefficientValue S i u (s : AddCircle L) = ![A s,B s,C s] i := by
  rw [coefficientValue, superposition_apply (coefficientProjection i).continuous.continuousOn
    (fun _ ↦ mem_univ _), h s]
  fin_cases i <;> rfl

end GPFilament.Coordinate
