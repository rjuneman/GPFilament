/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceBounds

/-! # Smooth chart recovery with uniform estimates at zero -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function BigOperators
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.CurveExistence

open CurveMap FieldMaps FieldRecovery FieldChart FieldPoint

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L T : ℝ} [Fact (0 < L)]

abbrev Recovery := ℝ × ℝ × ℝ³
abbrev RecoveryValue := EuclideanModel Recovery

def recoveryModel : Recovery ≃L[ℝ] RecoveryValue := euclideanModel _

/-- Recover the tangential graph, the speed increment and the complete displacement. -/
def recoveryValue (u : J) : RecoveryValue :=
  recoveryModel (u.2.1, u.2.2-1,
    u.2.1 • u.1.2.1 0 0 + u.1.1.1 0 0 • u.1.2.1 0 1 + u.1.1.1 0 1 • u.1.2.1 0 2)

theorem recoveryValue_smooth : ContDiff ℝ ∞ recoveryValue := by
  unfold recoveryValue
  apply recoveryModel.contDiff.comp
  fun_prop

def recoveryMap {r σ R K : ℝ} (S : Solver L r σ (R+1) K) :
    C(AddCircle L,Input) → C(AddCircle L,RecoveryValue) :=
  superposition univ recoveryValue ∘ addChart S ∘ decodeCircle

def recoveryDomain (L σ R : ℝ) [Fact (0 < L)] : Set C(AddCircle L,Input) :=
  decodeCircle ⁻¹' chartSet L σ (R+1)

def recoveryClosed (L σ R : ℝ) [Fact (0 < L)] : Set C(AddCircle L,Input) :=
  {u | ∀ x, (∀ i : Fin 8, i.val < 5 → |read L (decodeCircle u) x i| ≤ σ/2) ∧
    ∀ i : Fin 8, 5 ≤ i.val → |read L (decodeCircle u) x i| ≤ R}

theorem recoveryDomain_open (σ R : ℝ) : IsOpen (recoveryDomain L σ R) :=
  (chartSet_open σ (R+1)).preimage decodeCircle.continuous

theorem recoveryClosed_isClosed (σ R : ℝ) : IsClosed (recoveryClosed L σ R) := by
  have H (x : AddCircle L) (i : Fin 8) :
      Continuous (fun u : C(AddCircle L,Input) ↦ |read L (decodeCircle u) x i|) := by
    exact continuous_abs.comp ((EuclideanSpace.proj i).continuous.comp
      (((ContinuousMap.evalCLM ℝ x : C(AddCircle L,EuclideanSpace ℝ (Fin 8)) →L[ℝ] _).continuous).comp ((read_smooth L).continuous.comp decodeCircle.continuous)))
  simp only [recoveryClosed,ofPred_forall,ofPred_and]
  exact isClosed_iInter fun x ↦ IsClosed.inter
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le (H x i) continuous_const)
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le (H x i) continuous_const)

theorem recoveryClosed_subset {σ R : ℝ} (hσ : 0 < σ) :
    recoveryClosed L σ R ⊆ recoveryDomain L σ R := fun u hu x ↦
  ⟨fun i hi ↦ (hu x).1 i hi |>.trans_lt (half_lt_self hσ),
    fun i hi ↦ (hu x).2 i hi |>.trans_lt (by linarith)⟩

omit [Fact (0 < L)] in
theorem decode_translate (a : ℝ) (u : C(AddCircle L,Input)) :
    decodeCircle (translateCircle a u) = translateCircle a (decodeCircle u) := by
  apply ContinuousMap.ext
  intro x
  rfl

theorem recoveryClosed_translate (σ R a : ℝ) (u : C(AddCircle L,Input))
    (hu : u ∈ recoveryClosed L σ R) : translateCircle a u ∈ recoveryClosed L σ R := by
  intro x
  change (∀ i : Fin 8, i.val < 5 → |read L (decodeCircle (translateCircle a u)) x i| ≤ σ/2) ∧
    ∀ i : Fin 8, 5 ≤ i.val → |read L (decodeCircle (translateCircle a u)) x i| ≤ R
  rw [decode_translate,read_translate,translateCircle_apply]
  exact hu (x+(a : AddCircle L))

theorem recoveryMap_smooth {r σ R K : ℝ} (S : Solver L r σ (R+1) K) :
    ContDiffOn ℝ ∞ (recoveryMap S) (recoveryDomain L σ R) :=
  ((Built.global recoveryValue_smooth).comp (addChart_built S) (mapsTo_univ _ _)).1.comp
    (decodeCircle (L := L)).contDiff.contDiffOn (mapsTo_preimage _ _)

theorem recoveryMap_equivariant {r σ R K : ℝ} (S : Solver L r σ (R+1) K) :
    TranslationEquivariant (recoveryDomain L σ R) (recoveryMap S) := by
  intro a u hu
  have hA := (Built.global recoveryValue_smooth).comp (addChart_built S) (mapsTo_univ _ _)
  have he := hA.2 a (decodeCircle u) hu
  refine ⟨?_,?_⟩
  · intro x
    change (∀ i : Fin 8, i.val < 5 → |read L (decodeCircle (translateCircle a u)) x i| < σ) ∧
      ∀ i : Fin 8, 5 ≤ i.val → |read L (decodeCircle (translateCircle a u)) x i| < R+1
    rw [decode_translate,read_translate,translateCircle_apply]
    exact hu (x + (a : AddCircle L))
  · change (superposition univ recoveryValue ∘ addChart S) (decodeCircle (translateCircle a u)) =
      translateCircle a ((superposition univ recoveryValue ∘ addChart S) (decodeCircle u))
    rw [decode_translate,he]

/-- Pointwise evaluation of the recovered chart and the displacement. -/
theorem recovery_eval {r σ R K 𝔞 : ℝ} (S : Solver L r σ (R+1) K)
    (hT : 0 < T) {b : ℝ → Background} (hb : IsBackgroundPath L T R 𝔞 0 0 b)
    (z : graphSpace L T) {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    let u := input L (b t) (graphOf z t) (meanOf z t) 0 0
    let g (s : ℝ) := S.graph (read L u) (s : AddCircle L)
    let lam := S.speed (read L u)
    recoveryMap S (circleAt (inputPath hT hb 0 0 z) t) (s : AddCircle L) =
      recoveryModel (g s,lam - 1,(b t).graph (graphOf z t) g s - (b t).c s) := by
  intro u g lam
  have h := inputCircle_decode hT hb 0 0 z ht
  change (superposition univ recoveryValue
    (addChart S (decodeCircle (circleAt (inputPath hT hb 0 0 z) t)))) (s : AddCircle L) = _
  rw [h]
  change (superposition univ recoveryValue (addChart S u)) (s : AddCircle L) = _
  rw [superposition_apply recoveryValue_smooth.continuous.continuousOn (fun _ ↦ mem_univ _) _]
  have hu : addChart S u (s : AddCircle L) = ((stateJet (graphOf z t) (meanOf z t) s,backgroundJet (b t) 0 0 s),g s,lam) := by
    change (u (s : AddCircle L),g s,lam) = _
    rw [input_apply L (hb.slice t ht).1 (graphOf_smooth z t).smooth (graphOf_smooth z t).periodic]
  rw [hu]
  apply congrArg recoveryModel
  change (g s,lam-1,_) = _
  simp only [stateJet,derivs,Fin.val_zero,iteratedDeriv_zero,backgroundJet,Matrix.cons_val_zero,
    Matrix.cons_val_one,Background.graph]
  congr 2
  abel

theorem recovery_input_closed {σ R 𝔞 : ℝ} (hT : 0 < T) {b : ℝ → Background}
    (hb : IsBackgroundPath L T R 𝔞 0 0 b) (z : graphSpace L T)
    {t : ℝ} (ht : t ∈ Icc 0 T) (hf₀ : ∀ s, ‖graphOf z t s‖ ≤ σ/2)
    (hf₁ : ∀ s, ‖deriv (graphOf z t) s‖ ≤ σ/2) (hβ : |meanOf z t| ≤ σ/2) :
    circleAt (inputPath hT hb 0 0 z) t ∈ recoveryClosed L σ R := by
  have h := inputCircle_decode hT hb 0 0 z ht
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  have hh : read L (decodeCircle (circleAt (inputPath hT hb 0 0 z) t)) (s : AddCircle L) =
      bgChartData (b t) (graphOf z t) (meanOf z t) s := by
    rw [h]
    exact read_input L (hb.slice t ht).1 (graphOf_smooth z t).smooth (graphOf_smooth z t).periodic _ _ _ _
  rw [hh]
  exact ⟨fun i hi ↦ chart_low_bound (hf₀ s) (hf₁ s) hβ i hi,
    chart_high_bound (hb.slice t ht).1 (hb.slice t ht).2 _ _ s⟩

end GPFilament.CurveExistence

end
