/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateActual

/-! # The coordinate operators and their time-derivative term -/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology
open scoped ContDiff

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

abbrev CoordinateInput (L : ℝ) := Path L InputJet × Path L InputJet

def correction (p : CoordinateInput L) : Mat := buildCoordinateCorrection S p.1 p.2

def coordinateDomain : Set (CoordinateInput L) :=
  (Prod.fst ⁻¹' loopFrameDomain S) ∩ {p | ‖correction S p‖ < 1}

theorem coordinateDomain_open : IsOpen (coordinateDomain S) :=
  (buildCoordinateCorrection_smooth S).continuousOn.norm.isOpen_inter_preimage
    ((loopFrameDomain_open S).preimage continuous_fst) isOpen_Iio

def toBackground (p : CoordinateInput L) : Mat := recoveryMatrix (correction S p)

def toLoop (p : CoordinateInput L) : Mat := coordinateMatrix (correction S p)

theorem correction_smooth : ContDiffOn ℝ ∞ (correction S) (coordinateDomain S) :=
  (buildCoordinateCorrection_smooth S).mono inter_subset_left

theorem toBackground_smooth : ContDiffOn ℝ ∞ (toBackground S) (coordinateDomain S) :=
  recoveryMatrix_smooth.comp_contDiffOn (correction_smooth S)

theorem toLoop_smooth : ContDiffOn ℝ ∞ (toLoop S) (coordinateDomain S) :=
  coordinateMatrix_smooth.comp (correction_smooth S) fun _ hp ↦ hp.2

def translateCoordinateInput (a : ℝ) (p : CoordinateInput L) : CoordinateInput L :=
  (translateCircle a p.1,translateCircle a p.2)

/-- Translate both members of the value and spatial derivative pair. -/
def translateCoordinateInputCLM (a : ℝ) : CoordinateInput L →L[ℝ] CoordinateInput L :=
  let τ : Path L InputJet →L[ℝ] Path L InputJet :=
    ContinuousMap.compCLM ℝ InputJet ⟨fun x ↦ x + (a : AddCircle L), by fun_prop⟩
  τ.prodMap τ

theorem correction_translate (a : ℝ) {p : CoordinateInput L} (hp : p.1 ∈ loopFrameDomain S) :
    OpMatrix.IsTranslate L a (correction S p) (correction S (translateCoordinateInput a p)) :=
  buildCoordinateCorrection_translate S a hp p.2

theorem coordinateDomain_translate (a : ℝ) {p : CoordinateInput L} (hp : p ∈ coordinateDomain S) :
    translateCoordinateInput a p ∈ coordinateDomain S := by
  refine ⟨loopFrameDomain_translate S a hp.1,?_⟩
  change ‖correction S (translateCoordinateInput a p)‖ < 1
  rw [OpMatrix.eq_translate (correction_translate S a hp.1),OpMatrix.norm_translate]
  exact hp.2

theorem toLoop_translate (a : ℝ) {p : CoordinateInput L} (hp : p ∈ coordinateDomain S) :
    OpMatrix.IsTranslate L a (toLoop S p) (toLoop S (translateCoordinateInput a p)) :=
  coordinateMatrix_translate (correction_translate S a hp.1) hp.2

theorem toBackground_translate (a : ℝ) {p : CoordinateInput L} (hp : p ∈ coordinateDomain S) :
    OpMatrix.IsTranslate L a (toBackground S p) (toBackground S (translateCoordinateInput a p)) :=
  recoveryMatrix_translate (correction_translate S a hp.1)

theorem coordinates_inverse {p : CoordinateInput L} (hp : p ∈ coordinateDomain S) {V : ℤ → ℂ³}
    (hV : HasMeanMode V) (hb : IsRapid V) :
    HasMeanMode ((toLoop S p).apply V) ∧ HasMeanMode ((toBackground S p).apply V) ∧
      (toLoop S p).apply ((toBackground S p).apply V) = V ∧
      (toBackground S p).apply ((toLoop S p).apply V) = V :=
  coordinateMatrix_inverse hp.2 hV hb

def coordinatePathInput (u : Path L LinearJet) : CoordinateInput L :=
  coordinateInput (stateBackground L u)

def coordinatePathRate (u : Path L LinearJet) : CoordinateInput L :=
  coordinateInput (geometryRateCircle u)

theorem coordinatePathInput_smooth : ContDiff ℝ ∞ (coordinatePathInput (L := L)) :=
  coordinateInput_smooth.comp (stateBackground L).contDiff

theorem coordinatePathRate_smooth : ContDiff ℝ ∞ (coordinatePathRate (L := L)) :=
  coordinateInput_smooth.comp (contDiffOn_univ.mp geometryRateCircle_built.1)

theorem coordinatePathInput_translate (a : ℝ) (u : Path L LinearJet) :
    coordinatePathInput (translateCircle a u) = translateCoordinateInput a (coordinatePathInput u) := by
  have h : stateBackground L (translateCircle a u) = translateCircle a (stateBackground L u) := by
    apply ContinuousMap.ext
    intro x
    rfl
  exact (congrArg coordinateInput h).trans (coordinateInput_translate a _)

theorem coordinatePathRate_translate (a : ℝ) (u : Path L LinearJet) :
    coordinatePathRate (translateCircle a u) = translateCoordinateInput a (coordinatePathRate u) := by
  unfold coordinatePathRate
  rw [geometryRateCircle_built.2 a u (mem_univ _)]
  exact coordinateInput_translate a _

/-- The bounded term from varying loop coordinates in time. -/
def timeCoordinateTerm (p v : CoordinateInput L) : Mat :=
  OpMatrix.composition (fderiv ℝ (toLoop S) p v) (toBackground S p)

theorem timeCoordinateTerm_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : Set X} {p v : X → CoordinateInput L} (hp : ContDiffOn ℝ ∞ p D) (hv : ContDiffOn ℝ ∞ v D)
    (hmap : MapsTo p D (coordinateDomain S)) :
    ContDiffOn ℝ ∞ (fun x ↦ timeCoordinateTerm S (p x) (v x)) D := by
  have hD := (toLoop_smooth S).fderiv_of_isOpen (m := ∞) (coordinateDomain_open S) (by simp)
  exact composition_smooth ((hD.comp hp hmap).clm_apply hv) ((toBackground_smooth S).comp hp hmap)

theorem toLoop_fderiv_translate (a : ℝ) {p : CoordinateInput L} (hp : p ∈ coordinateDomain S) (v : CoordinateInput L) :
    OpMatrix.IsTranslate L a (fderiv ℝ (toLoop S) p v)
      (fderiv ℝ (toLoop S) (translateCoordinateInput a p) (translateCoordinateInput a v)) := by
  let τ := translateCoordinateInputCLM (L := L) a
  let κ := OpMatrix.translateCLM (F := ℂ³) L a
  have hD {x : CoordinateInput L} (hx : x ∈ coordinateDomain S) :
      HasFDerivAt (toLoop S) (fderiv ℝ (toLoop S) x) x :=
    (((toLoop_smooth S).differentiableOn (by simp) _ hx).differentiableAt
      ((coordinateDomain_open S).mem_nhds hx)).hasFDerivAt
  have hτ : τ p ∈ coordinateDomain S := coordinateDomain_translate S a hp
  have h₁ := (hD hτ).comp p τ.hasFDerivAt
  have h₂ := κ.hasFDerivAt.comp p (hD hp)
  have he : (toLoop S ∘ τ) =ᶠ[𝓝 p] (κ ∘ toLoop S) := by
    filter_upwards [(coordinateDomain_open S).mem_nhds hp] with x hx
    exact OpMatrix.eq_translate (toLoop_translate S a hx)
  have hi := DFunLike.congr_fun ((h₁.congr_of_eventuallyEq he.symm).unique h₂) v
  change fderiv ℝ (toLoop S) (translateCoordinateInput a p) (translateCoordinateInput a v) =
    OpMatrix.translate L a (fderiv ℝ (toLoop S) p v) at hi
  rw [hi]
  exact OpMatrix.isTranslate_translate L a _

theorem timeCoordinateTerm_translate (a : ℝ) {p : CoordinateInput L} (hp : p ∈ coordinateDomain S)
    (v : CoordinateInput L) :
    OpMatrix.IsTranslate L a (timeCoordinateTerm S p v)
      (timeCoordinateTerm S (translateCoordinateInput a p) (translateCoordinateInput a v)) :=
  OpMatrix.composition_translate (toLoop_fderiv_translate S a hp v) (toBackground_translate S a hp)

end GPFilament.Coordinate
