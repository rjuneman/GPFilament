/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRemainder
public import GPFilament.Curve.CoordinateVelocityDerivative
public import GPFilament.Curve.CoordinateLocal

/-! # The multiplication coefficients of the local normal remainder -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- The spatial domain for the local coefficients of the ambient derivative. -/
def localVelocityDomain : Set (Path L InputJet) := ready S ∩ loopFrameDomain S

theorem localVelocityDomain_open : IsOpen (localVelocityDomain S) :=
  (ready_open S finitePart_domain_open).inter (loopFrameDomain_open S)

theorem localVelocityDomain_translate (a : ℝ) :
    MapsTo (translateCircle a) (localVelocityDomain S) (localVelocityDomain S) :=
  fun _ hu ↦ ⟨ready_translate S finitePart_translate a hu.1,loopFrameDomain_translate S a hu.2⟩

def graphNormalRead (h : Path L InputJet → Path L ℝ³) (u : Path L InputJet) : Path L ℝ² :=
  superposition univ (fun p : ℝ³ × ℝ³ × ℝ³ ↦ readComponents p.1 p.2.1 p.2.2)
    ((loopFirst S u).prodMk ((loopSecond S u).prodMk (h u)))

omit [Fact (0 < L)] in
theorem readComponents_smooth :
    ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ × ℝ³ ↦ readComponents p.1 p.2.1 p.2.2) := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ × ℝ³ ↦
      (![⟪p.2.2,p.1⟫_ℝ,⟪p.2.2,p.2.1⟫_ℝ] : Fin 2 → ℝ) i) := by
    fin_cases i
    · exact contDiff_snd.snd.inner ℝ contDiff_fst
    · exact contDiff_snd.snd.inner ℝ contDiff_snd.fst
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.contDiff.comp (contDiff_pi.mpr h)

theorem graphNormalRead_built {U : Set (Path L InputJet)} (hU : U ⊆ loopFrameDomain S)
    {h : Path L InputJet → Path L ℝ³} (hh : Built U h) : Built U (graphNormalRead S h) :=
  (Built.global readComponents_smooth).comp (((loopFirst_built S).mono hU).pair (((loopSecond_built S).mono hU).pair hh))
    (mapsTo_univ _ _)

def loopCurvature (u : Path L InputJet) : Path L ℝ² :=
  ContinuousMap.const (AddCircle L) ((S.speed (read L u))⁻¹^2) •
    graphNormalRead S (graphRows S 1 (by decide)) u

theorem loopCurvature_built : Built (loopFrameDomain S) (loopCurvature S) := by
  have hm : MapsTo (read L) (loopFrameDomain S) (chartDomain L σ (R+1)) := fun _ hu ↦ hu.1.1
  have hpos (u : Path L InputJet) (hu : u ∈ loopFrameDomain S) : (S.speed (read L u)) ≠ 0 :=
    hu.1.2.1.ne'
  have hs : ContDiffOn ℝ ∞ (fun u ↦ (S.speed (read L u))⁻¹^2) (loopFrameDomain S) :=
    ((S.speed_smooth.comp (read_smooth L).contDiffOn hm).inv hpos).pow 2
  let e : ℝ →L[ℝ] Path L ℝ := ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L)
  refine built_smul ⟨e.contDiff.comp_contDiffOn hs,fun a u hu ↦ ?_⟩
    (graphNormalRead_built S Subset.rfl ((graphRows_built S 1 (by decide)).mono inter_subset_left))
  dsimp only
  rw [read_translate,S.speed_translate a _ hu.1.1]
  rfl

def curvatureSpatial (u : Path L InputJet) : Path L ℝ² :=
  fderiv ℝ (loopCurvature S) (cutInput 3 u) (shiftRows 3 (by decide) u)

theorem curvatureSpatial_built : Built (loopFrameDomain S) (curvatureSpatial S) := by
  have hO := loopFrameDomain_open S
  have h := loopCurvature_built S
  have hm : MapsTo (cutInput 3) (loopFrameDomain S) (loopFrameDomain S) :=
    fun _ hu ↦ loopFrameDomain_cutInput S (by decide) hu
  refine ⟨((h.1.fderiv_of_isOpen (m := ∞) hO (by simp)).comp
    ((cutInput_built 3).1.mono (subset_univ _)) hm).clm_apply
    ((shiftRows_built 3 (by decide)).1.mono (subset_univ _)),fun a u hu ↦ ?_⟩
  unfold curvatureSpatial
  rw [(cutInput_built 3).2 a u (mem_univ _),(shiftRows_built 3 (by decide)).2 a u (mem_univ _)]
  exact fderiv_translate hO h.1 (fun a z hz ↦ ⟨loopFrameDomain_translate S a hz,h.2 a z hz⟩) a (hm hu) _

def curvatureCovariant (u : Path L InputJet) : Path L ℝ² :=
  curvatureSpatial S u + graphConnection S u •
    ContinuousLinearMap.compLeftContinuous ℝ _ rotR (loopCurvature S u)

theorem curvatureCovariant_built : Built (loopFrameDomain S) (curvatureCovariant S) := by
  let A := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) rotR
  have hA : Built (loopFrameDomain S) (fun u ↦ A (loopCurvature S u)) :=
    ⟨A.contDiff.comp_contDiffOn (loopCurvature_built S).1,fun a u hu ↦ by
      dsimp only
      rw [(loopCurvature_built S).2 a u hu]
      rfl⟩
  have h := built_smul (graphConnection_built S) hA
  refine ⟨(curvatureSpatial_built S).1.add h.1,fun a u hu ↦ ?_⟩
  unfold curvatureCovariant
  have he := h.2 a u hu
  dsimp only at he
  rw [he,(curvatureSpatial_built S).2 a u hu]
  rfl

/-- Local coefficients for the normal multiplication and the two scalar columns. -/
def localNormalAt (c a aZ lam : ℝ) (k : ℝ²) : EndC :=
  let col (i : Fin 2) := complexTriple
    ((c * k i) • rotR k + (aZ*a/lam) • rotR (EuclideanSpace.single i (1 : ℝ))) 0
  columns (col 0) (col 1) 0

def localPrimitiveAt (c aZ lam : ℝ) (k Dk : ℝ²) : EndC :=
  columns 0 0 (complexTriple ((c/lam) • rotR Dk + aZ • k) 0)

def speedNormalAt (δ lam : ℝ) (k : ℝ²) : EndC :=
  columns 0 0 (complexTriple ((δ/lam) • rotR k) 0)

def meanTangentNormalAt (lam : ℝ) (V' : ℝ²) : EndC :=
  columns 0 0 (complexTriple (lam⁻¹ • V') 0)

theorem localNormalAt_eval (c a aZ lam : ℝ) (k y : ℝ²) (γ : ℝ) :
    localNormalAt c a aZ lam k (complexTriple y γ) =
      complexTriple (c • (⟪k,y⟫_ℝ • rotR k) + (aZ*a/lam) • rotR y) 0 := by
  have hi : ⟪k,y⟫_ℝ = k 0 * y 0 + k 1*y 1 := by
    rw [PiLp.inner_apply,Fin.sum_univ_two]
    simp [mul_comm]
  rw [localNormalAt,columns_apply,smul_zero,add_zero,hi]
  simp_rw [rotR_apply]
  ext i
  fin_cases i <;> simp [complexTriple,Complex.ofReal_add,Complex.ofReal_mul,smul_eq_mul] <;> ring

end GPFilament.Coordinate
