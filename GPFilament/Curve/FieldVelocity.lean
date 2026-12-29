/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldMaps

/-! # The lifted normal velocity and the background-coordinate vector field -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

namespace GPFilament.FieldVelocity

open FieldChart FieldRecovery FieldMaps
open scoped Real

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

abbrev row (j : Fin 3) : FieldJet → ℝ³ := Field.jetProjection j

theorem row_smooth (j : Fin 3) : ContDiff ℝ ∞ (row j) :=
  (Field.jetProjection j).contDiff

theorem row_actual (j : Fin 3) (c : ℝ → ℝ³) (s : ℝ) :
    row j (fieldJet c s) = iteratedDeriv (j+1) c s := rfl

abbrev NormalInput := J × FieldJet × ℝ³

def normalDomain : Set NormalInput := {x | 0 < x.1.2.2}

def normalVelocity (L : ℝ) (x : NormalInput) : ℝ³ :=
  let v := row 0 x.2.1
  let w := row 1 x.2.1
  let lam := x.1.2.2
  let δ := x.1.1.2.2.1
  let C := x.1.1.2.2.2
  ((1 + δ * (Real.log (L*lam) + C)) * (lam^3)⁻¹) • Field.cross v w +
    δ • (x.2.2 - (⟪x.2.2,lam⁻¹ • v⟫_ℝ / lam) • v)

def normalData (L : ℝ) (x : NormalInput) : ℝ³ × ℝ :=
  (normalVelocity L x,⟪row 1 x.2.1,normalVelocity L x⟫_ℝ / x.1.2.2)

theorem normalDomain_open : IsOpen normalDomain := isOpen_lt continuous_const continuous_fst.snd.snd

theorem normalData_smooth : ContDiffOn ℝ ∞ (normalData L) normalDomain := by
  let v (x : NormalInput) := row 0 x.2.1
  let w (x : NormalInput) := row 1 x.2.1
  let lam (x : NormalInput) := x.1.2.2
  let δ (x : NormalInput) := x.1.1.2.2.1
  let C (x : NormalInput) := x.1.1.2.2.2
  have hv : ContDiff ℝ ∞ v := (row_smooth 0).comp contDiff_snd.fst
  have hw : ContDiff ℝ ∞ w := (row_smooth 1).comp contDiff_snd.fst
  have hl : ContDiff ℝ ∞ lam := contDiff_fst.snd.snd
  have hδ : ContDiff ℝ ∞ δ := contDiff_fst.fst.snd.snd.fst
  have hC : ContDiff ℝ ∞ C := contDiff_fst.fst.snd.snd.snd
  have hlne (x : NormalInput) (hx : x ∈ normalDomain) : lam x ≠ 0 :=
    (show 0 < lam x from hx).ne'
  have hlog : ContDiffOn ℝ ∞ (fun x ↦ Real.log (L*lam x)) normalDomain :=
    ((contDiff_const.mul hl).contDiffOn).log fun x hx ↦ mul_ne_zero (Fact.out : 0 < L).ne' (hlne x hx)
  have hfactor := ((contDiffOn_const (c := (1 : ℝ))).add (hδ.contDiffOn.mul (hlog.add hC.contDiffOn))).mul
    ((hl.pow 3).contDiffOn.inv fun x hx ↦ pow_ne_zero _ (hlne x hx))
  have hcross : ContDiff ℝ ∞ (fun x ↦ Field.cross (v x) (w x)) :=
    (Field.cross.contDiff.comp hv).clm_apply hw
  have htan := (hl.contDiffOn.inv hlne).smul hv.contDiffOn
  have hfield : ContDiff ℝ ∞ (fun x : NormalInput ↦ x.2.2) := contDiff_snd.snd
  have hcoef := (hfield.contDiffOn.inner ℝ htan).div hl.contDiffOn hlne
  have hY : ContDiffOn ℝ ∞ (normalVelocity L) normalDomain :=
    (hfactor.smul hcross.contDiffOn).add
      (hδ.contDiffOn.smul (hfield.contDiffOn.sub (hcoef.smul hv.contDiffOn)))
  exact hY.prodMk ((hw.contDiffOn.inner ℝ hY).div hl.contDiffOn hlne)

abbrev RelativeInput := J × FieldJet × (ℝ³ × ℝ) × ℝ

def relativeDomain : Set RelativeInput := {u | 0 < u.1.2.2}

def driftAt (x : J) : ℝ³ :=
  x.1.2.1 0 3 + x.2.1 • x.1.2.1 1 3 +
    x.1.1.1 0 0 • x.1.2.1 0 4 + x.1.1.1 0 1 • x.1.2.1 0 5

def relativeAt (x : RelativeInput) : ℝ³ :=
  x.2.2.1.1 + (x.2.2.2 / x.1.2.2) • row 0 x.2.1 - driftAt x.1

def coordinates (x : RelativeInput) : ℝ² × ℝ :=
  (!₂[⟪relativeAt x,x.1.1.2.1 0 1⟫_ℝ,⟪relativeAt x,x.1.1.2.1 0 2⟫_ℝ],
    ⟪relativeAt x,x.1.1.2.1 0 0⟫_ℝ)

theorem relativeDomain_open : IsOpen relativeDomain := isOpen_lt continuous_const continuous_fst.snd.snd

theorem driftAt_smooth : ContDiff ℝ ∞ driftAt := by
  have hc (i : Fin 11) (j : Fin 6) : ContDiff ℝ ∞ (fun u : J ↦ u.1.2.1 i j) :=
    (contDiff_apply_apply ℝ i j).comp contDiff_fst.snd.fst
  have hf (j : Fin 2) : ContDiff ℝ ∞ (fun u : J ↦ u.1.1.1 0 j) :=
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp
      ((contDiff_apply ℝ _ 0).comp contDiff_fst.fst.fst)
  exact ((((hc 0 3).add (contDiff_snd.fst.smul (hc 1 3))).add
    ((hf 0).smul (hc 0 4))).add ((hf 1).smul (hc 0 5)))

theorem coordinates_smooth : ContDiffOn ℝ ∞ coordinates relativeDomain := by
  have hspeed (x : RelativeInput) (hx : x ∈ relativeDomain) : x.1.2.2 ≠ 0 :=
    (show 0 < x.1.2.2 from hx).ne'
  have hq : ContDiffOn ℝ ∞ (fun x : RelativeInput ↦ x.2.2.2 / x.1.2.2) relativeDomain :=
    contDiff_snd.snd.snd.contDiffOn.div contDiff_fst.snd.snd.contDiffOn hspeed
  have hV : ContDiffOn ℝ ∞ relativeAt relativeDomain :=
    (contDiff_snd.snd.fst.fst.contDiffOn.add
      (hq.smul ((row_smooth 0).comp contDiff_snd.fst).contDiffOn)).sub
        (driftAt_smooth.comp contDiff_fst).contDiffOn
  have hi (j : Fin 6) : ContDiffOn ℝ ∞ (fun x : RelativeInput ↦ ⟪relativeAt x,x.1.1.2.1 0 j⟫_ℝ)
      relativeDomain :=
    hV.inner ℝ ((contDiff_apply_apply ℝ (0 : Fin 11) j).comp contDiff_fst.fst.snd.fst).contDiffOn
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv
  refine ((e.contDiff.comp_contDiffOn ?_).prodMk (hi 0))
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact hi 1
  · exact hi 2

def normalMap {r ρ R K : ℝ} (S : Solver L r ρ R K) (N : Path L FieldJet → Path L ℝ³)
    (u : Path L InputJet) : Path L (ℝ³ × ℝ) :=
  superposition normalDomain (normalData L) ((addChart S u).prodMk ((jets S u).prodMk (N (jets S u))))

def primitiveMap (w : Path L (ℝ³ × ℝ)) : Path L ℝ :=
  ChartPrimitive.primitive (superposition univ Prod.snd w)

def coordinateMap {r ρ R K : ℝ} (S : Solver L r ρ R K) (N : Path L FieldJet → Path L ℝ³)
    (u : Path L InputJet) : Path L (ℝ² × ℝ) :=
  let w := normalMap S N u
  superposition relativeDomain coordinates
    ((addChart S u).prodMk ((jets S u).prodMk (w.prodMk (primitiveMap w))))

def finalMap (w : Path L (ℝ² × ℝ)) : Path L (ℝ² × ℝ) :=
  (superposition univ Prod.fst w).prodMk
    (ContinuousMap.const _ (ChartPrimitive.mean (superposition univ Prod.snd w)))

theorem normalMap_built {r ρ R K : ℝ} (S : Solver L r ρ R K) {N : Path L FieldJet → Path L ℝ³}
    (hN₁ : ContDiffOn ℝ ∞ N (fieldDomain L)) (hN₂ : TranslationEquivariant (fieldDomain L) N) :
    Built (ready S) (normalMap S N) := by
  have hA := (addChart_built S).mono (V := ready S) fun _ hu ↦ hu.1.1
  have hJ := (jets_built S).mono (V := ready S) fun _ hu ↦ hu.1
  have hN : Built (fieldDomain L) N := ⟨hN₁,fun a u hu ↦ (hN₂ a u hu).2⟩
  apply (Built.pointwise normalDomain_open normalData_smooth).comp
    (hA.pair (hJ.pair (hN.comp hJ fun _ hu ↦ hu.2)))
  intro u hu x
  exact hu.1.2.1

theorem primitive_built : Built (L := L) univ primitiveMap := by
  have hP : Built univ (ChartPrimitive.primitive (L := L)) :=
    ⟨(ChartPrimitive.primitive (L := L)).contDiff.contDiffOn,fun a u _ ↦ ChartPrimitive.primitive_translateCircle u a⟩
  exact hP.comp (Built.global contDiff_snd) (mapsTo_univ _ _)

theorem coordinateMap_built {r ρ R K : ℝ} (S : Solver L r ρ R K) {N : Path L FieldJet → Path L ℝ³}
    (hN₁ : ContDiffOn ℝ ∞ N (fieldDomain L)) (hN₂ : TranslationEquivariant (fieldDomain L) N) :
    Built (ready S) (coordinateMap S N) := by
  have hA := (addChart_built S).mono (V := ready S) fun _ hu ↦ hu.1.1
  have hJ := (jets_built S).mono (V := ready S) fun _ hu ↦ hu.1
  have hV := normalMap_built S hN₁ hN₂
  apply (Built.pointwise relativeDomain_open coordinates_smooth).comp
    (hA.pair (hJ.pair (hV.pair (primitive_built.comp hV (mapsTo_univ _ _)))))
  intro u hu x
  exact hu.1.2.1

theorem finalMap_built : Built (L := L) univ finalMap := by
  apply (Built.global contDiff_fst).pair
  have hm : Built univ (fun w : Path L ℝ ↦ ContinuousMap.const (AddCircle L) (ChartPrimitive.mean w)) := by
    refine ⟨((ContinuousLinearMap.const (R := ℝ) (M := ℝ) (AddCircle L) : ℝ →L[ℝ] Path L ℝ).contDiff.comp
      (ChartPrimitive.mean (L := L)).contDiff).contDiffOn,fun a u _ ↦ ?_⟩
    dsimp only
    rw [ChartPrimitive.mean_translateCircle]
    ext x
    rfl
  exact hm.comp (Built.global contDiff_snd) (mapsTo_univ _ _)

end GPFilament.FieldVelocity

end
