/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalKernelFamily

/-! # The shifted and local coefficients of the bounded normal-field remainder -/

@[expose] public section

open Set Function
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndR" => (ℝ² →L[ℝ] ℝ²)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

local instance : CompleteSpace EndR := FiniteDimensional.completeSpace ℝ EndR

variable {L : ℝ} [Fact (0 < L)]

namespace KernelFamily

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem map_value {f : E → F} (hf : ContDiff ℝ ∞ f) (P : KernelFamily L E)
    {u : C(AddCircle L, SymbolJet)} (_hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) :
    ((P.map hf).val u p).1 = f (P.val u p).1 := by
  unfold map mapOn
  exact congrArg Prod.fst (composeSpatialPair_apply isOpen_univ hf.contDiffOn
    (fun x => mem_univ (P.val u x).1) p)

theorem zip_value (P : KernelFamily L E) (Q : KernelFamily L F)
    (u : C(AddCircle L, SymbolJet)) (p : Field.OffsetSpace L) :
    ((P.zip Q).val u p).1 = ((P.val u p).1, (Q.val u p).1) := rfl

def add (P Q : KernelFamily L E) : KernelFamily L E :=
  (P.zip Q).map (contDiff_fst.add contDiff_snd)

def sub (P Q : KernelFamily L E) : KernelFamily L E :=
  (P.zip Q).map (contDiff_fst.sub contDiff_snd)

def smul (P : KernelFamily L ℝ) (Q : KernelFamily L E) : KernelFamily L E :=
  (P.zip Q).map (contDiff_fst.smul contDiff_snd)

def realScale (c : ℝ) (P : KernelFamily L E) : KernelFamily L E := P.map (contDiff_id.const_smul c)

def complexEndFamily (P : KernelFamily L EndR) : KernelFamily L EndC := P.map complexEnd.contDiff

def compEnd (P Q : KernelFamily L EndR) : KernelFamily L EndR :=
  (P.zip Q).map (((ContinuousLinearMap.compL ℝ ℝ² ℝ² ℝ²).contDiff.comp contDiff_fst).clm_apply contDiff_snd)

def columnsFamily (P Q : KernelFamily L ℝ²) : KernelFamily L EndR :=
  let A (j : Fin 2) := StrongDual.smulRightL ℝ ℝ² ℝ² (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ)
  (P.zip Q).map ((A 0).contDiff.comp contDiff_fst |>.add ((A 1).contDiff.comp contDiff_snd))

def zero : KernelFamily L E :=
  ⟨fun _ => 0, contDiffOn_const, fun _ _ _ _ => rfl, fun _ _ s _ => hasDerivAt_const s 0⟩

def innerFamily (P Q : KernelFamily L ℝ³) : KernelFamily L ℝ :=
  (P.zip Q).map (contDiff_fst.inner ℝ contDiff_snd)

def rankOneFamily (P Q : KernelFamily L ℝ²) : KernelFamily L EndR :=
  (P.zip Q).map (((StrongDual.smulRightL ℝ ℝ² ℝ²).contDiff.comp
    ((innerSL ℝ : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_fst)).clm_apply contDiff_snd)

theorem kernelSpeed_smooth : ContDiffOn ℝ ∞ (fun u : KernelJet 0 => u.2.2.1) (kernelJetDomain 0) := by
  fun_prop

def speed : KernelFamily L ℝ := ofPoint (by decide : 0 + 1 ≤ 4) kernelSpeed_smooth

theorem kernelInverseSpeed_smooth : ContDiffOn ℝ ∞ (fun u : KernelJet 0 => u.2.2.1⁻¹) (kernelJetDomain 0) :=
  kernelSpeed_smooth.inv (fun _ hu => hu.1.ne')

def inverseSpeed : KernelFamily L ℝ := ofPoint (by decide : 0 + 1 ≤ 4) kernelInverseSpeed_smooth

theorem kernelRotation_smooth :
    ContDiffOn ℝ ∞ (fun u : KernelJet 0 => rotate (u.2.2.2.1 * u.2.2.2.2)) (kernelJetDomain 0) := by
    apply contDiffOn_clm_apply.mpr
    intro v
    simp only [rotate_apply]
    fun_prop

def rotation : KernelFamily L EndR := ofPoint (by decide : 0 + 1 ≤ 4) kernelRotation_smooth

theorem kernelUnitTangent_smooth :
    ContDiffOn ℝ ∞ (fun u : KernelJet 0 => pointTangent u.2.2.1 u.1.1) (kernelJetDomain 0) := by
  have hl : ContDiffOn ℝ ∞ (fun u : KernelJet 0 => u.2.2.1⁻¹) (kernelJetDomain 0) :=
    (by fun_prop : ContDiff ℝ ∞ (fun u : KernelJet 0 => u.2.2.1)).contDiffOn.inv (fun _ hu => hu.1.ne')
  exact hl.smul (by fun_prop)

def tangent : KernelFamily L ℝ³ := ofPoint (by decide : 0 + 1 ≤ 4) kernelUnitTangent_smooth

def curvature : KernelFamily L ℝ² :=
  (ofPoint (by decide : 0 + 1 ≤ 4) kernelCurvature_smooth).restrictOffset offsetZero

def tangentPart : KernelFamily L ℝ := loopField.innerFamily tangent

def rotCurvature : KernelFamily L ℝ² := curvature.map rotR.contDiff

theorem kernelConnection_smooth : ContDiffOn ℝ ∞ (fun u : KernelJet 0 => u.2.2.2.1) (kernelJetDomain 0) := by
  fun_prop

def connection : KernelFamily L ℝ := ofPoint (by decide : 0 + 1 ≤ 4) kernelConnection_smooth

def inverseSpeedPower (j : ℕ) : KernelFamily L ℝ := inverseSpeed.map (contDiff_id.pow j)

def aTaylor : KernelFamily L EndR :=
  ofAverage (by decide : 2 + 1 ≤ 4) (kernelOffsetIterate_smooth kernelALinear_smooth 2) (fun r => 1-r) (by fun_prop)

def aTaylorOffset : KernelFamily L EndR :=
  ofAverage (by decide : 3 + 1 ≤ 4) (kernelOffsetIterate_smooth kernelALinear_smooth 3) (fun r => r*(1-r)) (by fun_prop)

def bTaylor : KernelFamily L EndR := ofTaylor kernelBLinear_smooth

def cTaylor : KernelFamily L EndR := ofTaylor kernelCLinear_smooth

def dTaylor : KernelFamily L ℝ² := ofTaylor (kernelMiddle_smooth 0).2.2.1

def eTaylor : KernelFamily L ℝ² := ofTaylor (kernelMiddle_smooth 0).2.2.2.1

def fTaylor : KernelFamily L ℝ² := ofTaylor (kernelMiddle_smooth 0).2.2.2.2

def curvatureDifference : KernelFamily L ℝ² :=
  ofAverage (by decide : 1 + 1 ≤ 4) (kernelOffsetIterate_smooth kernelCurvature_smooth 1) (fun _ => 1) continuousOn_const

def endpoint : KernelFamily L EndR := (inverseSpeedPower 3).smul (aTaylor.compEnd rotation)

def shiftedNormal : KernelFamily L EndC :=
  (((inverseSpeedPower 2).smul bTaylor).sub ((inverseSpeedPower 3).smul aTaylorOffset) |>.sub
    ((curvatureDifference.rankOneFamily rotCurvature).realScale (1/2)) |>.compEnd rotation).complexEndFamily

def localNormal : KernelFamily L EndC :=
  (((inverseSpeedPower 2).smul cTaylor).moment |>.sub ((endpoint.restrictOffset offsetZero).realScale 2) |>.sub
    (curvature.rankOneFamily rotCurvature) |>.sub
    ((inverseSpeed.zip (connection.zip tangentPart)).map
      (f := fun p : ℝ × ℝ × ℝ => (p.1 * p.2.1 * p.2.2) • rotR) (by fun_prop))).complexEndFamily

def shiftedLift : KernelFamily L EndC :=
  (((inverseSpeedPower 2).smul dTaylor).columnsFamily zero).complexEndFamily

def localLift : KernelFamily L EndC :=
  ((((inverseSpeedPower 2).smul eTaylor).moment.sub (tangentPart.smul curvature)).columnsFamily
    (((inverseSpeedPower 3).smul fTaylor).moment.add (inverseSpeed.smul rotCurvature))).complexEndFamily

def liftSource : KernelFamily L EndC :=
  (speed.smul (curvature.rankOneFamily (zero.map (f := fun _ : ℝ => !₂[1, 0]) contDiff_const))).complexEndFamily

def logMatrix : KernelFamily L EndC :=
  (curvature.map (f := fun k : ℝ² => (2 : ℝ) • logCoefficientCLM k) (by
    have h₁ : ContDiff ℝ ∞ (fun k : ℝ² => (innerSL ℝ k).smulRight (rotR k)) :=
      ((StrongDual.smulRightL ℝ ℝ² ℝ²).contDiff.comp
      (innerSL ℝ : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ).contDiff).clm_apply rotR.contDiff
    have hn : ContDiff ℝ ∞ (fun k : ℝ² => ‖k‖ ^ 2) := contDiff_norm_sq ℝ
    have h₂ : ContDiff ℝ ∞ (fun k : ℝ² => (3/8 * ‖k‖^2 : ℝ) • rotR) :=
      (contDiff_const.mul hn).smul contDiff_const
    exact ((h₁.const_smul (1/4 : ℝ)).sub h₂).const_smul (2 : ℝ))).complexEndFamily

end KernelFamily

end GPFilament.NormalKernel
