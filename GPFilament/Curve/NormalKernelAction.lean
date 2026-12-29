/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalKernelActual
import all GPFilament.Curve.SymbolData

/-! # Action of the regular coefficient families on the normal field and its lift -/

@[expose] public section

open Set MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel.KernelFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndR" => (ℝ² →L[ℝ] ℝ²)

local instance : CompleteSpace EndR := FiniteDimensional.completeSpace ℝ EndR

variable {L : ℝ} [Fact (0 < L)]
variable {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (T : IsFramedLoop L lam a Γ e₁ e₂)
variable (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0)
local notation "u" => toCircle L (symbolJet a Γ e₁)
local notation "d" => framedData lam a

def halfProject (L : ℝ) [Fact (0 < L)] : ℝ → Field.HalfPeriod L :=
  projIcc (-(L/2)) (L/2) (by linarith [Fact.out (p := 0 < L)])

theorem halfProject_of_mem {h : ℝ} (hh : h ∈ Field.HalfPeriod L) : halfProject L h = ⟨h,hh⟩ :=
  projIcc_of_mem _ hh

theorem complexLogCoefficient (k : ℝ²) : complexEnd ((2 : ℝ) • logCoefficientCLM k) = curvatureLog k := by
  have hr (x : ℝ²) : ⟪k, x⟫_ℝ = k 0 * x 0 + k 1 * x 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, mul_comm]
  have h₀ (x : ℂ²) := (curvatureLog_entries k x).1
  have h₁ (x : ℂ²) := (curvatureLog_entries k x).2
  ext x j
  change (complexColumns (complexComponents (((2 : ℝ) • logCoefficientCLM k) !₂[1, 0]))
    (complexComponents (((2 : ℝ) • logCoefficientCLM k) !₂[0, 1])) x) j = _
  rw [complexColumns_apply]
  fin_cases j
  · change x 0 * complexComponents (((2 : ℝ) • logCoefficientCLM k) !₂[1, 0]) 0 +
      x 1 * complexComponents (((2 : ℝ) • logCoefficientCLM k) !₂[0, 1]) 0 = curvatureLog k x 0
    rw [h₀]
    simp [complexComponents_apply, logCoefficientCLM_apply, logCoefficient, hr, rotR_apply]
    ring
  · change x 0 * complexComponents (((2 : ℝ) • logCoefficientCLM k) !₂[1, 0]) 1 +
      x 1 * complexComponents (((2 : ℝ) • logCoefficientCLM k) !₂[0, 1]) 1 = curvatureLog k x 1
    rw [h₁]
    simp [complexComponents_apply, logCoefficientCLM_apply, logCoefficient, hr, rotR_apply]
    ring

include T hne

local notation "k" => normalCurvature lam Γ e₁ e₂

theorem logMatrix_actual (s : ℝ) (h : Field.HalfPeriod L) :
    logMatrix.value u ((s : AddCircle L),h) = curvatureLog (k s) := by
  rw [logMatrix, value_complexEnd _ (symbolJet_mem_symbolDomain T hne), value_map _ _ (symbolJet_mem_symbolDomain T hne),
    curvature_actual T hne, complexLogCoefficient]

theorem liftSource_actual (s : ℝ) (h : Field.HalfPeriod L) (y : ℝ²) :
    liftSource.value u ((s : AddCircle L),h) (complexComponents y) =
      !₂[((lam * ⟪k s, y⟫_ℝ : ℝ) : ℂ), 0] := by
  have hu := symbolJet_mem_symbolDomain T hne
  rw [liftSource, value_complexEnd _ hu, complexEnd_complexComponents, value_smul _ _ hu, smul_apply,
    value_rankOne_apply _ _ hu, curvature_actual T hne, speed_actual T hne, value_map _ _ hu, smul_smul]
  ext j
  fin_cases j <;> simp [complexComponents_apply]

theorem endpoint_actual (s : ℝ) (h : Field.HalfPeriod L) (y : ℝ²) :
    (endpoint.complexEndFamily).value u ((s : AddCircle L),h) (complexComponents y) =
      complexComponents (lam⁻¹ ^ 3 • thirdRemainder (fun r => coeffALinear (d s Γ e₁ e₂ r)) h.val
        (rotate (a*h.val) y)) := by
  have hu := symbolJet_mem_symbolDomain T hne
  rw [value_complexEnd _ hu, complexEnd_complexComponents, endpoint, value_smul _ _ hu, value_compEnd _ _ hu,
    inverseSpeedPower_actual T hne, aTaylor_actual T hne, rotation_actual T hne]
  rfl

theorem shiftedNormal_actual (s : ℝ) (h : Field.HalfPeriod L) (y : ℝ²) :
    let v := rotate (a * h.val) y
    let b := thirdRemainder (fun r => coeffBLinear (d s Γ e₁ e₂ r)) h.val
    let a' := deriv (thirdRemainder (fun r => coeffALinear (d s Γ e₁ e₂ r))) h.val
    let dk := offsetDifference (parallelCurvature lam a s Γ e₁ e₂) h.val
    shiftedNormal.value u ((s : AddCircle L),h) (complexComponents y) =
      complexComponents (lam⁻¹^2 • b v - lam⁻¹^3 • a' v - (⟪dk,v⟫_ℝ / 2) • rotR (k s)) := by
  have hu := symbolJet_mem_symbolDomain T hne
  dsimp only
  rw [shiftedNormal, value_complexEnd _ hu, complexEnd_complexComponents, value_compEnd _ _ hu,
    ContinuousLinearMap.comp_apply, rotation_actual T hne, value_sub _ _ hu, value_sub _ _ hu, sub_apply,
    sub_apply, value_smul _ _ hu, value_smul _ _ hu, smul_apply, smul_apply, value_realScale _ _ hu, smul_apply,
    value_rankOne_apply _ _ hu, curvatureDifference_actual T hne, rotCurvature, value_map _ _ hu, curvature_actual T hne,
    bTaylor_actual T hne, aTaylorOffset_actual T hne, inverseSpeedPower_actual T hne, inverseSpeedPower_actual T hne,
    smul_smul]
  congr 2
  ring_nf

theorem shiftedLift_actual (s : ℝ) (h : Field.HalfPeriod L) (φ η : ℝ) :
    shiftedLift.value u ((s : AddCircle L),h) (complexComponents !₂[φ,η]) =
      complexComponents (φ • (lam⁻¹^2 • thirdRemainder (fun r => coeffD (d s Γ e₁ e₂ r)) h.val)) := by
  have hu := symbolJet_mem_symbolDomain T hne
  rw [shiftedLift, value_complexEnd _ hu, complexEnd_complexComponents, value_columns_apply _ _ hu,
    value_smul _ _ hu, value_zero, inverseSpeedPower_actual T hne, dTaylor_actual T hne]
  simp

omit T hne in
theorem value_moment_apply (P : KernelFamily L EndR) (u₀ : C(AddCircle L, SymbolJet))
    (p : Field.OffsetSpace L) (y : ℝ²) :
    P.moment.value u₀ p y = ∫ h : Field.HalfPeriod L, h.val.sign • (P.value u₀ (p.1,h)) y ∂Field.intervalMeasure := by
  let A := ContinuousLinearMap.apply ℝ ℝ² y
  change A ((signedMoment (P.val u₀)) p.1).1 = _
  let B : EndR × EndR →L[ℝ] ℝ² := A.comp (ContinuousLinearMap.fst ℝ EndR EndR)
  change B (signedMoment (P.val u₀) p.1) = _
  rw [← signedMoment_map B, signedMoment_apply]
  rfl

theorem localNormal_actual (s : ℝ) (h : Field.HalfPeriod L) (y : ℝ²) :
    let c (r : ℝ) := thirdRemainder (fun r' => coeffCLinear (d s Γ e₁ e₂ r')) r
    let a₀ := thirdRemainder (fun r => coeffALinear (d s Γ e₁ e₂ r)) 0
    let nΓ := tangentialField L lam Γ s
    localNormal.value u ((s : AddCircle L),h) (complexComponents y) =
      complexComponents ((∫ r in -(L/2)..L/2, r.sign • lam⁻¹^2 • c r y) -
        (2 : ℝ) • (lam⁻¹^3 • a₀ y) - ⟪k s, y⟫_ℝ • rotR (k s) - (nΓ * a / lam) • rotR y) := by
  have hu := symbolJet_mem_symbolDomain T hne
  dsimp only
  rw [localNormal, value_complexEnd _ hu, complexEnd_complexComponents, value_sub _ _ hu, sub_apply,
    value_sub _ _ hu, sub_apply, value_sub _ _ hu, sub_apply, value_realScale _ _ hu,
    smul_apply, value_restrictOffset, endpoint, value_smul _ _ hu, smul_apply, value_compEnd _ _ hu,
    ContinuousLinearMap.comp_apply, inverseSpeedPower_actual T hne, rotation_actual T hne, aTaylor_actual T hne,
    show (offsetZero (L := L)).val = 0 from rfl, mul_zero, rotate_zero,
    value_rankOne_apply _ _ hu, rotCurvature, value_map _ _ hu, curvature_actual T hne,
    value_map _ _ hu, value_zip, value_zip, inverseSpeed_actual T hne, connection_actual T hne,
    tangentPart_actual T hne, smul_apply, value_moment_apply]
  simp_rw [value_smul _ _ hu, smul_apply, inverseSpeedPower_actual T hne, cTaylor_actual T hne]
  rw [Field.integral_intervalMeasure (by linarith [Fact.out (p := 0 < L)])
    (fun r => r.sign • lam⁻¹^2 • (thirdRemainder (fun r' => coeffCLinear (d s Γ e₁ e₂ r')) r) y)]
  rw [div_eq_mul_inv]
  congr 3
  ring

theorem localLift_actual (s : ℝ) (h : Field.HalfPeriod L) (φ η : ℝ) :
    let e := thirdRemainder (fun r => coeffE (d s Γ e₁ e₂ r))
    let f := thirdRemainder (fun r => coeffF (d s Γ e₁ e₂ r))
    let nΓ := tangentialField L lam Γ s
    localLift.value u ((s : AddCircle L),h) (complexComponents !₂[φ,η]) =
      complexComponents (φ • ((∫ r in -(L/2)..L/2, r.sign • lam⁻¹^2 • e r) - nΓ • k s) +
        η • ((∫ r in -(L/2)..L/2, r.sign • lam⁻¹^3 • f r) + lam⁻¹ • rotR (k s))) := by
  have hu := symbolJet_mem_symbolDomain T hne
  dsimp only
  rw [localLift, value_complexEnd _ hu, complexEnd_complexComponents, value_columns_apply _ _ hu,
    value_sub _ _ hu, value_add _ _ hu, value_smul _ _ hu, value_smul _ _ hu, inverseSpeed_actual T hne,
    tangentPart_actual T hne, rotCurvature, value_map _ _ hu, curvature_actual T hne,
    value_moment, value_moment]
  simp_rw [value_smul _ _ hu, inverseSpeedPower_actual T hne, eTaylor_actual T hne, fTaylor_actual T hne]
  rw [Field.integral_intervalMeasure (by linarith [Fact.out (p := 0 < L)])
      (fun r => r.sign • lam⁻¹^2 • (thirdRemainder (fun r' => coeffE (d s Γ e₁ e₂ r')) r)),
    Field.integral_intervalMeasure (by linarith [Fact.out (p := 0 < L)])
      (fun r => r.sign • lam⁻¹^3 • (thirdRemainder (fun r' => coeffF (d s Γ e₁ e₂ r')) r))]
  rfl

end GPFilament.NormalKernel.KernelFamily
