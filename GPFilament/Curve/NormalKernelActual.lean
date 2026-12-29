/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalKernelTerms
import all GPFilament.Curve.SymbolData

/-! # Evaluation of the remainder coefficients on framed curves -/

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
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

local instance : CompleteSpace EndR := FiniteDimensional.completeSpace ℝ EndR

variable {L : ℝ} [Fact (0 < L)]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def value (P : KernelFamily L E) (u : C(AddCircle L, SymbolJet)) (x : Field.OffsetSpace L) : E := (P.val u x).1

@[simp] theorem value_zip (P : KernelFamily L E) (Q : KernelFamily L F)
    (u : C(AddCircle L, SymbolJet)) (p : Field.OffsetSpace L) :
    (P.zip Q).value u p = (P.value u p, Q.value u p) := rfl

@[simp] theorem value_map {f : E → F} (hf : ContDiff ℝ ∞ f) (P : KernelFamily L E)
    {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) :
    (P.map hf).value u p = f (P.value u p) := map_value hf P hu p

@[simp] theorem value_add (P Q : KernelFamily L E) {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L)
    (p : Field.OffsetSpace L) : (P.add Q).value u p = P.value u p + Q.value u p := by
  rw [add, value_map _ _ hu]
  rfl

@[simp] theorem value_sub (P Q : KernelFamily L E) {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L)
    (p : Field.OffsetSpace L) : (P.sub Q).value u p = P.value u p - Q.value u p := by
  rw [sub, value_map _ _ hu]
  rfl

@[simp] theorem value_smul (P : KernelFamily L ℝ) (Q : KernelFamily L E) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) :
    (P.smul Q).value u p = P.value u p • Q.value u p := by
  rw [smul, value_map _ _ hu]
  rfl

@[simp] theorem value_realScale (c : ℝ) (P : KernelFamily L E) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) :
    (P.realScale c).value u p = c • P.value u p := value_map _ _ hu p

@[simp] theorem value_zero (u : C(AddCircle L, SymbolJet)) (p : Field.OffsetSpace L) :
    (zero : KernelFamily L E).value u p = 0 := rfl

@[simp] theorem value_restrictOffset (P : KernelFamily L E) (h : Field.HalfPeriod L)
    (u : C(AddCircle L, SymbolJet)) (p : Field.OffsetSpace L) :
    (P.restrictOffset h).value u p = P.value u (p.1,h) := rfl

@[simp] theorem value_moment [CompleteSpace E] (P : KernelFamily L E) (u : C(AddCircle L, SymbolJet))
    (p : Field.OffsetSpace L) :
    P.moment.value u p = ∫ h : Field.HalfPeriod L, h.val.sign • P.value u (p.1,h) ∂Field.intervalMeasure := by
  change (ContinuousLinearMap.fst ℝ E E) (signedMoment (P.val u) p.1) = _
  rw [← signedMoment_map (ContinuousLinearMap.fst ℝ E E), signedMoment_apply]
  rfl

@[simp] theorem value_complexEnd (P : KernelFamily L EndR) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) :
    P.complexEndFamily.value u p = complexEnd (P.value u p) := value_map _ _ hu p

@[simp] theorem value_compEnd (P Q : KernelFamily L EndR) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) :
    (P.compEnd Q).value u p = (P.value u p).comp (Q.value u p) := by
  rw [compEnd, value_map _ _ hu]
  rfl

@[simp] theorem value_columns_apply (P Q : KernelFamily L ℝ²) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) (x : ℝ²) :
    (P.columnsFamily Q).value u p x = x 0 • P.value u p + x 1 • Q.value u p := by
  rw [columnsFamily, value_map _ _ hu]
  rfl

@[simp] theorem value_rankOne_apply (P Q : KernelFamily L ℝ²) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) (x : ℝ²) :
    (P.rankOneFamily Q).value u p x = ⟪P.value u p, x⟫_ℝ • Q.value u p := by
  rw [rankOneFamily, value_map _ _ hu]
  rfl

@[simp] theorem value_inner (P Q : KernelFamily L ℝ³) {u : C(AddCircle L, SymbolJet)}
    (hu : u ∈ symbolDomain L) (p : Field.OffsetSpace L) :
    (P.innerFamily Q).value u p = ⟪P.value u p, Q.value u p⟫_ℝ := by
  rw [innerFamily, value_map _ _ hu]
  rfl

section Actual

variable {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (T : IsFramedLoop L lam a Γ e₁ e₂)
variable (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0)
local notation "u" => toCircle L (symbolJet a Γ e₁)
local notation "k" => normalCurvature lam Γ e₁ e₂
local notation "d" => framedData lam a

include T hne

theorem speed_actual (s : ℝ) (h : Field.HalfPeriod L) :
    speed.value u ((s : AddCircle L),h) = lam :=
  congrArg Prod.fst (pointKernelPair_actual (by decide : 0 + 1 ≤ 4) kernelSpeed_smooth T hne s h)

theorem inverseSpeed_actual (s : ℝ) (h : Field.HalfPeriod L) :
    inverseSpeed.value u ((s : AddCircle L),h) = lam⁻¹ :=
  congrArg Prod.fst (pointKernelPair_actual (by decide : 0 + 1 ≤ 4) kernelInverseSpeed_smooth T hne s h)

theorem inverseSpeedPower_actual (j : ℕ) (s : ℝ) (h : Field.HalfPeriod L) :
    (inverseSpeedPower j).value u ((s : AddCircle L),h) = lam⁻¹ ^ j := by
  rw [inverseSpeedPower, value_map _ _ (symbolJet_mem_symbolDomain T hne)]
  exact congrArg (fun x : ℝ => x ^ j) (inverseSpeed_actual T hne s h)

theorem rotation_actual (s : ℝ) (h : Field.HalfPeriod L) :
    rotation.value u ((s : AddCircle L),h) = rotate (a * h.val) :=
  congrArg Prod.fst (pointKernelPair_actual (by decide : 0 + 1 ≤ 4) kernelRotation_smooth T hne s h)

theorem tangent_actual (s : ℝ) (h : Field.HalfPeriod L) :
    tangent.value u ((s : AddCircle L),h) = framedTangent lam Γ s := by
  have hv := congrArg Prod.fst (pointKernelPair_actual (by decide : 0 + 1 ≤ 4)
    kernelUnitTangent_smooth T hne s h)
  refine hv.trans ?_
  change lam⁻¹ • iteratedDeriv 1 Γ s = lam⁻¹ • deriv Γ s
  rw [iteratedDeriv_one]

theorem curvature_actual (s : ℝ) (h : Field.HalfPeriod L) :
    curvature.value u ((s : AddCircle L),h) = k s := by
  have hv := congrArg Prod.fst (pointKernelPair_actual (by decide : 0 + 1 ≤ 4)
    kernelCurvature_smooth T hne s offsetZero)
  change curvature.value u ((s : AddCircle L),h) = _
  refine hv.trans ?_
  dsimp only
  rw [kernelJetData_actual T, show offsetZero.val = 0 from rfl]
  change rotate (a * 0) (k (s+0)) = _
  rw [mul_zero, rotate_zero, add_zero]

theorem tangentPart_actual (s : ℝ) (h : Field.HalfPeriod L) :
    tangentPart.value u ((s : AddCircle L),h) = tangentialField L lam Γ s := by
  rw [tangentPart, value_inner _ _ (symbolJet_mem_symbolDomain T hne), tangent_actual T hne]
  change ⟪(loopFieldPair u (s : AddCircle L)).1, framedTangent lam Γ s⟫_ℝ = _
  rw [loopFieldPair_actual T hne]
  rfl

theorem connection_actual (s : ℝ) (h : Field.HalfPeriod L) :
    connection.value u ((s : AddCircle L),h) = a :=
  congrArg Prod.fst (pointKernelPair_actual (by decide : 0 + 1 ≤ 4) kernelConnection_smooth T hne s h)

theorem aTaylor_actual (s : ℝ) (h : Field.HalfPeriod L) :
    aTaylor.value u ((s : AddCircle L),h) = thirdRemainder (fun r => coeffALinear (d s Γ e₁ e₂ r)) h.val :=
  congrArg Prod.fst (aTaylorPair_actual T hne s h)

theorem aTaylorOffset_actual (s : ℝ) (h : Field.HalfPeriod L) :
    aTaylorOffset.value u ((s : AddCircle L),h) = deriv (thirdRemainder (fun r => coeffALinear (d s Γ e₁ e₂ r))) h.val :=
  congrArg Prod.fst (aTaylorOffsetPair_actual T hne s h)

theorem bTaylor_actual (s : ℝ) (h : Field.HalfPeriod L) :
    bTaylor.value u ((s : AddCircle L),h) = thirdRemainder (fun r => coeffBLinear (d s Γ e₁ e₂ r)) h.val := by
  have hv := congrArg Prod.fst (taylorKernelPair_actual kernelBLinear_smooth T hne s h)
  exact hv.trans (by dsimp only; simp_rw [kernelJetData_actual T])

theorem cTaylor_actual (s : ℝ) (h : Field.HalfPeriod L) :
    cTaylor.value u ((s : AddCircle L),h) = thirdRemainder (fun r => coeffCLinear (d s Γ e₁ e₂ r)) h.val := by
  have hv := congrArg Prod.fst (taylorKernelPair_actual kernelCLinear_smooth T hne s h)
  exact hv.trans (by dsimp only; simp_rw [kernelJetData_actual T])

theorem dTaylor_actual (s : ℝ) (h : Field.HalfPeriod L) :
    dTaylor.value u ((s : AddCircle L),h) = thirdRemainder (fun r => coeffD (d s Γ e₁ e₂ r)) h.val := by
  have hv := congrArg Prod.fst (taylorKernelPair_actual (kernelMiddle_smooth 0).2.2.1 T hne s h)
  exact hv.trans (by dsimp only; simp_rw [kernelJetData_actual T])

theorem eTaylor_actual (s : ℝ) (h : Field.HalfPeriod L) :
    eTaylor.value u ((s : AddCircle L),h) = thirdRemainder (fun r => coeffE (d s Γ e₁ e₂ r)) h.val := by
  have hv := congrArg Prod.fst (taylorKernelPair_actual (kernelMiddle_smooth 0).2.2.2.1 T hne s h)
  exact hv.trans (by dsimp only; simp_rw [kernelJetData_actual T])

theorem fTaylor_actual (s : ℝ) (h : Field.HalfPeriod L) :
    fTaylor.value u ((s : AddCircle L),h) = thirdRemainder (fun r => coeffF (d s Γ e₁ e₂ r)) h.val := by
  have hv := congrArg Prod.fst (taylorKernelPair_actual (kernelMiddle_smooth 0).2.2.2.2 T hne s h)
  exact hv.trans (by dsimp only; simp_rw [kernelJetData_actual T])

theorem curvatureDifference_actual (s : ℝ) (h : Field.HalfPeriod L) :
    curvatureDifference.value u ((s : AddCircle L),h) = offsetDifference (parallelCurvature lam a s Γ e₁ e₂) h.val :=
  congrArg Prod.fst (curvatureDifferencePair_actual T hne s h)

end Actual

end GPFilament.NormalKernel.KernelFamily
