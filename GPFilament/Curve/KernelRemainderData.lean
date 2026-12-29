/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.KernelAverageDeriv
public import GPFilament.Curve.ReducedTaylor

/-! # The value and spatial derivative of each Taylor coefficient of the remainder -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def taylorWeight : C(Field.UnitInterval, ℝ) :=
  ⟨fun r => (1 - r.val)^2 / 2, by fun_prop⟩

def reducedTaylorWeight : C(Field.UnitInterval, ℝ) :=
  ⟨fun r => 1 - r.val, by fun_prop⟩

def reducedTaylorDerivWeight : C(Field.UnitInterval, ℝ) :=
  ⟨fun r => r.val * (1 - r.val), by fun_prop⟩

/-- Sample the third Taylor remainder and its spatial derivative on continuous independent jets. -/
def taylorKernelPair (f : KernelJet 0 → E) (u : C(AddCircle L, SymbolJet)) : C(Field.OffsetSpace L, E × E) :=
  averageKernelPair (by decide : 3 + 1 ≤ 4) (kernelOffsetIterate f 3) taylorWeight u

theorem taylorKernelPair_smooth {f : KernelJet 0 → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain 0)) :
    ContDiffOn ℝ ∞ (taylorKernelPair (L := L) f) (symbolDomain L) :=
  averageKernelPair_smooth (by decide) (kernelOffsetIterate_smooth hf 3) taylorWeight

theorem taylorKernelPair_translate {f : KernelJet 0 → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain 0))
    {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) (a : ℝ) (p : Field.OffsetSpace L) :
    taylorKernelPair f (translateCircle a u) p = taylorKernelPair f u (p.1 + (a : AddCircle L), p.2) :=
  averageKernelPair_translate (by decide) (kernelOffsetIterate_smooth hf 3) taylorWeight hu a p

variable [CompleteSpace E]

theorem taylorKernelPair_actual {f : KernelJet 0 → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain 0))
    {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    let c (t : ℝ) := thirdRemainder (fun r => f (actualKernelJet 0 lam a Γ e₁ t r)) h.val
    taylorKernelPair f (toCircle L (symbolJet a Γ e₁)) ((s : AddCircle L), h) = (c s, deriv c s) := by
  have he (t : ℝ) : (∫ r in (0 : ℝ)..1, ((1-r)^2/2) • kernelOffsetIterate f 3
      (actualKernelJet 3 lam a Γ e₁ t (r * h.val))) =
        thirdRemainder (fun x => f (actualKernelJet 0 lam a Γ e₁ t x)) h.val := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    dsimp only
    rw [kernelOffsetIterate_actual hf F 3 t (r*h.val) (hne _ _ (Field.scaleOffset h ⟨r, hr⟩).property)]
  have hv := averageKernelPair_actual (by decide : 3 + 1 ≤ 4) (kernelOffsetIterate_smooth hf 3)
    (fun r => (1-r)^2/2) (by fun_prop) F hne s h
  exact hv.trans (Prod.ext (he s) (congrArg (fun c : ℝ → E => deriv c s) (funext he)))

theorem taylorKernelPair_actual_contDiff_periodic {f : KernelJet 0 → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain 0))
    {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (h : Field.HalfPeriod L) :
    let c (t : ℝ) := thirdRemainder (fun r => f (actualKernelJet 0 lam a Γ e₁ t r)) h.val
    ContDiff ℝ 1 c ∧ Periodic c L := by
  have hcp := averageKernelPair_actual_contDiff_periodic (n := 3) (by decide) (kernelOffsetIterate_smooth hf 3)
    (fun r => (1-r)^2/2) (by fun_prop) F hne h
  have he : (fun t => ∫ r in (0 : ℝ)..1, ((1-r)^2/2) • kernelOffsetIterate f 3
      (actualKernelJet 3 lam a Γ e₁ t (r * h.val))) =
        fun t => thirdRemainder (fun x => f (actualKernelJet 0 lam a Γ e₁ t x)) h.val := by
    funext t
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    dsimp only
    rw [kernelOffsetIterate_actual hf F 3 t (r*h.val) (hne _ _ (Field.scaleOffset h ⟨r, hr⟩).property)]
  exact he ▸ hcp

local notation "EndR" => (ℝ² →L[ℝ] ℝ²)

local instance : CompleteSpace EndR := FiniteDimensional.completeSpace ℝ EndR

/-- The first Taylor remainder uses the reduced second derivative because the coefficient contains an offset factor. -/
def aTaylorPair (u : C(AddCircle L, SymbolJet)) : C(Field.OffsetSpace L, EndR × EndR) :=
  averageKernelPair (by decide : 2 + 1 ≤ 4) (kernelOffsetIterate (@kernelALinear 0) 2) reducedTaylorWeight u

/-- The offset derivative of the first Taylor remainder has a third derivative under the integral. -/
def aTaylorOffsetPair (u : C(AddCircle L, SymbolJet)) : C(Field.OffsetSpace L, EndR × EndR) :=
  averageKernelPair (by decide : 3 + 1 ≤ 4) (kernelOffsetIterate (@kernelALinear 0) 3) reducedTaylorDerivWeight u

theorem aTaylorPair_smooth : ContDiffOn ℝ ∞ (aTaylorPair (L := L)) (symbolDomain L) :=
  averageKernelPair_smooth (by decide) (kernelOffsetIterate_smooth kernelALinear_smooth 2) reducedTaylorWeight

theorem aTaylorOffsetPair_smooth : ContDiffOn ℝ ∞ (aTaylorOffsetPair (L := L)) (symbolDomain L) :=
  averageKernelPair_smooth (by decide) (kernelOffsetIterate_smooth kernelALinear_smooth 3) reducedTaylorDerivWeight

theorem aTaylorPair_translate {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) (a : ℝ)
    (p : Field.OffsetSpace L) :
    aTaylorPair (translateCircle a u) p = aTaylorPair u (p.1 + (a : AddCircle L), p.2) :=
  averageKernelPair_translate (by decide) (kernelOffsetIterate_smooth kernelALinear_smooth 2) reducedTaylorWeight hu a p

theorem aTaylorOffsetPair_translate {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) (a : ℝ)
    (p : Field.OffsetSpace L) :
    aTaylorOffsetPair (translateCircle a u) p = aTaylorOffsetPair u (p.1 + (a : AddCircle L), p.2) :=
  averageKernelPair_translate (by decide) (kernelOffsetIterate_smooth kernelALinear_smooth 3) reducedTaylorDerivWeight hu a p

omit [Fact (0 < L)] in
private theorem aTaylor_recovery {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    let c := thirdRemainder (fun r => coeffALinear (framedData lam a s Γ e₁ e₂ r))
    (∫ r in (0 : ℝ)..1, (1-r) • kernelOffsetIterate (@kernelALinear 0) 2
      (actualKernelJet 2 lam a Γ e₁ s (r * h.val))) = c h.val ∧
    (∫ r in (0 : ℝ)..1, (r * (1-r)) • kernelOffsetIterate (@kernelALinear 0) 3
      (actualKernelJet 3 lam a Γ e₁ s (r * h.val))) = deriv c h.val := by
  dsimp only
  let U := {r | dividedDiff Γ s r ≠ 0}
  let A (t : ℝ) := kernelALinear (actualKernelJet 0 lam a Γ e₁ s t)
  have hU : IsOpen U := isOpen_ne.preimage
    ((dividedDiff_continuous F.framed.smooth).comp (continuous_const.prodMk continuous_id))
  have ha : ContDiffOn ℝ ∞ A U := kernelALinear_smooth.comp
    ((actualKernelJet_contDiff F 0).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    (fun t ht => actualKernelJet_mem_domain F.framed.pos ht)
  have hs : h.val ∈ segmentDomain U := fun r hr => hne s _ (Field.scaleOffset h ⟨r, hr⟩).property
  have he (r : ℝ) : r • A r = coeffALinear (framedData lam a s Γ e₁ e₂ r) := by
    rw [← kernelJetData_actual (n := 0) F]
    exact kernelALinear_mul (actualKernelJet 0 lam a Γ e₁ s r)
  simp_rw [← he]
  constructor
  · rw [thirdRemainder_mul_offset hU ha hs]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    dsimp only
    rw [kernelOffsetIterate_actual kernelALinear_smooth F 2 s (r*h.val) (hs r hr)]
  · rw [deriv_thirdRemainder_mul_offset hU ha hs]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    dsimp only
    rw [kernelOffsetIterate_actual kernelALinear_smooth F 3 s (r*h.val) (hs r hr)]

theorem aTaylorPair_actual {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    let c (t : ℝ) := thirdRemainder (fun r => coeffALinear (framedData lam a t Γ e₁ e₂ r)) h.val
    aTaylorPair (toCircle L (symbolJet a Γ e₁)) ((s : AddCircle L), h) = (c s, deriv c s) := by
  have hv := averageKernelPair_actual (by decide : 2 + 1 ≤ 4) (kernelOffsetIterate_smooth kernelALinear_smooth 2)
    (fun r => 1-r) (by fun_prop) F hne s h
  exact hv.trans (Prod.ext (aTaylor_recovery F hne s h).1
    (congrArg (fun c : ℝ → EndR => deriv c s) (funext fun t => (aTaylor_recovery F hne t h).1)))

theorem aTaylorOffsetPair_actual {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    let c (t : ℝ) := deriv (thirdRemainder (fun r => coeffALinear (framedData lam a t Γ e₁ e₂ r))) h.val
    aTaylorOffsetPair (toCircle L (symbolJet a Γ e₁)) ((s : AddCircle L), h) = (c s, deriv c s) := by
  have hv := averageKernelPair_actual (by decide : 3 + 1 ≤ 4) (kernelOffsetIterate_smooth kernelALinear_smooth 3)
    (fun r => r*(1-r)) (by fun_prop) F hne s h
  exact hv.trans (Prod.ext (aTaylor_recovery F hne s h).2
    (congrArg (fun c : ℝ → EndR => deriv c s) (funext fun t => (aTaylor_recovery F hne t h).2)))

def curvatureDifferencePair (u : C(AddCircle L, SymbolJet)) : C(Field.OffsetSpace L, ℝ² × ℝ²) :=
  averageKernelPair (by decide : 1 + 1 ≤ 4) (kernelOffsetIterate (fun v => (kernelJetData (n := 0) v).curvatureShift) 1) 1 u

theorem curvatureDifferencePair_smooth :
    ContDiffOn ℝ ∞ (curvatureDifferencePair (L := L)) (symbolDomain L) :=
  averageKernelPair_smooth (by decide) (kernelOffsetIterate_smooth kernelCurvature_smooth 1) 1

theorem curvatureDifferencePair_translate {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) (a : ℝ)
    (p : Field.OffsetSpace L) :
    curvatureDifferencePair (translateCircle a u) p = curvatureDifferencePair u (p.1 + (a : AddCircle L), p.2) :=
  averageKernelPair_translate (by decide) (kernelOffsetIterate_smooth kernelCurvature_smooth 1) 1 hu a p

theorem curvatureDifferencePair_actual {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    let c (t : ℝ) := offsetDifference (parallelCurvature lam a t Γ e₁ e₂) h.val
    curvatureDifferencePair (toCircle L (symbolJet a Γ e₁)) ((s : AddCircle L), h) = (c s, deriv c s) := by
  have hv := averageKernelPair_actual (by decide : 1 + 1 ≤ 4) (kernelOffsetIterate_smooth kernelCurvature_smooth 1)
    (fun _ => 1) continuousOn_const F hne s h
  have he : (fun t => ∫ r in (0 : ℝ)..1, (1 : ℝ) • kernelOffsetIterate
        (fun v => (kernelJetData (n := 0) v).curvatureShift) 1 (actualKernelJet 1 lam a Γ e₁ t (r * h.val))) =
      fun t => offsetDifference (parallelCurvature lam a t Γ e₁ e₂) h.val := by
    funext t
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    dsimp only
    rw [one_smul, kernelOffsetIterate_actual kernelCurvature_smooth F 1 t (r*h.val)
      (hne _ _ (Field.scaleOffset h ⟨r, hr⟩).property), iteratedDeriv_one]
    simp_rw [kernelJetData_actual F]
    rfl
  exact hv.trans (Prod.ext (congrFun he s) (congrArg (fun c : ℝ → ℝ² => deriv c s) he))

end GPFilament.NormalKernel
