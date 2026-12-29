/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.KernelAverageDeriv
public import GPFilament.Curve.KernelMoments
import all GPFilament.Curve.FinitePart

/-! # The finite-part field and its first spatial derivative on the symbol jet domain -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

def kernelField (u : KernelJet 1) : ℝ³ := Field.source (u.2.1 (0,0), u.2.1 (0,1))

theorem kernelField_smooth : ContDiffOn ℝ ∞ kernelField (kernelJetDomain 1) :=
  Field.source_smooth.comp (by fun_prop) (fun _ hu => hu.2)

theorem kernelField_actual {lam a : ℝ} {Γ e₁ : ℝ → ℝ³} (s h : ℝ) :
    kernelField (actualKernelJet 1 lam a Γ e₁ s h) = fieldNumerator Γ s h := by
  simp only [kernelField, actualKernelJet, actualChordJet, Fin.val_zero, Fin.val_one, add_zero, zero_add,
    Nat.reduceAdd, zero_le, le_refl, ite_eq_left, iteratedDeriv_one, iteratedDeriv_succ (n := 1)]
  simp only [Field.source, Field.average, pow_zero, pow_one, one_smul]
  rfl

def loopFieldPair (u : C(AddCircle L, SymbolJet)) : C(AddCircle L, ℝ³ × ℝ³) :=
  signedMoment (averageKernelPair (by decide : 2 + 1 ≤ 4) (kernelOffsetDeriv kernelField) 1 u)

theorem loopFieldPair_smooth : ContDiffOn ℝ ∞ (loopFieldPair (L := L)) (symbolDomain L) :=
  (signedMoment (L := L) (E := ℝ³ × ℝ³)).contDiff.comp_contDiffOn
    (averageKernelPair_smooth (by decide) (kernelOffsetDeriv_smooth kernelField_smooth) 1)

theorem loopFieldPair_translate {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) (a : ℝ) :
    loopFieldPair (translateCircle a u) = translateCircle a (loopFieldPair u) :=
  signedMoment_translate a (averageKernelPair_translate (by decide) (kernelOffsetDeriv_smooth kernelField_smooth) 1 hu a)

theorem loopFieldPair_actual {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) :
    loopFieldPair (toCircle L (symbolJet a Γ e₁)) (s : AddCircle L) = (loopField L Γ s, deriv (loopField L Γ) s) := by
  let u := toCircle L (symbolJet a Γ e₁)
  let f := kernelOffsetDeriv kernelField
  let v := averageKernelPair (by decide : 2 + 1 ≤ 4) f (1 : C(Field.UnitInterval, ℝ)) u
  let av (t : ℝ) (h : Field.HalfPeriod L) :=
    ∫ r in (0 : ℝ)..1, (1 : ℝ) • f (actualKernelJet 2 lam a Γ e₁ t (r * h.val))
  have hp (t : ℝ) (h : Field.HalfPeriod L) : v ((t : AddCircle L),h) = (av t h, deriv (av · h) t) :=
    averageKernelPair_actual (by decide : 2 + 1 ≤ 4) (kernelOffsetDeriv_smooth kernelField_smooth)
      (fun _ => 1) continuousOn_const F hne t h
  have hD (t : ℝ) (h : Field.HalfPeriod L) : HasDerivAt (fun t' : ℝ => (v ((t' : AddCircle L),h)).1)
      (v ((t : AddCircle L),h)).2 t := by
    simp_rw [hp]
    exact ((averageKernelPair_actual_contDiff_periodic (by decide : 2 + 1 ≤ 4)
      (kernelOffsetDeriv_smooth kernelField_smooth) (fun _ => 1) continuousOn_const F hne h).1.differentiable
        (by simp) t).hasDerivAt
  have hb (t : ℝ) (h : Field.HalfPeriod L) :
      h.val • av t h = fieldNumerator Γ t h.val - fieldNumerator Γ t 0 := by
    have he (r : ℝ) (hr : r ∈ Field.HalfPeriod L) :
        f (actualKernelJet 2 lam a Γ e₁ t r) = deriv (fieldNumerator Γ t) r := by
      unfold f
      rw [kernelOffsetDeriv_actual kernelField_smooth F t r (hne t r hr)]
      simp_rw [kernelField_actual]
    have hC : ContinuousOn (fun r => f (actualKernelJet 2 lam a Γ e₁ t r)) (Field.HalfPeriod L) :=
      (kernelOffsetDeriv_smooth kernelField_smooth).continuousOn.comp
        (((actualKernelJet_contDiff F 2).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
        (fun r hr => actualKernelJet_mem_domain F.framed.pos (hne t r hr))
    have hd (r : ℝ) (hr : r ∈ Field.HalfPeriod L) :
        HasDerivAt (fieldNumerator Γ t) (f (actualKernelJet 2 lam a Γ e₁ t r)) r := by
      rw [he r hr]
      have hdom := actualKernelJet_mem_domain (n := 1) (a := a) (e₁ := e₁) F.framed.pos (hne t r hr)
      have hd' := (kernelField_smooth.differentiableOn (by simp) _ hdom).differentiableAt
        ((isOpen_kernelJetDomain 1).mem_nhds hdom)
      have hd'' := hd'.hasFDerivAt.comp_hasDerivAt r (actualKernelJet_hasDerivAt_offset F 1 t r)
      have heq : kernelField ∘ (fun h => actualKernelJet 1 lam a Γ e₁ t h) = fieldNumerator Γ t :=
        funext fun h => kernelField_actual t h
      rw [heq] at hd''
      exact hd''.differentiableAt.hasDerivAt
    simp only [av, one_smul]
    exact scale_sub_eq (Fact.out : 0 < L) hd hC h
  have hV (t : ℝ) : (signedMoment v (t : AddCircle L)).1 = loopField L Γ t := by
    let p : C(Field.OffsetSpace L, ℝ³) := ContinuousLinearMap.compLeftContinuous ℝ _
      (ContinuousLinearMap.fst ℝ ℝ³ ℝ³) v
    have hv (r : Field.HalfPeriod L) : p ((t : AddCircle L),r) = av t r := congrArg Prod.fst (hp t r)
    have hS : (signedMoment v (t : AddCircle L)).1 = signedMoment p (t : AddCircle L) :=
      (signedMoment_map (ContinuousLinearMap.fst ℝ ℝ³ ℝ³) v (t : AddCircle L)).symm
    rw [hS]
    let g (r : ℝ) := |r|⁻¹ • (fieldNumerator Γ t r - fieldNumerator Γ t 0)
    have hg (r : Field.HalfPeriod L) (_ : r.val ≠ 0) : g r.val = |r.val|⁻¹ • r.val • p ((t : AddCircle L),r) := by
      rw [hv, hb]
    change signedIntegral L p (t : AddCircle L) = _
    rw [signedIntegral_eq p _ g hg,
      Field.integral_intervalMeasure (by linarith [Fact.out (p := 0 < L)]) g]
    rfl
  exact Prod.ext (hV s) (congrArg (fun c : ℝ → ℝ³ => deriv c s) (funext hV) ▸ (signedMoment_hasDerivAt v hD s).deriv.symm)

end GPFilament.NormalKernel
