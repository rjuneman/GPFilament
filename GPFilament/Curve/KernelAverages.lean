/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SymbolSampling
public import GPFilament.Curve.KernelJetCoefficients

/-! # Kernel Taylor coefficients as averages of independent jets -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def kernelOffsetIterate (f : KernelJet 0 → E) : (n : ℕ) → KernelJet n → E
  | 0 => f
  | n + 1 => kernelOffsetDeriv (kernelOffsetIterate f n)

theorem kernelOffsetIterate_smooth {f : KernelJet 0 → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain 0))
    (n : ℕ) : ContDiffOn ℝ ∞ (kernelOffsetIterate f n) (kernelJetDomain n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact kernelOffsetDeriv_smooth ih

theorem dividedDiff_continuous {Γ : ℝ → ℝ³} (hΓ : ContDiff ℝ ∞ Γ) :
    Continuous (fun p : ℝ × ℝ => dividedDiff Γ p.1 p.2) := by
  have he : (fun p : ℝ × ℝ => dividedDiff Γ p.1 p.2) = uncurry (Field.average (deriv Γ) 0) := by
    funext p
    change dividedDiff Γ p.1 p.2 = Field.average (deriv Γ) 0 p.1 p.2
    simp only [dividedDiff, Field.average, pow_zero, one_smul]
  rw [he]
  exact (Field.average_smooth (Field.smooth_deriv hΓ) 0).continuous

theorem kernelOffsetIterate_actual {f : KernelJet 0 → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain 0))
    {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂) (n : ℕ) (s h : ℝ)
    (hne : dividedDiff Γ s h ≠ 0) :
    kernelOffsetIterate f n (actualKernelJet n lam a Γ e₁ s h) =
      iteratedDeriv n (fun t => f (actualKernelJet 0 lam a Γ e₁ s t)) h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [kernelOffsetIterate, kernelOffsetDeriv_actual (kernelOffsetIterate_smooth hf n) F s h hne, iteratedDeriv_succ]
    have hc : Continuous (fun t => dividedDiff Γ s t) :=
      (dividedDiff_continuous F.framed.smooth).comp (continuous_const.prodMk continuous_id)
    have hq : ∀ᶠ t in 𝓝 h, dividedDiff Γ s t ≠ 0 := hc.continuousAt.eventually (isOpen_ne.mem_nhds hne)
    exact Filter.EventuallyEq.deriv_eq (hq.mono fun t ht => ih t ht)

theorem kernelSpatialDeriv_offsetIterate_actual {f : KernelJet 0 → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain 0)) {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (n : ℕ) (s h : ℝ) (hne : dividedDiff Γ s h ≠ 0) :
    kernelSpatialDeriv (kernelOffsetIterate f n) (actualKernelJet (n + 1) lam a Γ e₁ s h) =
      deriv (fun s' => iteratedDeriv n (fun t => f (actualKernelJet 0 lam a Γ e₁ s' t)) h) s := by
  rw [kernelSpatialDeriv_actual (kernelOffsetIterate_smooth hf n) F s h hne]
  have hc : Continuous (fun t => dividedDiff Γ t h) :=
    (dividedDiff_continuous F.framed.smooth).comp (continuous_id.prodMk continuous_const)
  have hq : ∀ᶠ t in 𝓝 s, dividedDiff Γ t h ≠ 0 := hc.continuousAt.eventually (isOpen_ne.mem_nhds hne)
  exact Filter.EventuallyEq.deriv_eq (hq.mono fun t ht => kernelOffsetIterate_actual hf F n t h ht)

section Average

variable {L : ℝ} [Fact (0 < L)] {n : ℕ}

def pullSample (hn : n ≤ 4) (u : C(AddCircle L, SymbolJet)) : C(Field.OffsetSpace L × Field.UnitInterval, KernelJet n) :=
  (Field.offsetPull L).compCLM ℝ _ (sampleKernelJet hn u)

private theorem pullSample_apply (hn : n ≤ 4) (u : C(AddCircle L, SymbolJet)) (x : Field.OffsetSpace L) (r : Field.UnitInterval) :
    pullSample hn u (x, r) = sampleKernelJet hn u (x.1, Field.scaleOffset x.2 r) := rfl

/-- Average a smooth function of the sampled kernel jets over the segment to the offset. -/
def averageKernelJet (hn : n ≤ 4) (f : KernelJet n → E) (w : C(Field.UnitInterval, ℝ))
    (u : C(AddCircle L, SymbolJet)) : C(Field.OffsetSpace L, E) :=
  Field.integrate Field.intervalMeasure (weightContinuous (w.comp ContinuousMap.snd)
    (superposition (kernelJetDomain n) f (pullSample hn u)))

theorem averageKernelJet_apply (hn : n ≤ 4) {f : KernelJet n → E} (hf : ContinuousOn f (kernelJetDomain n))
    (w : C(Field.UnitInterval, ℝ)) {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L)
    (x : Field.OffsetSpace L) :
    averageKernelJet hn f w u x =
      ∫ r : Field.UnitInterval, w r • f (sampleKernelJet hn u (x.1, Field.scaleOffset x.2 r)) ∂Field.intervalMeasure := by
  rw [averageKernelJet, Field.integrate_apply]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by
    dsimp only
    have hmem (p : Field.OffsetSpace L × Field.UnitInterval) : pullSample hn u p ∈ kernelJetDomain n :=
      sampleKernelJet_mem_domain hn hu _
    rw [weightContinuous_apply, superposition_apply hf hmem (x, r), pullSample_apply]
    rfl

theorem averageKernelJet_smooth (hn : n ≤ 4) {f : KernelJet n → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n))
    (w : C(Field.UnitInterval, ℝ)) :
    ContDiffOn ℝ ∞ (averageKernelJet (L := L) hn f w) (symbolDomain L) := by
  have hsup := contDiffOn_superposition (K := Field.OffsetSpace L × Field.UnitInterval) (isOpen_kernelJetDomain n) hf
    (fun g hg x => superposition_apply hf.continuousOn hg x)
  have hp : ContDiffOn ℝ ∞ (pullSample (L := L) hn) (symbolDomain L) :=
    ((Field.offsetPull L).compCLM ℝ (KernelJet n)).contDiff.comp_contDiffOn (sampleKernelJet_smooth (L := L) hn)
  exact ((Field.integrate Field.intervalMeasure).comp (weightContinuous (w.comp ContinuousMap.snd))).contDiff.comp_contDiffOn
    (hsup.comp hp (fun u hu p => sampleKernelJet_mem_domain hn hu _))

theorem averageKernelJet_translate (hn : n ≤ 4) {f : KernelJet n → E} (hf : ContinuousOn f (kernelJetDomain n))
    (w : C(Field.UnitInterval, ℝ)) {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L)
    (a : ℝ) (x : Field.OffsetSpace L) :
    averageKernelJet hn f w (translateCircle a u) x =
      averageKernelJet hn f w u (x.1 + (a : AddCircle L), x.2) := by
  rw [averageKernelJet_apply hn hf _ (translate_mem_symbolDomain a hu), averageKernelJet_apply hn hf _ hu]
  apply integral_congr_ae
  exact Eventually.of_forall fun r => by dsimp only; rw [sampleKernelJet_translate hn hu]

theorem averageKernelJet_actual (hn : n ≤ 4) {f : KernelJet n → E} (hf : ContinuousOn f (kernelJetDomain n))
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1))
    {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    averageKernelJet hn f ⟨fun r => w r.val, hw.domRestrict⟩ (toCircle L (symbolJet a Γ e₁)) ((s : AddCircle L), h) =
      ∫ r in (0 : ℝ)..1, w r • f (actualKernelJet n lam a Γ e₁ s (r * h.val)) := by
  rw [averageKernelJet_apply hn hf _ (symbolJet_mem_symbolDomain F hne)]
  simp_rw [sampleKernelJet_actual hn F hne]
  exact Field.integral_intervalMeasure zero_le_one (fun r : ℝ => w r • f (actualKernelJet n lam a Γ e₁ s (r * h.val)))

end Average

end GPFilament.NormalKernel
