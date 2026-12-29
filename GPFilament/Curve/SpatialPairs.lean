/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.KernelMoments
public import GPFilament.Curve.KernelAverageDeriv

/-! # Composition of spatial values and their formal derivatives -/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

variable {L : ℝ} [Fact (0 < L)]
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Compatibility of a pair of continuous maps with spatial differentiation of the first component. -/
def IsSpatialPair (p : C(AddCircle L × X, E × E)) : Prop :=
  ∀ (s : ℝ) (x : X), HasDerivAt (fun t : ℝ => (p ((t : AddCircle L), x)).1) (p ((s : AddCircle L), x)).2 s

def zipSpatialCLM : ((E × E) × (F × F)) →L[ℝ] (E × F) × (E × F) :=
  let e := ContinuousLinearMap.fst ℝ (E × E) (F × F)
  let f := ContinuousLinearMap.snd ℝ (E × E) (F × F)
  let e₀ := (ContinuousLinearMap.fst ℝ E E).comp e
  let e₁ := (ContinuousLinearMap.snd ℝ E E).comp e
  let f₀ := (ContinuousLinearMap.fst ℝ F F).comp f
  let f₁ := (ContinuousLinearMap.snd ℝ F F).comp f
  (e₀.prod f₀).prod (e₁.prod f₁)

def zipSpatialPairs (p : C(X, E × E)) (q : C(X, F × F)) : C(X, (E × F) × (E × F)) :=
  ContinuousLinearMap.compLeftContinuous ℝ X zipSpatialCLM (pairContinuous (p, q))

theorem zipSpatialPairs_apply (p : C(X, E × E)) (q : C(X, F × F)) (x : X) :
    zipSpatialPairs p q x = (((p x).1, (q x).1), (p x).2, (q x).2) := rfl

theorem zipSpatialPairs_smooth :
    ContDiff ℝ ∞ (fun w : C(X, E × E) × C(X, F × F) => zipSpatialPairs w.1 w.2) := by
  unfold zipSpatialPairs
  exact (ContinuousLinearMap.compLeftContinuous ℝ X (zipSpatialCLM (E := E) (F := F))).contDiff.comp
    (pairContinuous (X := X) (E := E × E) (F := F × F)).contDiff

theorem IsSpatialPair.zip {p : C(AddCircle L × X, E × E)} {q : C(AddCircle L × X, F × F)}
    (hp : IsSpatialPair p) (hq : IsSpatialPair q) : IsSpatialPair (zipSpatialPairs p q) :=
  fun s x => (hp s x).prodMk (hq s x)

def composeSpatialPair (U : Set E) (f : E → F) (p : C(X, E × E)) : C(X, F × F) :=
  superposition (Prod.fst ⁻¹' U) (fun d : E × E => (f d.1, fderiv ℝ f d.1 d.2)) p

omit [CompactSpace X] in
theorem composeSpatialPair_apply {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {p : C(X, E × E)} (hp : ∀ x, (p x).1 ∈ U) (x : X) :
    composeSpatialPair U f p x = (f (p x).1, fderiv ℝ f (p x).1 (p x).2) := by
  have h₀ : ContDiffOn ℝ ∞ (fun d : E × E => f d.1) (Prod.fst ⁻¹' U) :=
    hf.comp contDiff_fst.contDiffOn fun _ h => h
  have h₁ : ContDiffOn ℝ ∞ (fun d : E × E => fderiv ℝ f d.1 d.2) (Prod.fst ⁻¹' U) :=
    ((hf.fderiv_of_isOpen hU (by simp)).comp contDiff_fst.contDiffOn (fun _ h => h)).clm_apply contDiff_snd.contDiffOn
  exact superposition_apply (h₀.prodMk h₁).continuousOn hp x

theorem composeSpatialPair_smooth {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (composeSpatialPair (X := X) U f) {p | ∀ x, (p x).1 ∈ U} := by
  have h₀ : ContDiffOn ℝ ∞ (fun d : E × E => f d.1) (Prod.fst ⁻¹' U) :=
    hf.comp contDiff_fst.contDiffOn fun _ h => h
  have h₁ : ContDiffOn ℝ ∞ (fun d : E × E => fderiv ℝ f d.1 d.2) (Prod.fst ⁻¹' U) :=
    ((hf.fderiv_of_isOpen hU (by simp)).comp contDiff_fst.contDiffOn (fun _ h => h)).clm_apply contDiff_snd.contDiffOn
  exact contDiffOn_superposition (hU.preimage continuous_fst) (h₀.prodMk h₁)
    (fun p hp x => superposition_apply (h₀.prodMk h₁).continuousOn hp x)

omit [Fact (0 < L)] [CompactSpace X] in
theorem IsSpatialPair.compose {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    {p : C(AddCircle L × X, E × E)} (hd : IsSpatialPair p) (hp : ∀ x, (p x).1 ∈ U) :
    IsSpatialPair (composeSpatialPair U f p) := by
  intro s x
  simp_rw [composeSpatialPair_apply hU hf hp]
  have hs := (hf.differentiableOn (by simp) _ (hp _)).differentiableAt (hU.mem_nhds (hp ((s : AddCircle L),x)))
  exact hs.hasFDerivAt.comp_hasDerivAt s (hd s x)

theorem averageKernelPair_isSpatialPair {n : ℕ} (hn : n + 1 ≤ 4) [CompleteSpace E] {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1))
    {lam a : ℝ} {Γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) :
    IsSpatialPair (averageKernelPair hn f ⟨fun r => w r.val, hw.domRestrict⟩ (toCircle L (symbolJet a Γ e₁))) := by
  intro s h
  simp_rw [averageKernelPair_actual hn hf w hw F hne]
  exact ((averageKernelPair_actual_contDiff_periodic hn hf w hw F hne h).1.differentiable (by simp) s).hasDerivAt

omit [Fact (0 < L)] [CompactSpace X] in
theorem spatialPair_contDiff_periodic {p : C(AddCircle L × X, E × E)} (hp : IsSpatialPair p) (x : X) :
    let f (s : ℝ) := (p ((s : AddCircle L), x)).1
    ContDiff ℝ 1 f ∧ Periodic f L := by
  dsimp only
  have hc : Continuous (fun t : ℝ => p ((t : AddCircle L), x)) :=
    p.continuous.comp ((AddCircle.continuous_mk' L).prodMk continuous_const)
  have he (t : ℝ) : deriv (fun s : ℝ => (p ((s : AddCircle L), x)).1) t = (p ((t : AddCircle L), x)).2 :=
    (hp t x).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hp t x).differentiableAt, ?_⟩, ?_⟩
  · have hh := funext he
    change Continuous (deriv (fun s : ℝ => (p ((s : AddCircle L), x)).1))
    rw [hh]
    exact hc.snd
  · intro s
    change (p (((s + L : ℝ) : AddCircle L), x)).1 = _
    rw [AddCircle.coe_add_period]

end GPFilament.NormalKernel
