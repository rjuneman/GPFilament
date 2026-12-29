/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SpatialPairKernels
public import GPFilament.Curve.KernelRemainderData
public import GPFilament.Curve.LoopFieldPair

/-! # Smooth equivariant families of coefficients with their spatial derivatives -/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff InnerProductSpace

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "EndR" => (ℝ² →L[ℝ] ℝ²)

variable {L : ℝ} [Fact (0 < L)]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A family whose second component gives the spatial derivative on actual framed curves. -/
structure KernelFamily (L : ℝ) [Fact (0 < L)] (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : C(AddCircle L, SymbolJet) → C(Field.OffsetSpace L, E × E)
  smooth : ContDiffOn ℝ ∞ val (symbolDomain L)
  translate : ∀ a {u : C(AddCircle L, SymbolJet)}, u ∈ symbolDomain L → ∀ p : Field.OffsetSpace L,
    val (translateCircle a u) p = val u (p.1 + (a : AddCircle L), p.2)
  actual : ∀ {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}, IsFramedLoop L lam a Γ e₁ e₂ →
    (∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) →
    IsSpatialPair (val (toCircle L (symbolJet a Γ e₁)))

namespace KernelFamily

def ofPoint {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) :
    KernelFamily L E :=
  ⟨pointKernelPair hn f, pointKernelPair_smooth hn hf, fun a _ hu p => pointKernelPair_translate hn hf hu a p,
    fun F hn' => pointKernelPair_isSpatialPair hn hf F hn'⟩

def ofAverage [CompleteSpace E] {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) :
    KernelFamily L E :=
  let w' : C(Field.UnitInterval, ℝ) := ⟨fun r => w r.val, hw.domRestrict⟩
  ⟨averageKernelPair hn f w', averageKernelPair_smooth hn hf w',
    fun a _ hu p => averageKernelPair_translate hn hf w' hu a p,
    fun F hne => averageKernelPair_isSpatialPair hn hf w hw F hne⟩

def ofTaylor [CompleteSpace E] {f : KernelJet 0 → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain 0)) :
    KernelFamily L E :=
  ofAverage (by decide : 3 + 1 ≤ 4) (kernelOffsetIterate_smooth hf 3) (fun r => (1-r)^2/2) (by fun_prop)

def zip (P : KernelFamily L E) (Q : KernelFamily L F) : KernelFamily L (E × F) :=
  ⟨fun u => zipSpatialPairs (P.val u) (Q.val u), zipSpatialPairs_smooth.comp_contDiffOn (P.smooth.prodMk Q.smooth),
    fun a _ hu p => by simp only [zipSpatialPairs_apply, P.translate a hu p, Q.translate a hu p],
    fun T hne => (P.actual T hne).zip (Q.actual T hne)⟩

def mapOn {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    (P : KernelFamily L E) (hp : ∀ u ∈ symbolDomain L, ∀ p : Field.OffsetSpace L, (P.val u p).1 ∈ U) :
    KernelFamily L F :=
  ⟨fun u => composeSpatialPair U f (P.val u), (composeSpatialPair_smooth hU hf).comp P.smooth hp,
    fun a u hu p => by rw [composeSpatialPair_apply hU hf (hp _ (translate_mem_symbolDomain a hu)),
      composeSpatialPair_apply hU hf (hp _ hu), P.translate a hu],
    fun T hne => (P.actual T hne).compose hU hf (hp _ (symbolJet_mem_symbolDomain T hne))⟩

def map {f : E → F} (hf : ContDiff ℝ ∞ f) (P : KernelFamily L E) : KernelFamily L F :=
  P.mapOn isOpen_univ hf.contDiffOn fun _ _ _ => mem_univ _

def restrictOffset (h : Field.HalfPeriod L) (P : KernelFamily L E) : KernelFamily L E :=
  let i : C(Field.OffsetSpace L, Field.OffsetSpace L) := ⟨fun p => (p.1,h), continuous_fst.prodMk continuous_const⟩
  ⟨fun u => i.compCLM ℝ _ (P.val u), (i.compCLM ℝ (E × E)).contDiff.comp_contDiffOn P.smooth,
    fun a _ hu p => P.translate a hu (p.1,h),
    fun T hne s _ => P.actual T hne s h⟩

def moment [CompleteSpace E] (P : KernelFamily L E) : KernelFamily L E :=
  let A := (ContinuousMap.fst : C(Field.OffsetSpace L, AddCircle L)).compCLM ℝ (E × E)
  ⟨fun u => A (signedMoment (P.val u)), (A.comp signedMoment).contDiff.comp_contDiffOn P.smooth,
    fun a u hu p => by
      change signedMoment (P.val (translateCircle a u)) p.1 = _
      rw [signedMoment_translate a (P.translate a hu), translateCircle_apply]
      rfl,
    fun T hne s _ => signedMoment_hasDerivAt _ (P.actual T hne) s⟩

def offsetZero : Field.HalfPeriod L :=
  ⟨0, ⟨neg_nonpos.mpr (by linarith [Fact.out (p := 0 < L)]), by linarith [Fact.out (p := 0 < L)]⟩⟩

def offsetPos : Field.HalfPeriod L :=
  ⟨L/2, ⟨by linarith [Fact.out (p := 0 < L)], le_rfl⟩⟩

def offsetNeg : Field.HalfPeriod L :=
  ⟨-(L/2), ⟨le_rfl, by linarith [Fact.out (p := 0 < L)]⟩⟩

def loopField : KernelFamily L ℝ³ :=
  let A := (ContinuousMap.fst : C(Field.OffsetSpace L, AddCircle L)).compCLM ℝ (ℝ³ × ℝ³)
  ⟨fun u => A (loopFieldPair u), A.contDiff.comp_contDiffOn loopFieldPair_smooth,
    fun a u hu p => by
      change loopFieldPair (translateCircle a u) p.1 = _
      rw [loopFieldPair_translate hu a, translateCircle_apply]
      rfl,
    fun T hne s _ => signedMoment_hasDerivAt _
      (averageKernelPair_isSpatialPair (by decide : 2 + 1 ≤ 4) (kernelOffsetDeriv_smooth kernelField_smooth)
        (fun _ => 1) continuousOn_const T hne) s⟩

end KernelFamily

end GPFilament.NormalKernel
