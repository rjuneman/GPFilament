/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.SpatialPairs
public import GPFilament.Curve.RemainderMatrices
import all GPFilament.Curve.Kernels

/-! # Applying the C5 matrix constructions to spatial pairs -/

@[expose] public section

open Set MeasureTheory Function
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

variable {L : ℝ} [Fact (0 < L)]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def pointKernelPair {n : ℕ} (hn : n + 1 ≤ 4) (f : KernelJet n → E) (u : C(AddCircle L, SymbolJet)) :
    C(Field.OffsetSpace L, E × E) :=
  superposition (kernelJetDomain (n + 1))
    (fun p => (f (restrictKernelJet p), kernelSpatialDeriv f p)) (sampleKernelJet hn u)

theorem pointKernelPair_function_smooth {n : ℕ} {f : KernelJet n → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) :
    ContDiffOn ℝ ∞ (fun p => (f (restrictKernelJet p), kernelSpatialDeriv f p)) (kernelJetDomain (n + 1)) :=
  (hf.comp (restrictKernelJet_smooth n).contDiffOn (restrictKernelJet_mapsTo n)).prodMk (kernelSpatialDeriv_smooth hf)

theorem pointKernelPair_smooth {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) :
    ContDiffOn ℝ ∞ (pointKernelPair (L := L) hn f) (symbolDomain L) :=
  (contDiffOn_superposition (isOpen_kernelJetDomain (n + 1)) (pointKernelPair_function_smooth hf)
    (fun _ hu p => superposition_apply (pointKernelPair_function_smooth hf).continuousOn hu p)).comp
    (sampleKernelJet_smooth hn) (fun _ hu p => sampleKernelJet_mem_domain hn hu p)

theorem pointKernelPair_apply {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L)
    (p : Field.OffsetSpace L) :
    pointKernelPair hn f u p = (f (restrictKernelJet (sampleKernelJet hn u p)), kernelSpatialDeriv f (sampleKernelJet hn u p)) :=
  superposition_apply (pointKernelPair_function_smooth hf).continuousOn (sampleKernelJet_mem_domain hn hu) p

theorem pointKernelPair_translate {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L)
    (a : ℝ) (p : Field.OffsetSpace L) :
    pointKernelPair hn f (translateCircle a u) p = pointKernelPair hn f u (p.1 + (a : AddCircle L), p.2) := by
  rw [pointKernelPair_apply hn hf (translate_mem_symbolDomain a hu), pointKernelPair_apply hn hf hu,
    sampleKernelJet_translate hn hu]

theorem pointKernelPair_actual {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) {lam a : ℝ} {Γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    let c (t : ℝ) := f (actualKernelJet n lam a Γ e₁ t h.val)
    pointKernelPair hn f (toCircle L (symbolJet a Γ e₁)) ((s : AddCircle L), h) = (c s, deriv c s) := by
  dsimp only
  rw [pointKernelPair_apply hn hf (symbolJet_mem_symbolDomain F hne), sampleKernelJet_actual hn F hne,
    restrictKernelJet_actual, kernelSpatialDeriv_actual hf F s h.val (hne s h.val h.property)]

theorem pointKernelPair_isSpatialPair {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) {lam a : ℝ} {Γ e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) :
    IsSpatialPair (pointKernelPair hn f (toCircle L (symbolJet a Γ e₁))) := by
  intro s h
  simp_rw [pointKernelPair_actual hn hf F hne]
  have hm := actualKernelJet_mem_domain (n := n) (a := a) (e₁ := e₁) F.framed.pos (hne s h.val h.property)
  have hd := (hf.differentiableOn (by simp) _ hm).differentiableAt ((isOpen_kernelJetDomain n).mem_nhds hm)
  exact (hd.hasFDerivAt.comp_hasDerivAt s (actualKernelJet_hasDerivAt_spatial F n s h.val)).differentiableAt.hasDerivAt

theorem exists_spatialPairIntegral {κ : ℝ → ℝ} (hκ : IntervalIntegrable κ volume (-(L / 2)) (L / 2)) :
    ∃ M : C(Field.OffsetSpace L, EndC × EndC) →L[ℝ] OpMatrix ℂ²,
      (∀ a u u', (∀ p : Field.OffsetSpace L, u' p = u (p.1 + (a : AddCircle L), p.2)) →
        OpMatrix.IsTranslate L a (M u) (M u')) ∧
      ∀ p : C(Field.OffsetSpace L, EndC × EndC), IsSpatialPair p →
        ∃ T : C(AddCircle L, ℂ²) → C(AddCircle L, ℂ²), OpMatrix.Represents (M p) T ∧
          ∀ v (s : ℝ),
            T v (s : AddCircle L) = ∫ h in -(L / 2)..L / 2,
              κ h • (p ((s : AddCircle L), projIcc (-(L/2)) (L/2) (by linarith [Fact.out (p := 0 < L)]) h)).1
                (v ((s + h : ℝ) : AddCircle L)) := by
  obtain ⟨M, hM, hR⟩ := OpMatrix.exists_integralOperator (F := ℂ²) hκ
  refine ⟨M, hM, fun p hp => ?_⟩
  let K (s h : ℝ) := (p ((s : AddCircle L), projIcc (-(L/2)) (L/2) (by linarith [Fact.out (p := 0 < L)]) h)).1
  have he (h : Field.HalfPeriod L) : projIcc (-(L/2)) (L/2) (by linarith [Fact.out (p := 0 < L)]) h.val = h :=
    projIcc_of_mem _ h.property
  have hK (h : ℝ) (hh : h ∈ Field.HalfPeriod L) : ContDiff ℝ 1 (K · h) ∧ Periodic (K · h) L :=
    spatialPair_contDiff_periodic hp (projIcc (-(L/2)) (L/2) (by linarith [Fact.out (p := 0 < L)]) h)
  have hP (s : ℝ) (h : Field.HalfPeriod L) : p ((s : AddCircle L),h) = (K s h.val, deriv (K · h.val) s) := by
    simp only [K, he, (hp s h).deriv]
  let T := OpMatrix.evaluateLinear hκ p
  have hT (v : C(AddCircle L, ℂ²)) (s : ℝ) :
      T v (s : AddCircle L) = ∫ h in -(L / 2)..L / 2, κ h • K s h (v ((s + h : ℝ) : AddCircle L)) := by
    let A := ContinuousMap.evalCLM ℝ (s : AddCircle L) (M := ℂ²)
    change A (∫ h in -(L / 2)..L / 2, κ h • OpMatrix.evaluationKernel p v h) = _
    rw [← A.intervalIntegral_comp_comm (OpMatrix.evaluationKernel_integrable hκ p v)]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [AddCircle.coe_add]
    rfl
  exact ⟨T, hR K p hK hP T hT, hT⟩

theorem exists_spatialPairMultiplication :
    ∃ M : C(AddCircle L, EndC × EndC) →L[ℝ] OpMatrix ℂ²,
      (∀ a u, OpMatrix.IsTranslate L a (M u) (M (translateCircle a u))) ∧
      ∀ p : C(Field.OffsetSpace L, EndC × EndC), IsSpatialPair p → ∀ h : Field.HalfPeriod L,
        let c (s : ℝ) := (p ((s : AddCircle L),h)).1
        let A : C(AddCircle L, Field.OffsetSpace L) := ⟨fun x => (x,h), continuous_id.prodMk continuous_const⟩
        (∀ j k, M (p.comp A) j k = AddCircle.fourierCoeff (toCircle L c) j) ∧
          ∀ {w : ℝ → ℂ²}, IsSmoothPeriodic L w → ∀ n : ℤ,
            AddCircle.fourierCoeff (toCircle L fun s => c s (w s)) n =
              (M (p.comp A)).apply (AddCircle.fourierCoeff (toCircle L w)) n := by
  obtain ⟨M, hM, hR⟩ := OpMatrix.exists_multiplication (L := L) (F := ℂ²)
  refine ⟨M, hM, fun p hp h => ?_⟩
  let c (s : ℝ) := (p ((s : AddCircle L),h)).1
  let A : C(AddCircle L, Field.OffsetSpace L) := ⟨fun x => (x,h), continuous_id.prodMk continuous_const⟩
  have hc : ContDiff ℝ 1 c ∧ Periodic c L := spatialPair_contDiff_periodic hp h
  have he (s : ℝ) : (p.comp A) (s : AddCircle L) = (c s, deriv c s) :=
    Prod.ext rfl (hp s h).deriv.symm
  have ha : toCircle L (fun s => (c s, deriv c s)) = p.comp A := toCircle_of_pointwise (p.comp A) he
  let T (v : C(AddCircle L, ℂ²)) := OpMatrix.pointwise (toCircle L c) v
  obtain ⟨h₁, h₂'⟩ := hR hc.1 hc.2
  have h₂ : OpMatrix.Represents (M (toCircle L fun s => (c s, deriv c s))) T := h₂' T (fun _ _ => rfl)
  rw [ha] at h₁ h₂
  refine ⟨h₁, fun {w} hw n => ?_⟩
  have hto : toCircle L (fun s => c s (w s)) = T (toCircle L w) := by
    apply toCircle_of_pointwise
    intro s
    change toCircle L c (s : AddCircle L) (toCircle L w (s : AddCircle L)) = _
    rw [toCircle_apply hc.1.continuous hc.2, toCircle_apply hw.smooth.continuous hw.periodic]
  rw [hto]
  exact h₂ hw.smooth hw.periodic n

end GPFilament.NormalKernel
