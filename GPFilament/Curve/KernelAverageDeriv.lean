/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.KernelAverages

/-! # The spatial derivative data for averaged kernels -/

@[expose] public section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem actualKernelJet_contDiff {L lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => actualKernelJet n lam a Γ e₁ p.1 p.2) := by
  have hΓ (j : ℕ) : ContDiff ℝ ∞ (iteratedDeriv j Γ) :=
    contDiffOn_univ.mp (smoothOn_iteratedDeriv isOpen_univ F.framed.smooth.contDiffOn j)
  have he := F.framed.smooth_fst
  have hp : ContDiff ℝ ∞ (actualPointJet n Γ e₁) :=
    (contDiff_pi.mpr fun j => hΓ _).prodMk he
  have hq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => actualChordJet n Γ p.1 p.2) := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : (j.1 : ℕ) + j.2 ≤ n
    · simp only [actualChordJet, ite_eq_left hj]
      exact Field.average_smooth (hΓ _) _
    · simp only [actualChordJet, ite_eq_right hj]
      exact contDiff_const
  exact ((hp.comp contDiff_fst).prodMk (hp.comp (contDiff_fst.add contDiff_snd))).prodMk
    (hq.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {L : ℝ} [Fact (0 < L)]

def averageKernelPair {n : ℕ} (hn : n + 1 ≤ 4) (f : KernelJet n → E) (w : C(Field.UnitInterval, ℝ))
    (u : C(AddCircle L, SymbolJet)) : C(Field.OffsetSpace L, E × E) :=
  pairContinuous (averageKernelJet (by omega : n ≤ 4) f w u, averageKernelJet hn (kernelSpatialDeriv f) w u)

omit [CompleteSpace E] in
theorem averageKernelPair_smooth {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) (w : C(Field.UnitInterval, ℝ)) :
    ContDiffOn ℝ ∞ (averageKernelPair (L := L) hn f w) (symbolDomain L) :=
  smoothOn_pairContinuous (averageKernelJet_smooth (by omega) hf w)
    (averageKernelJet_smooth hn (kernelSpatialDeriv_smooth hf) w)

omit [CompleteSpace E] in
theorem averageKernelPair_translate {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) (w : C(Field.UnitInterval, ℝ))
    {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) (a : ℝ) (p : Field.OffsetSpace L) :
    averageKernelPair hn f w (translateCircle a u) p =
      averageKernelPair hn f w u (p.1 + (a : AddCircle L), p.2) := by
  exact Prod.ext (averageKernelJet_translate (by omega) hf.continuousOn w hu a p)
    (averageKernelJet_translate hn (kernelSpatialDeriv_smooth hf).continuousOn w hu a p)

omit [Fact (0 < L)] in
private theorem actualAverage_hasDerivAt {n : ℕ} {f : KernelJet n → E} (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n))
    (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1)) {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0)
    (s : ℝ) (h : Field.HalfPeriod L) :
    HasDerivAt (fun t => ∫ r in (0 : ℝ)..1, w r • f (actualKernelJet n lam a Γ e₁ t (r * h.val)))
      (∫ r in (0 : ℝ)..1, w r • kernelSpatialDeriv f (actualKernelJet (n + 1) lam a Γ e₁ s (r * h.val))) s := by
  let g (t r : ℝ) := w r • f (actualKernelJet n lam a Γ e₁ t (r * h.val))
  let d (t r : ℝ) := w r • kernelSpatialDeriv f (actualKernelJet (n + 1) lam a Γ e₁ t (r * h.val))
  have hq (t r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : dividedDiff Γ t (r * h.val) ≠ 0 :=
    hne t _ (Field.scaleOffset h ⟨r, hr⟩).property
  have hd (t r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivAt (g · r) (d t r) t := by
    have hm := actualKernelJet_mem_domain (n := n) (a := a) (e₁ := e₁) F.framed.pos (hq t r hr)
    have hd := (hf.differentiableOn (by simp) _ hm).differentiableAt ((isOpen_kernelJetDomain n).mem_nhds hm)
    have hp := hd.hasFDerivAt.comp_hasDerivAt t (actualKernelJet_hasDerivAt_spatial F n t (r * h.val))
    rw [← restrictKernelJet_actual n lam a Γ e₁ t (r * h.val)] at hp
    exact hp.const_smul (w r)
  let U : Set (ℝ × ℝ) := univ ×ˢ Icc 0 1
  have hJ (k : ℕ) : Continuous (fun p : ℝ × ℝ => actualKernelJet k lam a Γ e₁ p.1 (p.2 * h.val)) :=
    (actualKernelJet_contDiff F k).continuous.comp (continuous_fst.prodMk (continuous_snd.mul_const _))
  have hm (k : ℕ) : MapsTo (fun p : ℝ × ℝ => actualKernelJet k lam a Γ e₁ p.1 (p.2 * h.val)) U (kernelJetDomain k) :=
    fun p hp => actualKernelJet_mem_domain F.framed.pos (hq p.1 p.2 hp.2)
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.2) U := hw.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hg : ContinuousOn (uncurry g) U := hw'.smul (hf.continuousOn.comp (hJ n).continuousOn (hm n))
  have hdc : ContinuousOn (uncurry d) U :=
    hw'.smul ((kernelSpatialDeriv_smooth hf).continuousOn.comp (hJ (n + 1)).continuousOn (hm (n + 1)))
  let A := ContinuousLinearMap.toSpanSingletonLIE ℝ E
  have hderiv : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (g · p.2) p.1) U := by
    refine (A.continuous.comp_continuousOn hdc).congr fun p hp => ?_
    exact (hd p.1 p.2 hp.2).hasFDerivAt.fderiv
  have hfint := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (a := 0) (b := 1) (univ_mem (f := 𝓝 s))
    (by simpa only [uIcc_of_le zero_le_one] using hg)
    (fun r hr t _ => (hd t r (by simpa only [uIcc_of_le zero_le_one] using hr)).differentiableAt.differentiableWithinAt)
    (by simpa only [uIcc_of_le zero_le_one] using hderiv)
  let ev := ContinuousLinearMap.apply ℝ E (1 : ℝ)
  have hi : IntervalIntegrable (fun r => fderiv ℝ (g · r) s) volume 0 1 :=
    (hderiv.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hr => ⟨mem_univ _, hr⟩)).intervalIntegrable_of_Icc
      zero_le_one
  convert hfint.hasDerivAt using 1
  change (∫ r in (0 : ℝ)..1, d s r) = ev (∫ r in (0 : ℝ)..1, fderiv ℝ (g · r) s)
  rw [← ev.intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  rw [(hd s r (by simpa only [uIcc_of_le zero_le_one] using hr)).hasFDerivAt.fderiv]
  simp [ev]

theorem averageKernelPair_actual {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1))
    {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (s : ℝ) (h : Field.HalfPeriod L) :
    let c (t : ℝ) := ∫ r in (0 : ℝ)..1, w r • f (actualKernelJet n lam a Γ e₁ t (r * h.val))
    averageKernelPair hn f ⟨fun r => w r.val, hw.domRestrict⟩ (toCircle L (symbolJet a Γ e₁)) ((s : AddCircle L), h) =
      (c s, deriv c s) := by
  dsimp only
  rw [averageKernelPair, pairContinuous_apply, averageKernelJet_actual _ hf.continuousOn w hw F hne,
    averageKernelJet_actual hn (kernelSpatialDeriv_smooth hf).continuousOn w hw F hne]
  rw [(actualAverage_hasDerivAt hf w hw F hne s h).deriv]

theorem averageKernelPair_actual_contDiff_periodic {n : ℕ} (hn : n + 1 ≤ 4) {f : KernelJet n → E}
    (hf : ContDiffOn ℝ ∞ f (kernelJetDomain n)) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc 0 1))
    {lam a : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (h : Field.HalfPeriod L) :
    let c (t : ℝ) := ∫ r in (0 : ℝ)..1, w r • f (actualKernelJet n lam a Γ e₁ t (r * h.val))
    ContDiff ℝ 1 c ∧ Periodic c L := by
  dsimp only
  let v := averageKernelPair hn f ⟨fun r => w r.val, hw.domRestrict⟩ (toCircle L (symbolJet a Γ e₁))
  have hv : Continuous (fun s : ℝ => v ((s : AddCircle L), h)) :=
    v.continuous.comp ((AddCircle.continuous_mk' L).prodMk continuous_const)
  have hc := averageKernelPair_actual hn hf w hw F hne
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun s => (actualAverage_hasDerivAt hf w hw F hne s h).differentiableAt, ?_⟩, ?_⟩
  · convert hv.snd using 1
    exact funext fun s => (congrArg Prod.snd (hc s h)).symm
  · intro s
    let c (t : ℝ) := ∫ r in (0 : ℝ)..1, w r • f (actualKernelJet n lam a Γ e₁ t (r * h.val))
    have he (t : ℝ) : c t = (v ((t : AddCircle L), h)).1 := (congrArg Prod.fst (hc t h)).symm
    change c (s + L) = c s
    rw [he, he, AddCircle.coe_add_period]

end GPFilament.NormalKernel
