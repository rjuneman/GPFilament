/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalIntegrand

/-! # Taylor remainder of a coefficient with an explicit offset factor -/

@[expose] public section

open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_mul_offset_derivative {U : Set ℝ} (hU : IsOpen U) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun x => x • iteratedDeriv n f x)
      (iteratedDeriv n f t + t • iteratedDeriv (n + 1) f t) t := by
  have hg := (smoothOn_iteratedDeriv hU hf n t ht).contDiffAt (hU.mem_nhds ht)
  have hd := (hasDerivAt_id t).smul (hg.differentiableAt (by simp)).hasDerivAt
  change HasDerivAt ((id : ℝ → ℝ) • iteratedDeriv n f) _ _
  simpa only [id_eq, one_smul, iteratedDeriv_succ, add_comm] using hd

private theorem iteratedDeriv_mul_offset {U : Set ℝ} (hU : IsOpen U) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv (n + 1) (fun x => x • f x) t =
      (n + 1 : ℝ) • iteratedDeriv n f t + t • iteratedDeriv (n + 1) f t := by
  induction n generalizing t with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, iteratedDeriv_zero, iteratedDeriv_one, one_smul] using
      (hasDerivAt_mul_offset_derivative hU hf 0 ht).deriv
  | succ n ih =>
    have he : iteratedDeriv (n + 1) (fun x => x • f x) =ᶠ[𝓝 t]
        fun x => (n + 1 : ℝ) • iteratedDeriv n f x + x • iteratedDeriv (n + 1) f x :=
      Filter.Eventually.mono (hU.mem_nhds ht) fun _ hx => ih hx
    rw [iteratedDeriv_succ, he.deriv_eq]
    have hg := (smoothOn_iteratedDeriv hU hf n t ht).contDiffAt (hU.mem_nhds ht)
    have hd := ((hg.differentiableAt (by simp)).hasDerivAt.const_smul (n + 1 : ℝ)).add
      (hasDerivAt_mul_offset_derivative hU hf (n + 1) ht)
    rw [← iteratedDeriv_succ (n := n)] at hd
    change deriv ((n + 1 : ℝ) • iteratedDeriv n f + fun x => x • iteratedDeriv (n + 1) f x) t = _
    rw [hd.deriv, Nat.cast_succ]
    module

/-- A factor of the offset lowers the derivative order of the integrated Taylor remainder. -/
theorem thirdRemainder_mul_offset [CompleteSpace E] {U : Set ℝ} (hU : IsOpen U) {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f U)
    {h : ℝ} (hh : h ∈ segmentDomain U) :
    thirdRemainder (fun x => x • f x) h = ∫ r in (0 : ℝ)..1, (1 - r) • iteratedDeriv 2 f (r * h) := by
  let g (r : ℝ) := (r * (1 - r)^2 / 2) • iteratedDeriv 2 f (r * h)
  let b (r : ℝ) := ((1 - r)^2 / 2) • iteratedDeriv 3 (fun x => x • f x) (r * h)
  let c (r : ℝ) := (1 - r) • iteratedDeriv 2 f (r * h)
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivAt g (b r - c r) r := by
    have hw : HasDerivAt (fun x : ℝ => x * (1 - x)^2 / 2) ((1-r)^2/2 - r*(1-r)) r := by
      convert ((hasDerivAt_id r).mul (((hasDerivAt_id r).const_sub 1).pow 2)).div_const (2 : ℝ) using 1
      · rfl
      · simp only [id_eq, Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
        ring
    have hf' := (smoothOn_iteratedDeriv hU hf 2 _ (hh r hr)).contDiffAt (hU.mem_nhds (hh r hr))
    have hl := (hasDerivAt_id r).mul_const h
    have he := (hf'.differentiableAt (by simp)).hasDerivAt.scomp r hl
    rw [← iteratedDeriv_succ (n := 2)] at he
    have hh' := hw.smul he
    convert hh' using 1
    · rfl
    · unfold b c
      rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_mul_offset hU hf 2 (hh r hr)]
      simp only [smul_add, smul_smul, Nat.cast_ofNat, Function.comp_def, id_eq, one_mul]
      module
  have hby : ContinuousOn b (Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous (fun r : ℝ => (1-r)^2/2)).continuousOn.smul
      ((smoothOn_iteratedDeriv hU (contDiff_id.contDiffOn.smul hf) 3).continuousOn.comp
        (by fun_prop : Continuous (fun r : ℝ => r*h)).continuousOn hh)
  have hcy : ContinuousOn c (Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous (fun r : ℝ => 1-r)).continuousOn.smul
      ((smoothOn_iteratedDeriv hU hf 2).continuousOn.comp
        (by fun_prop : Continuous (fun r : ℝ => r*h)).continuousOn hh)
  have hb := hby.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hc := hcy.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hd r (by simpa only [uIcc_of_le zero_le_one] using hr))
    (hb.sub hc)
  rw [intervalIntegral.integral_sub hb hc] at hi
  have hg : g 1 - g 0 = 0 := by simp [g]
  rw [hg] at hi
  exact sub_eq_zero.mp hi

theorem weightedOffsetAverage_hasDerivAt [CompleteSpace E] {U : Set ℝ} (hU : IsOpen U) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f U) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1))
    {h : ℝ} (hh : h ∈ segmentDomain U) :
    HasDerivAt (fun h => ∫ r in (0 : ℝ)..1, w r • f (r * h))
      (∫ r in (0 : ℝ)..1, (r * w r) • deriv f (r * h)) h := by
  let g (t r : ℝ) := w r • f (r * t)
  let b (t r : ℝ) := (r * w r) • deriv f (r * t)
  have ho : IsOpen (segmentDomain U) := isOpen_segmentDomain hU
  have hd (t r : ℝ) (ht : t ∈ segmentDomain U) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (g · r) (b t r) t := by
    have hf' := ((hf (r * t) (ht r hr)).contDiffAt (hU.mem_nhds (ht r hr))).differentiableAt (by simp)
    have hl := (hasDerivAt_id t).const_mul r
    have hs := (hf'.hasDerivAt.scomp t hl).const_smul (w r)
    convert hs using 1
    · rfl
    · change (r * w r) • deriv f (r * t) = _
      rw [mul_one, smul_smul, mul_comm r (w r)]
  let V : Set (ℝ × ℝ) := segmentDomain U ×ˢ Icc 0 1
  have hm : MapsTo (fun p : ℝ × ℝ => p.2 * p.1) V U := fun p hp => hp.1 p.2 hp.2
  have hw' : ContinuousOn (fun p : ℝ × ℝ => w p.2) V := hw.comp continuous_snd.continuousOn (fun _ hp => hp.2)
  have hc : ContinuousOn (uncurry g) V := hw'.smul
    (hf.continuousOn.comp (continuous_snd.mul continuous_fst).continuousOn hm)
  have hcb : ContinuousOn (uncurry b) V := (continuous_snd.continuousOn.mul hw').smul
    ((hf.deriv_of_isOpen (m := ∞) hU (by simp)).continuousOn.comp (continuous_snd.mul continuous_fst).continuousOn hm)
  let A := ContinuousLinearMap.toSpanSingletonLIE ℝ E
  have hd' : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ (g · p.2) p.1) V :=
    (A.continuous.comp_continuousOn hcb).congr fun p hp => (hd p.1 p.2 hp.1 hp.2).hasFDerivAt.fderiv
  have hi := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (a := 0) (b := 1) (ho.mem_nhds hh)
    (by simpa only [uIcc_of_le zero_le_one] using hc)
    (fun r hr t ht => (hd t r ht (by simpa only [uIcc_of_le zero_le_one] using hr)).differentiableAt.differentiableWithinAt)
    (by simpa only [uIcc_of_le zero_le_one] using hd')
  let ev := ContinuousLinearMap.apply ℝ E (1 : ℝ)
  have hint : IntervalIntegrable (fun r => fderiv ℝ (g · r) h) volume 0 1 :=
    (hd'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hr => ⟨hh, hr⟩)).intervalIntegrable_of_Icc zero_le_one
  convert hi.hasDerivAt using 1
  change (∫ r in (0 : ℝ)..1, b h r) = ev (∫ r in (0 : ℝ)..1, fderiv ℝ (g · r) h)
  rw [← ev.intervalIntegral_comp_comm hint]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  rw [(hd h r hh (by simpa only [uIcc_of_le zero_le_one] using hr)).hasFDerivAt.fderiv]
  simp [ev]

theorem deriv_thirdRemainder_mul_offset [CompleteSpace E] {U : Set ℝ} (hU : IsOpen U) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f U) {h : ℝ} (hh : h ∈ segmentDomain U) :
    deriv (thirdRemainder (fun x => x • f x)) h = ∫ r in (0 : ℝ)..1, (r * (1-r)) • iteratedDeriv 3 f (r * h) := by
  have he : thirdRemainder (fun x => x • f x) =ᶠ[𝓝 h]
      fun t => ∫ r in (0 : ℝ)..1, (1-r) • iteratedDeriv 2 f (r*t) :=
    Filter.Eventually.mono ((isOpen_segmentDomain hU).mem_nhds hh) fun _ hx => thirdRemainder_mul_offset hU hf hx
  rw [he.deriv_eq]
  rw [show iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) from iteratedDeriv_succ]
  exact (weightedOffsetAverage_hasDerivAt hU (smoothOn_iteratedDeriv hU hf 2)
    (by fun_prop : ContinuousOn (fun r : ℝ => 1-r) (Icc 0 1)) hh).deriv

end GPFilament.NormalKernel
