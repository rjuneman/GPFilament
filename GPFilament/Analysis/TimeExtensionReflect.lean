/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.TimeExtensionDefs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Function
open scoped Topology BigOperators

noncomputable section

namespace GPFilament.Prelim


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def timeHalf (E : Type*) : Set (ℝ × E) := Ici 0 ×ˢ univ
private def timeLeft (E : Type*) : Set (ℝ × E) := Iio 0 ×ˢ univ

private def timeScaling (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) :
    (ℝ × E) →L[ℝ] (ℝ × E) :=
  (c • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

private theorem timeScaling_apply (c : ℝ) (p : ℝ × E) :
    timeScaling E c p = (c*p.1,p.2) := rfl

private def timeCoefficient (a : ℕ → ℝ) (k j : ℕ) := a j * (-(2:ℝ)^j)^k

private theorem timeCoefficient_norm (a : ℕ → ℝ) (k j : ℕ) :
    ‖timeCoefficient a k j‖ = |a j| * ((2:ℝ)^j)^k := by
  rw [Real.norm_eq_abs, timeCoefficient, abs_mul, abs_pow, abs_neg, abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)]

private theorem timeCoefficient_hasSum {a : ℕ → ℝ} (ha : IsExtensionWeight a) (k : ℕ) :
    HasSum (timeCoefficient a k) 1 := by
  have H : Summable (fun j => ‖timeCoefficient a k j‖) := by
    simpa only [timeCoefficient_norm] using ha.summable k
  exact (ha.tsum_eq_one k) ▸ H.of_norm.hasSum

private def timeReflect (a : ℕ → ℝ) (k : ℕ) (h : ℝ × E → F) (p : ℝ × E) : F :=
  if p.1 < 0 then ∑' j, timeCoefficient a k j • h (timeScaling E (-(2:ℝ)^j) p)
  else h p

private theorem timeScaling_half {p : ℝ × E} (hp : p.1 ≤ 0) (j : ℕ) :
    timeScaling E (-(2:ℝ)^j) p ∈ timeHalf E := by
  exact ⟨mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)) hp, mem_univ _⟩

private theorem timeScaling_tail {R : ℝ} {p : ℝ × E} (hp : p.1 < 0) :
    ∃ L : ℕ, ∀ᶠ q in 𝓝 p, q.1 < 0 ∧ ∀ j ≥ L, R < (timeScaling E (-(2:ℝ)^j) q).1 := by
  let δ := -p.1/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hpδ : p.1 < -δ := by dsimp [δ]; linarith
  have hpow : Tendsto (fun j : ℕ => (2:ℝ)^j * δ) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hδ
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hpow.eventually (eventually_gt_atTop R))
  refine ⟨L,?_⟩
  have hn := continuous_fst.continuousAt.eventually (Iio_mem_nhds hpδ)
  filter_upwards [hn] with q (hq : q.1 < -δ)
  refine ⟨by linarith, fun j hj => ?_⟩
  have hw := hL j hj
  change R < -(2:ℝ)^j * q.1
  nlinarith [mul_le_mul_of_nonneg_left (show δ ≤ -q.1 by linarith) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)]

private theorem timeReflect_eq_sum {R : ℝ} {a : ℕ → ℝ} {h : ℝ × E → F}
    (hzero : ∀ p : ℝ × E, R < p.1 → h p = 0) (k L : ℕ) {q : ℝ × E}
    (hq : q.1 < 0) (htail : ∀ j ≥ L, R < (timeScaling E (-(2:ℝ)^j) q).1) :
    timeReflect a k h q =
      ∑ j ∈ Finset.range L, timeCoefficient a k j • h (timeScaling E (-(2:ℝ)^j) q) := by
  rw [timeReflect, ite_eq_left hq]
  apply tsum_eq_sum
  intro j hj
  rw [hzero _ (htail j (by simpa only [Finset.mem_range,not_lt] using hj)),smul_zero]

private theorem timeReflect_local {R : ℝ} {a : ℕ → ℝ} {h : ℝ × E → F}
    (hzero : ∀ p : ℝ × E, R < p.1 → h p = 0) (k : ℕ) {p : ℝ × E} (hp : p.1 < 0) :
    ∃ L : ℕ, ∀ᶠ q in 𝓝 p, timeReflect a k h q =
      ∑ j ∈ Finset.range L, timeCoefficient a k j • h (timeScaling E (-(2:ℝ)^j) q) := by
  obtain ⟨L,hL⟩ := timeScaling_tail (R := R) hp
  exact ⟨L,hL.mono (fun _ hq => timeReflect_eq_sum hzero k L hq.1 hq.2)⟩

private theorem timeReflect_summable {R : ℝ} {a : ℕ → ℝ} (ha : IsExtensionWeight a)
    {h : ℝ × E → F} (hzero : ∀ p : ℝ × E, R < p.1 → h p = 0) (k : ℕ)
    {p : ℝ × E} (hp : p.1 ≤ 0) :
    HasSum (fun j => timeCoefficient a k j • h (timeScaling E (-(2:ℝ)^j) p))
      (timeReflect a k h p) := by
  rcases hp.lt_or_eq with hp | hp
  · have hδ : 0 < -p.1 := neg_pos.mpr hp
    have H := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const hδ).eventually
      (eventually_gt_atTop R)
    obtain ⟨L,hL⟩ := eventually_atTop.mp H
    have hs : Summable (fun j => timeCoefficient a k j • h (timeScaling E (-(2:ℝ)^j) p)) := by
      apply summable_of_ne_finset_zero (s := Finset.range L)
      intro j hj
      rw [hzero,smul_zero]
      simpa only [timeScaling_apply, neg_mul, mul_neg] using hL j (by simpa only [Finset.mem_range,not_lt] using hj)
    simpa only [timeReflect, ite_eq_left hp] using hs.hasSum
  · simp only [timeReflect, hp, lt_self_iff_false, ite_false]
    convert (timeCoefficient_hasSum ha k).smul_const (h p) using 1
    · funext j
      rw [show timeScaling E (-(2:ℝ)^j) p = p by rw [timeScaling_apply,hp,mul_zero]; exact Prod.ext hp.symm rfl]
    · simp

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem timeHalf_mem_bound {R : ℝ} {h : ℝ × E → F}
    (hc : ContinuousOn h (timeHalf E)) (hz : ∀ p : ℝ × E, R < p.1 → h p = 0) (x : E) :
    ∃ C ≥ 0, ∀ᶠ y in 𝓝 x, ∀ t ≥ 0, ‖h (t,y)‖ ≤ C := by
  let S := Icc (0:ℝ) R ×ˢ ({x} : Set E)
  have hcS : IsCompact S := isCompact_Icc.prod isCompact_singleton
  have hS : S ⊆ timeHalf E := fun _ h => ⟨h.1.1,mem_univ _⟩
  obtain ⟨C,hC⟩ := hcS.exists_bound_of_continuousOn (hc.mono hS)
  let D := max 0 C + 1
  have hD : 0 ≤ D := by dsimp [D]; linarith [le_max_left 0 C]
  obtain ⟨U,hU,he⟩ := (continuousOn_iff'.mp hc.norm) (Iio D) isOpen_Iio
  have hIn : S ⊆ U := by
    intro p hp
    have hh : h p ∈ {y : F | ‖y‖ < D} := (hC p hp).trans_lt (by dsimp [D]; linarith [le_max_right 0 C])
    have hh' : p ∈ (fun p => ‖h p‖) ⁻¹' Iio D ∩ timeHalf E := ⟨hh,hS hp⟩
    rw [he] at hh'
    exact hh'.1
  obtain ⟨_,V,_,hV,hu,hx,hUV⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hU hIn
  refine ⟨D,hD,?_⟩
  filter_upwards [hV.mem_nhds (hx (mem_singleton x))] with y hy
  intro t ht
  by_cases ht' : t ≤ R
  · have hU' : (t,y) ∈ U ∩ timeHalf E := ⟨hUV ⟨hu ⟨ht,ht'⟩,hy⟩,⟨ht,mem_univ _⟩⟩
    rw [← he] at hU'
    exact hU'.1.le
  · rw [hz _ (lt_of_not_ge ht')]
    simpa only [norm_zero] using hD

private theorem timeReflect_continuous {R : ℝ}
    {a : ℕ → ℝ} (ha : IsExtensionWeight a) {h : ℝ × E → F}
    (hc : ContinuousOn h (timeHalf E)) (hz : ∀ p : ℝ × E, R < p.1 → h p = 0) (k : ℕ) :
    Continuous (timeReflect a k h) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.1 < 0
  · obtain ⟨L,hL⟩ := timeReflect_local hz (a := a) k hp
    let f (q : ℝ × E) := ∑ j ∈ Finset.range L, timeCoefficient a k j •
      h (timeScaling E (-(2:ℝ)^j) q)
    have he : timeReflect a k h =ᶠ[𝓝 p] f := hL
    apply ContinuousAt.congr (f := f) _ he.symm
    change Tendsto f (𝓝 p) (𝓝 (f p))
    apply tendsto_finsetSum
    intro j _
    have hl := (timeScaling E (-(2:ℝ)^j)).continuous.continuousAt (x := p)
    have ht : Tendsto (timeScaling E (-(2:ℝ)^j)) (𝓝 p) (𝓝[timeHalf E] (timeScaling E (-(2:ℝ)^j) p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hl, by
        filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds hp)] with q (hq : q.1 < 0)
        exact timeScaling_half hq.le j⟩
    exact ((hc _ (timeScaling_half hp.le j)).tendsto.comp ht).const_smul _
  · have hr : ContinuousWithinAt (timeReflect a k h) (timeHalf E) p :=
      (hc p ⟨le_of_not_gt hp,mem_univ _⟩).congr
        (fun q hq => ite_eq_right (not_lt.mpr hq.1)) (ite_eq_right hp)
    let L := Iic (0:ℝ) ×ˢ (univ : Set E)
    suffices hl : ContinuousWithinAt (timeReflect a k h) L p by
      have hh := hr.union hl
      rw [show timeHalf E ∪ L = univ by ext q; simp [timeHalf,L,le_total 0 q.1],
        continuousWithinAt_univ] at hh
      exact hh
    by_cases hpos : 0 < p.1
    · exact (continuousWithinAt_of_notMem_closure (by simpa [L,(isClosed_Iic.prod isClosed_univ).closure_eq] using hpos))
    · have hp₀ : p.1 = 0 := le_antisymm (le_of_not_gt hpos) (le_of_not_gt hp)
      let I : F →ₗᵢ[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
      let g (q : ℝ × E) (j : ℕ) := timeCoefficient a k j • h (timeScaling E (-(2:ℝ)^j) q)
      have hsum (q : ℝ × E) (hq : q ∈ L) : HasSum (fun j => I (g q j)) (I (timeReflect a k h q)) :=
        I.toContinuousLinearMap.hasSum (timeReflect_summable ha hz k hq.1)
      obtain ⟨C,hC,hCb⟩ := timeHalf_mem_bound hc hz p.2
      have hBd : Summable fun j => C * (|a j| * ((2:ℝ)^j)^k) := (ha.summable k).mul_left C
      have hlim (j : ℕ) : Tendsto (fun q => I (g q j)) (𝓝[L] p) (𝓝 (I (g p j))) := by
        apply I.continuous.continuousAt.tendsto.comp
        have hscale : Tendsto (timeScaling E (-(2:ℝ)^j)) (𝓝[L] p)
            (𝓝[timeHalf E] (timeScaling E (-(2:ℝ)^j) p)) :=
          tendsto_nhdsWithin_iff.mpr ⟨(timeScaling E (-(2:ℝ)^j)).continuous.continuousAt.continuousWithinAt,
            eventually_mem_nhdsWithin.mono (fun q (hq : q ∈ L) => timeScaling_half hq.1 j)⟩
        exact ((hc _ (timeScaling_half hp₀.le j)).tendsto.comp hscale).const_smul _
      have hbound : ∀ᶠ q in 𝓝[L] p, ∀ j, ‖I (g q j)‖ ≤ C * (|a j| * ((2:ℝ)^j)^k) := by
        filter_upwards [continuous_snd.continuousAt.continuousWithinAt.eventually hCb,
          eventually_mem_nhdsWithin] with q hq (hL : q ∈ L) j
        rw [I.norm_map, norm_smul, timeCoefficient_norm, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hq _ (timeScaling_half hL.1 j).1) (by positivity)
      have H := tendsto_tsum_of_dominated_convergence hBd hlim hbound
      rw [(hsum p ⟨hp₀.le,mem_univ _⟩).tsum_eq] at H
      apply I.isometry.isEmbedding.tendsto_nhds_iff.mpr
      exact H.congr' (eventually_mem_nhdsWithin.mono (fun q hq => (hsum q hq).tsum_eq))

end GPFilament.Prelim
