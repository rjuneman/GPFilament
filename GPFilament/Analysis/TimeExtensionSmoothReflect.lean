/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.TimeExtensionDefs
import all GPFilament.Analysis.TimeExtensionReflect
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod

open Set Filter Function

universe u v
open scoped Topology BigOperators

noncomputable section

namespace GPFilament.Prelim

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem timeHalf_unique : UniqueDiffOn ℝ (timeHalf E) :=
  (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ

private def timeProj (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℝ × E) →L[ℝ] (ℝ × E) :=
  (ContinuousLinearMap.fst ℝ ℝ E).prod 0

private theorem timeScaling_split (c : ℝ) :
    timeScaling E c = c • timeProj E + timeScaling E 0 := by
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext <;> simp [timeScaling_apply,timeProj]

private theorem timeReflect_deriv_parts {R : ℝ} {a : ℕ → ℝ} (ha : IsExtensionWeight a)
    {h : ℝ × E → F} (hh : ContDiffOn ℝ ∞ₛ h (timeHalf E)) (hz : ∀ p : ℝ × E, R < p.1 → h p = 0)
    (k : ℕ) :
    let d := fderivWithin ℝ h (timeHalf E)
    let ht (p : ℝ × E) := (d p).comp (timeProj E)
    let hx (p : ℝ × E) := (d p).comp (timeScaling E 0)
    (ContDiffOn ℝ ∞ₛ ht (timeHalf E) ∧ ContDiffOn ℝ ∞ₛ hx (timeHalf E)) ∧
    ((∀ p : ℝ × E, R < p.1 → ht p = 0) ∧ (∀ p : ℝ × E, R < p.1 → hx p = 0)) ∧
    ∀ p : ℝ × E, HasFDerivAt (timeReflect a k h)
      (timeReflect a (k+1) ht p + timeReflect a k hx p) p := by
  let d := fderivWithin ℝ h (timeHalf E)
  let ht (p : ℝ × E) := (d p).comp (timeProj E)
  let hx (p : ℝ × E) := (d p).comp (timeScaling E 0)
  have hd := hh.fderivWithin timeHalf_unique (show ∞ₛ + 1 ≤ ∞ₛ by simp)
  have hts : ContDiffOn ℝ ∞ₛ ht (timeHalf E) := hd.clm_comp contDiffOn_const
  have hxs : ContDiffOn ℝ ∞ₛ hx (timeHalf E) := hd.clm_comp contDiffOn_const
  have hdz (p : ℝ × E) (hp : R < p.1) : d p = 0 := by
    have H : h =ᶠ[𝓝 p] (0 : (ℝ × E) → F) := by
      filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hp)] with q hq using hz q hq
    have H' := H.filter_mono (nhdsWithin_le_nhds (s := timeHalf E) (a := p))
    change fderivWithin ℝ h (timeHalf E) p = 0
    rw [H'.fderivWithin_eq H.eq_of_nhds, fderivWithin_zero]
    rfl
  have htz (p : ℝ × E) (hp : R < p.1) : ht p = 0 := by simp [ht,hdz p hp]
  have hxz (p : ℝ × E) (hp : R < p.1) : hx p = 0 := by simp [hx,hdz p hp]
  refine ⟨⟨hts,hxs⟩,⟨htz,hxz⟩,?_⟩
  let D (p : ℝ × E) := timeReflect a (k+1) ht p + timeReflect a k hx p
  have hD : Continuous D := (timeReflect_continuous ha hts.continuousOn htz _).add
    (timeReflect_continuous ha hxs.continuousOn hxz _)
  have hR : Continuous (timeReflect a k h) := timeReflect_continuous ha hh.continuousOn hz _
  have hneg (p : ℝ × E) (hp : p.1 < 0) : HasFDerivAt (timeReflect a k h) (D p) p := by
    obtain ⟨L,hL⟩ := timeScaling_tail (R := R) hp
    have he := hL.mono (fun _ hq => timeReflect_eq_sum (a := a) hz k L hq.1 hq.2)
    have hpp := hL.self_of_nhds
    let B (j : ℕ) := timeScaling E (-(2:ℝ)^j)
    have hcomp (j : ℕ) : HasFDerivAt (fun q => h (B j q)) ((d (B j p)).comp (B j)) p := by
      have hB : B j p ∈ Ioi (0:ℝ) ×ˢ (univ : Set E) :=
        ⟨mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity)) hp,mem_univ _⟩
      have hhB : timeHalf E ∈ 𝓝 (B j p) :=
        mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds hB) (fun _ h => ⟨h.1.le,h.2⟩)
      have hdB : HasFDerivAt h (d (B j p)) (B j p) :=
        (((hh.differentiableOn (by simp)) _ (timeScaling_half hp.le j)).hasFDerivWithinAt).hasFDerivAt hhB
      exact hdB.comp p (B j).hasFDerivAt
    have hf := (HasFDerivAt.fun_sum (u := Finset.range L)
      (fun j _ => (hcomp j).const_smul (timeCoefficient a k j))).congr_of_eventuallyEq he
    have hsplit (j : ℕ) :
        timeCoefficient a k j • (d (B j p)).comp (B j) =
          timeCoefficient a (k+1) j • ht (B j p) + timeCoefficient a k j • hx (B j p) := by
      have hb : (d (B j p)).comp (B j) = (-(2:ℝ)^j) • ht (B j p) + hx (B j p) := by
        conv_lhs => arg 2; rw [show B j = timeScaling E (-(2:ℝ)^j) from rfl, timeScaling_split]
        apply ContinuousLinearMap.ext
        intro q
        simp [ht,hx]
      rw [hb,smul_add,smul_smul]
      congr 2
      unfold timeCoefficient
      rw [pow_succ,mul_assoc]
    convert hf using 1
    simp only [D,timeReflect_eq_sum htz (k+1) L hpp.1 hpp.2,
      timeReflect_eq_sum hxz k L hpp.1 hpp.2,hsplit,Finset.sum_add_distrib,B]
  intro p
  by_cases hp : p.1 < 0
  · exact hneg p hp
  · have hh' : HasFDerivWithinAt h (d p) (timeHalf E) p :=
      (hh.differentiableOn (by simp) p ⟨le_of_not_gt hp,mem_univ _⟩).hasFDerivWithinAt
    have he : D p = d p := by
      simp only [D,timeReflect,ite_eq_right hp]
      apply ContinuousLinearMap.ext
      intro q
      change d p (q.1,0) + d p ((0:ℝ)*q.1,q.2) = d p q
      rw [zero_mul,← map_add]
      congr 1
      simp
    have hright : HasFDerivWithinAt (timeReflect a k h) (D p) (timeHalf E) p := by
      rw [he]
      exact hh'.congr (fun q hq => ite_eq_right (not_lt.mpr hq.1)) (ite_eq_right hp)
    have hleft := hasFDerivWithinAt_closure_of_tendsto_fderiv
      (s := timeLeft E) (f := timeReflect a k h) (x := p) (f' := D p)
      (fun q hq => (hneg q hq.1).differentiableAt.differentiableWithinAt)
      ((convex_Iio _).prod convex_univ) (isOpen_Iio.prod isOpen_univ)
      (fun q _ => hR.continuousAt.continuousWithinAt)
      (hD.continuousAt.continuousWithinAt.tendsto.congr'
        (eventually_mem_nhdsWithin.mono (fun q hq => (hneg q hq.1).fderiv.symm)))
    have he' : timeHalf E ∪ closure (timeLeft E) = univ := by
      rw [timeLeft,closure_prod_eq,closure_Iio,closure_univ]
      ext q
      simp only [timeHalf,mem_union,mem_prod,mem_Ici,mem_Iic,mem_univ,and_true,iff_true]
      exact le_total _ _
    exact (hasFDerivWithinAt_univ.mp (he' ▸ hright.union hleft))

private theorem timeReflect_smooth_aux {G : Type (max u v)} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {R : ℝ} {a : ℕ → ℝ} (ha : IsExtensionWeight a)
    {h : ℝ × E → G} (hh : ContDiffOn ℝ ∞ₛ h (timeHalf E)) (hz : ∀ p : ℝ × E, R < p.1 → h p = 0)
    (k : ℕ) : ContDiff ℝ ∞ₛ (timeReflect a k h) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing G k with
  | zero => exact contDiff_zero.mpr (timeReflect_continuous ha hh.continuousOn hz k)
  | succ n ih =>
    obtain ⟨⟨ht,hx⟩,⟨htz,hxz⟩,hd⟩ := timeReflect_deriv_parts ha hh hz k
    rw [Nat.cast_succ]
    refine contDiff_succ_iff_fderiv.mpr ⟨fun p => (hd p).differentiableAt,?_ ,?_⟩
    · intro h
      exact False.elim (WithTop.coe_ne_top h)
    · rw [show fderiv ℝ (timeReflect a k h) = _ from funext (fun p => (hd p).fderiv)]
      exact (ih ht htz (k+1)).add (ih hx hxz k)

private theorem timeReflect_smooth {R : ℝ} {a : ℕ → ℝ} (ha : IsExtensionWeight a)
    {h : ℝ × E → F} (hh : ContDiffOn ℝ ∞ₛ h (timeHalf E)) (hz : ∀ p : ℝ × E, R < p.1 → h p = 0)
    (k : ℕ) : ContDiff ℝ ∞ₛ (timeReflect a k h) := by
  let I : ULift.{u} F ≃L[ℝ] F := ContinuousLinearEquiv.ulift
  let g := I.symm ∘ h
  have hg := I.symm.contDiff.comp_contDiffOn hh
  have hgz (p : ℝ × E) (hp : R < p.1) : g p = 0 := by simp [g,hz p hp]
  have H := timeReflect_smooth_aux.{u,v} ha hg hgz k
  have he : I ∘ timeReflect a k g = timeReflect a k h := by
    funext p
    by_cases hp : p.1 < 0
    · have hsum := I.toContinuousLinearMap.hasSum (timeReflect_summable ha hgz k hp.le)
      have hsum' := timeReflect_summable ha hz k hp.le
      exact hsum.unique (by simpa only [g,Function.comp_apply,ContinuousLinearEquiv.coe_coe,
        map_smul,I.apply_symm_apply] using hsum')
    · simp [timeReflect,hp,g]
  rw [← he]
  exact I.contDiff.comp H

end GPFilament.Prelim
