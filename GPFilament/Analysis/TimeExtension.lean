/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Analysis.TimeExtensionWeights
import all GPFilament.Analysis.TimeExtensionReflect
import all GPFilament.Analysis.TimeExtensionSmoothReflect
import all GPFilament.Analysis.TimeExtensionCutoff

open Set Filter Function
open scoped Topology BigOperators

noncomputable section

namespace GPFilament.Prelim

local notation "∞ₛ" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def timeAffine (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (c d : ℝ) :
    (ℝ × E) →ᴬ[ℝ] (ℝ × E) :=
  (timeScaling E d).toContinuousAffineMap + ContinuousAffineMap.const ℝ (ℝ × E) (c,0)

private theorem timeAffine_apply (c d : ℝ) (p : ℝ × E) :
    timeAffine E c d p = (d*p.1+c,p.2) := by
  change (d*p.1,p.2) + (c,0) = _
  simp [Prod.add_def]

private theorem timeAffine_smooth (c d : ℝ) : ContDiff ℝ ∞ₛ (timeAffine E c d) := by
  have he : (timeAffine E c d : (ℝ × E) → ℝ × E) = fun p => (d*p.1+c,p.2) :=
    funext (timeAffine_apply c d)
  rw [he]
  exact ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk contDiff_snd

private def timePatch (a : ℕ → ℝ) (χ : ℝ → ℝ) (c d : ℝ) (f : ℝ × E → F) : ℝ × E → F :=
  timeReflect a 0 (fun p => χ p.1 • f (timeAffine E c d p)) ∘ timeAffine E (-(d*c)) d

private theorem timePatch_smooth {a : ℕ → ℝ} (ha : IsExtensionWeight a) {χ : ℝ → ℝ}
    {η b c d s₁ s₂ : ℝ} (hη : 0 < η) (hb : η ≤ b) (hχ : IsEndCutoff η χ)
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ₛ f (Icc s₁ s₂ ×ˢ univ))
    (hm : MapsTo (timeAffine E c d) (Icc 0 b ×ˢ univ) (Icc s₁ s₂ ×ˢ univ)) :
    ContDiff ℝ ∞ₛ (timePatch a χ c d f) := by
  have hfn := hf.comp (timeAffine_smooth (E := E) c d).contDiffOn hm
  have hcut := timeCutoff_smooth hη hb hχ hfn
  have hz (p : ℝ × E) (hp : η < p.1) : χ p.1 • f (timeAffine E c d p) = 0 := by
    rw [hχ.eq_zero _ hp.le, zero_smul]
  exact (timeReflect_smooth ha hcut hz 0).comp (timeAffine_smooth (E := E) (-(d*c)) d)

private theorem timePatch_left {a : ℕ → ℝ} {χ : ℝ → ℝ} {η s₁ s₂ : ℝ}
    (hs : s₁ + η ≤ s₂) (hη : 0 < η) (hχ : IsEndCutoff η χ)
    (f : ℝ → E → F) (p : ℝ × E) (hp : p.1 ≤ s₁+η/2) :
    timeExtend a χ s₁ s₂ (fun t => f t p.2) p.1 = timePatch a χ s₁ 1 (uncurry f) p := by
  have H : timeAffine E (-(1*s₁)) 1 p = (p.1-s₁,p.2) := by
    rw [timeAffine_apply,one_mul,one_mul,sub_eq_add_neg]
  simp only [timePatch,comp_apply,H,timeReflect,timeCoefficient,pow_zero,mul_one]
  by_cases h : p.1 < s₁
  · rw [timeExtend,ite_eq_left h,ite_eq_left (sub_neg.mpr h)]
    congr 1
    funext j
    rw [timeScaling_apply,timeAffine_apply,one_mul]
    have he : -(2:ℝ)^j*(p.1-s₁) = 2^j*(s₁-p.1) := by ring
    simp only [he,Function.uncurry_def,add_comm,mul_smul]
  · have h₀ : 0 ≤ p.1-s₁ := sub_nonneg.mpr (le_of_not_gt h)
    rw [timeExtend,ite_eq_right h,ite_eq_left (show p.1 ≤ s₂ by linarith),
      ite_eq_right (not_lt.mpr h₀),hχ.eq_one _ (by linarith), one_smul,timeAffine_apply,one_mul,sub_add_cancel]
    rfl

private theorem timePatch_right {a : ℕ → ℝ} {χ : ℝ → ℝ} {η s₁ s₂ : ℝ}
    (hs : s₁ + η ≤ s₂) (hη : 0 < η) (hχ : IsEndCutoff η χ)
    (f : ℝ → E → F) (p : ℝ × E) (hp : s₂-η/2 ≤ p.1) :
    timeExtend a χ s₁ s₂ (fun t => f t p.2) p.1 = timePatch a χ s₂ (-1) (uncurry f) p := by
  have H : timeAffine E (-(-1*s₂)) (-1) p = (s₂-p.1,p.2) := by
    rw [timeAffine_apply]
    congr 1
    ring
  simp only [timePatch,comp_apply,H,timeReflect,timeCoefficient,pow_zero,mul_one]
  rw [timeExtend,ite_eq_right (show ¬p.1 < s₁ by linarith)]
  by_cases h : p.1 ≤ s₂
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr (sub_nonneg.mpr h)),hχ.eq_one _ (by linarith),one_smul,
      timeAffine_apply,Function.uncurry_def]
    congr 1
    ring
  · rw [ite_eq_right h,ite_eq_left (sub_neg.mpr (lt_of_not_ge h))]
    congr 1
    funext j
    rw [timeScaling_apply,timeAffine_apply]
    have he : -(2:ℝ)^j*(s₂-p.1) = 2^j*(p.1-s₂) := by ring
    simp only [he,Function.uncurry_def,mul_smul,neg_one_mul]
    rw [sub_eq_neg_add s₂ (2^j*(p.1-s₂)), add_comm]

private theorem timePatch_maps_left (s₁ s₂ : ℝ) :
    MapsTo (timeAffine E s₁ 1) (Icc 0 (s₂-s₁) ×ˢ univ) (Icc s₁ s₂ ×ˢ univ) := by
  intro p hp
  rw [timeAffine_apply,one_mul]
  exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,mem_univ _⟩

private theorem timePatch_maps_right (s₁ s₂ : ℝ) :
    MapsTo (timeAffine E s₂ (-1)) (Icc 0 (s₂-s₁) ×ˢ univ) (Icc s₁ s₂ ×ˢ univ) := by
  intro p hp
  rw [timeAffine_apply,neg_one_mul]
  exact ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,mem_univ _⟩

public theorem IsExtensionWeight.contDiff_timeExtend {a : ℕ → ℝ} (ha : IsExtensionWeight a) {χ : ℝ → ℝ}
    {s₁ s₂ η : ℝ} (hη : 0 < η) (hs : s₁ + η ≤ s₂) (hχ : IsEndCutoff η χ) {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} (hf : ContDiffOn ℝ ∞ₛ (uncurry f) (Icc s₁ s₂ ×ˢ univ)) :
    ContDiff ℝ ∞ₛ fun x : ℝ × E => timeExtend a χ s₁ s₂ (fun t => f t x.2) x.1 := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h₁ : p.1 ≤ s₁
  · apply (timePatch_smooth ha hη (by linarith) hχ hf (timePatch_maps_left s₁ s₂)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds (show p.1 < s₁+η/2 by linarith))]
      with q hq using timePatch_left hs hη hχ f q hq.le
  · by_cases h₂ : s₂ ≤ p.1
    · apply (timePatch_smooth ha hη (by linarith) hχ hf (timePatch_maps_right s₁ s₂)).contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds (show s₂-η/2 < p.1 by linarith))]
        with q hq using timePatch_right hs hη hχ f q hq.le
    · have hmem : p ∈ Ioo s₁ s₂ ×ˢ (univ : Set E) := ⟨⟨lt_of_not_ge h₁,lt_of_not_ge h₂⟩,mem_univ _⟩
      have hn := (isOpen_Ioo.prod isOpen_univ).mem_nhds hmem
      apply (hf.contDiffAt (mem_of_superset hn (fun _ hx => ⟨Ioo_subset_Icc_self hx.1,hx.2⟩))).congr_of_eventuallyEq
      filter_upwards [hn] with q hq
      exact (timeExtend_eq hη hχ (fun t => f t q.2)).1 q.1 (Ioo_subset_Icc_self hq.1)

end GPFilament.Prelim
