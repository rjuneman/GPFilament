/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingVariation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Differentiation of the moving density under the integral -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Topology

namespace GPFilament.Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- An integrable envelope for powers of the norms of the spatial slices. -/
def Envelope {E : Type*} [NormedAddCommGroup E] (T : ℝ) (p : ℕ) (f : ℝ³ → ℝ → E) : Prop :=
  (∀ t ∈ Icc 0 T, Continuous (f · t)) ∧ ∃ K : ℝ³ → ℝ, Integrable K ∧
    ∀ x t, t ∈ Icc 0 T → ‖f x t‖^p ≤ K x

/-- A common pointwise bound on a family of continuous slices. -/
def UniformBound {E : Type*} [NormedAddCommGroup E] (T : ℝ) (f : ℝ³ → ℝ → E) : Prop :=
  (∀ t ∈ Icc 0 T, Continuous (f · t)) ∧ ∃ M ≥ (0 : ℝ), ∀ x t, t ∈ Icc 0 T → ‖f x t‖ ≤ M

namespace Envelope

variable {T : ℝ} {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {p : ℕ}

theorem congr {f g : ℝ³ → ℝ → E} (hf : Envelope T p f) (h : ∀ x t, t ∈ Icc 0 T → f x t = g x t) :
    Envelope T p g := by
  obtain ⟨K,hK,hb⟩ := hf.2
  exact ⟨fun t ht ↦ (funext fun x ↦ h x t ht) ▸ hf.1 t ht,
    K,hK,fun x t ht ↦ (h x t ht) ▸ hb x t ht⟩

theorem integrable {f : ℝ³ → ℝ → E} (hf : Envelope T 1 f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (f · t) := by
  obtain ⟨K,hK,hb⟩ := hf.2
  exact hK.mono' (hf.1 t ht).aestronglyMeasurable (.of_forall fun x ↦ by simpa using hb x t ht)

theorem add {f g : ℝ³ → ℝ → E} (hf : Envelope T 1 f) (hg : Envelope T 1 g) :
    Envelope T 1 (fun x t ↦ f x t + g x t) := by
  obtain ⟨K,hK,hb⟩ := hf.2
  obtain ⟨L,hL,hc⟩ := hg.2
  refine ⟨fun t ht ↦ (hf.1 t ht).add (hg.1 t ht), fun x ↦ K x + L x, hK.add hL, fun x t ht ↦ ?_⟩
  simpa only [pow_one] using (norm_add_le (f x t) (g x t)).trans
    (add_le_add (by simpa using hb x t ht) (by simpa using hc x t ht))

theorem neg {f : ℝ³ → ℝ → E} (hf : Envelope T p f) : Envelope T p (fun x t ↦ -f x t) := by
  obtain ⟨K,hK,hb⟩ := hf.2
  exact ⟨fun t ht ↦ (hf.1 t ht).neg,K,hK,fun x t ht ↦ by simpa only [norm_neg] using hb x t ht⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ³ → ℝ → E} (hf : ∀ i ∈ s, Envelope T 1 (f i)) :
    Envelope T 1 (fun x t ↦ ∑ i ∈ s, f i x t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ _ ↦ by simpa only [Finset.sum_empty] using continuous_const (y := (0 : E)),
      0, by simp, fun _ _ _ ↦ by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem bilinear {G : Type*} [NormedAddCommGroup G] {f : ℝ³ → ℝ → E} {g : ℝ³ → ℝ → F}
    {B : E → F → G} (hB : Continuous (uncurry B)) (hle : ∀ z w, ‖B z w‖ ≤ ‖z‖ * ‖w‖)
    (hf : Envelope T 2 f) (hg : Envelope T 2 g) : Envelope T 1 (fun x t ↦ B (f x t) (g x t)) := by
  obtain ⟨K,hK,hb⟩ := hf.2
  obtain ⟨L,hL,hc⟩ := hg.2
  refine ⟨fun t ht ↦ hB.comp ((hf.1 t ht).prodMk (hg.1 t ht)),
    fun x ↦ (K x + L x)/2, (hK.add hL).div_const _, fun x t ht ↦ ?_⟩
  rw [pow_one]
  refine (hle _ _).trans ?_
  nlinarith [sq_nonneg (‖f x t‖ - ‖g x t‖), hb x t ht, hc x t ht]

theorem inner {f g : ℝ³ → ℝ → ℂ} (hf : Envelope T 2 f) (hg : Envelope T 2 g) :
    Envelope T 1 (fun x t ↦ ⟪f x t,g x t⟫_ℝ) :=
  bilinear (continuous_fst.inner continuous_snd) (norm_inner_le_norm (𝕜 := ℝ)) hf hg

theorem mul {f g : ℝ³ → ℝ → ℝ} (hf : Envelope T 2 f) (hg : Envelope T 2 g) :
    Envelope T 1 (fun x t ↦ f x t * g x t) :=
  bilinear (continuous_fst.mul continuous_snd) (fun z w ↦ (norm_mul z w).le) hf hg

theorem I_mul {f : ℝ³ → ℝ → ℂ} (hf : Envelope T p f) : Envelope T p (fun x t ↦ Complex.I * f x t) := by
  obtain ⟨K,hK,hb⟩ := hf.2
  exact ⟨fun t ht ↦ (hf.1 t ht).const_mul _, K,hK,fun x t ht ↦ by simpa [norm_mul] using hb x t ht⟩

end Envelope

namespace UniformBound

variable {T : ℝ}

theorem const (a : ℝ) : UniformBound T (fun _ _ ↦ a) :=
  ⟨fun _ _ ↦ continuous_const, ‖a‖,norm_nonneg _,fun _ _ _ ↦ le_rfl⟩

theorem add {f g : ℝ³ → ℝ → ℝ} (hf : UniformBound T f) (hg : UniformBound T g) :
    UniformBound T (fun x t ↦ f x t + g x t) := by
  obtain ⟨m,hm,hb⟩ := hf.2
  obtain ⟨n,hn,hc⟩ := hg.2
  exact ⟨fun t ht ↦ (hf.1 t ht).add (hg.1 t ht), m+n, add_nonneg hm hn,
    fun x t ht ↦ (norm_add_le _ _).trans (add_le_add (hb x t ht) (hc x t ht))⟩

theorem mul {f g : ℝ³ → ℝ → ℝ} (hf : UniformBound T f) (hg : UniformBound T g) :
    UniformBound T (fun x t ↦ f x t * g x t) := by
  obtain ⟨m,hm,hb⟩ := hf.2
  obtain ⟨n,hn,hc⟩ := hg.2
  exact ⟨fun t ht ↦ (hf.1 t ht).mul (hg.1 t ht), m*n, mul_nonneg hm hn,
    fun x t ht ↦ (norm_mul _ _).le.trans
      (mul_le_mul (hb x t ht) (hc x t ht) (norm_nonneg _) hm)⟩

theorem inner {f g : ℝ³ → ℝ → ℂ} (hf : UniformBound T f) (hg : UniformBound T g) :
    UniformBound T (fun x t ↦ ⟪f x t,g x t⟫_ℝ) := by
  obtain ⟨m,hm,hb⟩ := hf.2
  obtain ⟨n,hn,hc⟩ := hg.2
  exact ⟨fun t ht ↦ (hf.1 t ht).inner (hg.1 t ht),m*n,mul_nonneg hm hn,
    fun x t ht ↦ (norm_inner_le_norm _ _).trans
      (mul_le_mul (hb x t ht) (hc x t ht) (norm_nonneg _) hm)⟩

theorem innerEnvelope {f g : ℝ³ → ℝ → ℂ} (hf : UniformBound T f) (hg : Envelope T 2 g) :
    Envelope T 2 (fun x t ↦ ⟪f x t,g x t⟫_ℝ) := by
  obtain ⟨m,hm,hb⟩ := hf.2
  obtain ⟨K,hK,hc⟩ := hg.2
  refine ⟨fun t ht ↦ (hf.1 t ht).inner (hg.1 t ht),fun x ↦ m^2*K x,hK.const_mul _,fun x t ht ↦ ?_⟩
  calc
    _ ≤ (m * ‖g x t‖)^2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb x t ht) (norm_nonneg _))) 2
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hc x t ht) (sq_nonneg _)

theorem mulEnvelope {f g : ℝ³ → ℝ → ℝ} (hf : UniformBound T f) (hg : Envelope T 1 g) :
    Envelope T 1 (fun x t ↦ f x t * g x t) := by
  obtain ⟨m,hm,hb⟩ := hf.2
  obtain ⟨K,hK,hc⟩ := hg.2
  refine ⟨fun t ht ↦ (hf.1 t ht).mul (hg.1 t ht),fun x ↦ m*K x,hK.const_mul _,fun x t ht ↦ ?_⟩
  simp only [pow_one,norm_mul] at hc ⊢
  exact mul_le_mul (hb x t ht) (hc x t ht) (norm_nonneg _) hm

theorem re {f : ℝ³ → ℝ → ℂ} (hf : UniformBound T f) : UniformBound T (fun x t ↦ (f x t).re) := by
  obtain ⟨m,hm,hb⟩ := hf.2
  exact ⟨fun t ht ↦ Complex.continuous_re.comp (hf.1 t ht),m,hm,
    fun x t ht ↦ (Complex.abs_re_le_norm _).trans (hb x t ht)⟩

end UniformBound

theorem slab_envelope {T : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ} (hf : IsSlabSobolev T f) :
    Envelope T 2 f :=
  ⟨fun _ ht ↦ (smooth_at_time hf.1 ht).continuous, slab_sq_envelope hT hf⟩

theorem slab_uniform {T : ℝ} {f : ℝ³ → ℝ → ℂ} (hf : IsSlabBounded T f) : UniformBound T f := by
  obtain ⟨m,hm⟩ := bounded_zero hf
  exact ⟨fun _ ht ↦ (smooth_at_time hf.1 ht).continuous, max m 0, le_max_right _ _,
    fun x t ht ↦ (hm x t ht).trans (le_max_left _ _)⟩

theorem diagonalRate_envelope {T c : ℝ} {V z V' z' : ℝ³ → ℝ → ℂ}
    {y y' : Fin 3 → ℝ³ → ℝ → ℝ} {θ θ' : ℝ³ → ℝ → ℝ} {g g' : Fin 3 → ℝ³ → ℝ → ℂ}
    (hV : UniformBound T V) (hVz : UniformBound T V') (hz : Envelope T 2 z) (hzz : Envelope T 2 z')
    (hy : ∀ i, UniformBound T (y i)) (hyz : ∀ i, UniformBound T (y' i))
    (hθ : UniformBound T θ) (hθz : UniformBound T θ')
    (hg : ∀ i, Envelope T 2 (g i)) (hgz : ∀ i, Envelope T 2 (g' i)) :
    Envelope T 1 (fun x t ↦ diagonalRate c (V x t) (z x t) (V' x t) (z' x t)
      (fun i ↦ y i x t) (fun i ↦ y' i x t) (θ x t) (θ' x t) (fun i ↦ g i x t) (fun i ↦ g' i x t)) := by
  have hkin := (UniformBound.const (T := T) 2).mulEnvelope
    (Envelope.sum Finset.univ (fun i _ ↦ (hg i).inner (hgz i)))
  have hap := (((UniformBound.const 2).mul (hV.inner hVz)).add
    ((UniformBound.const c).mul hθz)).mulEnvelope (hz.inner hz)
  have ha := (((UniformBound.const 2).mul ((hV.inner hV).add (UniformBound.const (-1)))).add
    ((UniformBound.const (2*c)).mul hθ)).mulEnvelope (hz.inner hzz)
  have hr := (UniformBound.const (T := T) 4).mulEnvelope
    (((hV.innerEnvelope hz).mul (hVz.innerEnvelope hz)).add
      ((hV.innerEnvelope hz).mul (hV.innerEnvelope hzz)))
  have hc := (UniformBound.const (T := T) c).mulEnvelope (Envelope.sum Finset.univ (fun i _ ↦
    ((hyz i).mulEnvelope (hz.I_mul.inner (hg i))).add
      ((hy i).mulEnvelope ((hzz.I_mul.inner (hg i)).add (hz.I_mul.inner (hgz i))))))
  apply ((((hkin.add hap).add ha).add hr).add hc.neg).congr
  intro x t _
  unfold diagonalRate
  ring

/-- Integrating a path with spatially integrable slices and dominated time derivative commutes with differentiation. -/
theorem hasDerivIntegral {T : ℝ} {q D : ℝ³ → ℝ → ℝ} (hD : Envelope T 1 D)
    (hq : ∀ r ∈ Icc 0 T, Integrable (q · r))
    (hqd : ∀ x r, r ∈ Icc 0 T → HasDerivWithinAt (q x) (D x r) (Icc 0 T) r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ x, q x r) (∫ x, D x t) (Icc 0 T) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  obtain ⟨K,hK,hbound⟩ := hD.2
  have hK0 (x : ℝ³) : 0 ≤ K x := (by positivity : 0 ≤ ‖D x t‖^1).trans (hbound x t ht)
  have hs : ∀ᶠ r in 𝓝[Icc 0 T \ {t}] t, r ∈ Icc 0 T :=
    mem_of_superset self_mem_nhdsWithin Set.sdiff_subset
  have heq : slope (fun r ↦ ∫ x, q x r) t =ᶠ[𝓝[Icc 0 T \ {t}] t]
      fun r ↦ ∫ x, slope (q x) t r := by
    filter_upwards [hs] with r hr
    simp only [slope_def_field]
    rw [← integral_sub (hq r hr) (hq t ht), ← integral_div]
  refine Tendsto.congr' heq.symm (tendsto_integral_filter_of_dominated_convergence K ?_ ?_ hK ?_)
  · filter_upwards [hs] with r hr
    simp only [slope_def_field]
    exact (((hq r hr).sub (hq t ht)).div_const (r-t)).aestronglyMeasurable
  · filter_upwards [hs] with r hr
    refine .of_forall fun x ↦ ?_
    have hb := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ hqd x s hs) (fun s hs ↦ by simpa using hbound x s hs) ht hr
    rw [slope_def_field,norm_div]
    by_cases h : r = t
    · simp [h,hK0]
    · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).2 hb
  · exact .of_forall fun x ↦ hasDerivWithinAt_iff_tendsto_slope.mp (hqd x t ht)

end GPFilament.Moving
