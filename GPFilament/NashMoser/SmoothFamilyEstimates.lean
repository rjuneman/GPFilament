/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.NashMoser.Smooth
public import GPFilament.NashMoser.Jets
import Mathlib.Analysis.Asymptotics.Arith

/-! # Uniform first derivatives in a seminorm -/

@[expose] public section

open Set Filter Asymptotics
open scoped Topology BigOperators

namespace GPFilament.NashMoser.SmoothFamily

variable {P X : Type*} [NormedAddCommGroup P] [AddCommGroup X] [Module ℝ X]
variable {I : Type*}

/-- The first derivative estimate uniform over a set of auxiliary arguments. -/
structure UniformDeriv (p : Seminorm ℝ X) (a : P) (f : P → I → X) (df : P → I → X) : Prop where
  value : ∃ B ≥ 0, ∀ v, p (f a v) ≤ B
  deriv : (fun q : P × I ↦ p (df q.1 q.2)) =O[⊤] (fun q ↦ ‖q.1‖)
  error : (fun q : P × I ↦ p (f (a + q.1) q.2 - f a q.2 - df q.1 q.2)) =o[𝓝 0 ×ˢ ⊤]
    (fun q ↦ ‖q.1‖)

theorem eventually_uniform_iff {p : P → I → Prop} :
    (∀ᶠ q : P × I in 𝓝 0 ×ˢ ⊤, p q.1 q.2) ↔ ∀ᶠ h in 𝓝 0, ∀ v, p h v := by
  constructor
  · intro h
    rcases eventually_prod_iff.mp h with ⟨s,hs,t,ht,hst⟩
    exact hs.mono fun _ hh _ ↦ hst hh (eventually_top.mp ht _)
  · intro h
    exact tendsto_fst.eventually h |>.mono fun q hq ↦ hq q.2

theorem UniformDeriv.sub_isBigO {p : Seminorm ℝ X} {a : P}
    {f df : P → I → X} (h : UniformDeriv p a f df) :
    (fun q : P × I ↦ p (f (a + q.1) q.2 - f a q.2)) =O[𝓝 0 ×ˢ ⊤] (fun q ↦ ‖q.1‖) := by
  simpa only [sub_add_cancel] using seminorm_isBigO_add h.error.isBigO (h.deriv.mono le_top)

theorem norm_fst_isLittleO_one : (fun q : P × I ↦ ‖q.1‖) =o[𝓝 0 ×ˢ ⊤] fun _ ↦ (1 : ℝ) :=
  norm_isLittleO_one.comp_tendsto tendsto_fst

theorem UniformDeriv.base_isBigO {p : Seminorm ℝ X} {a : P}
    {f df : P → I → X} (h : UniformDeriv p a f df) :
    (fun q : P × I ↦ p (f a q.2)) =O[𝓝 0 ×ˢ ⊤] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨B,_,hB⟩ := h.value
  refine IsBigO.of_bound B (Eventually.of_forall fun q ↦ ?_)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg p _), norm_one, mul_one] using hB q.2

theorem UniformDeriv.near_isBigO {p : Seminorm ℝ X} {a : P}
    {f df : P → I → X} (h : UniformDeriv p a f df) :
    (fun q : P × I ↦ p (f (a + q.1) q.2)) =O[𝓝 0 ×ˢ ⊤] (fun _ ↦ (1 : ℝ)) := by
  simpa only [sub_add_cancel] using seminorm_isBigO_add
    (h.sub_isBigO.trans norm_fst_isLittleO_one.isBigO) h.base_isBigO

theorem UniformDeriv.sub {p : Seminorm ℝ X} {a : P} {f df g dg : P → I → X}
    (hf : UniformDeriv p a f df) (hg : UniformDeriv p a g dg) :
    UniformDeriv p a (fun b v ↦ f b v - g b v) (fun h v ↦ df h v - dg h v) := by
  obtain ⟨B,hB,hf₀⟩ := hf.value
  obtain ⟨D,hD,hg₀⟩ := hg.value
  refine ⟨⟨B+D,add_nonneg hB hD,fun v ↦
    (map_sub_le_add p _ _).trans (add_le_add (hf₀ v) (hg₀ v))⟩,seminorm_isBigO_sub hf.deriv hg.deriv,?_⟩
  have he (h : P) (v : I) :
      (f (a+h) v-g (a+h) v)-(f a v-g a v)-(df h v-dg h v) =
        (f (a+h) v-f a v-df h v)-(g (a+h) v-g a v-dg h v) := by abel
  simpa only [he] using seminorm_isLittleO_sub hf.error hg.error

theorem UniformDeriv.add {p : Seminorm ℝ X} {a : P} {f df g dg : P → I → X}
    (hf : UniformDeriv p a f df) (hg : UniformDeriv p a g dg) :
    UniformDeriv p a (fun b v ↦ f b v + g b v) (fun h v ↦ df h v + dg h v) := by
  obtain ⟨B,hB,hf₀⟩ := hf.value
  obtain ⟨D,hD,hg₀⟩ := hg.value
  refine ⟨⟨B+D,add_nonneg hB hD,fun v ↦
    (map_add_le_add p _ _).trans (add_le_add (hf₀ v) (hg₀ v))⟩,seminorm_isBigO_add hf.deriv hg.deriv,?_⟩
  have he (h : P) (v : I) :
      (f (a+h) v+g (a+h) v)-(f a v+g a v)-(df h v+dg h v) =
        (f (a+h) v-f a v-df h v)+(g (a+h) v-g a v-dg h v) := by abel
  simpa only [he] using seminorm_isLittleO_add hf.error hg.error

theorem UniformDeriv.sum {ι : Type*} {p : Seminorm ℝ X} {a : P} {f df : ι → P → I → X}
    (s : Finset ι) (h : ∀ i ∈ s, UniformDeriv p a (f i) (df i)) :
    UniformDeriv p a (fun b v ↦ ∑ i ∈ s, f i b v) (fun u v ↦ ∑ i ∈ s, df i u v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨⟨0,le_rfl,by simp⟩, by simpa only [map_zero] using isBigO_zero _ _, by simp⟩
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem UniformDeriv.constArgs {p : Seminorm ℝ X} {a : P} {f df : P → X}
    (hf : HasGradeDeriv p f df a) : UniformDeriv p a (fun b (_ : I) ↦ f b) (fun h _ ↦ df h) := by
  exact ⟨⟨p (f a),apply_nonneg _ _,fun _ ↦ le_rfl⟩,
    hf.bound.comp_tendsto (show Tendsto (Prod.fst : P × I → P) ⊤ ⊤ from tendsto_top),
    hf.error.comp_tendsto tendsto_fst⟩

theorem UniformDeriv.point {p : Seminorm ℝ X} {a : P} {f df : P → I → X}
    (hf : UniformDeriv p a f df) (v : I) :
    HasGradeDeriv p (fun b ↦ f b v) (fun h ↦ df h v) a := by
  have ht : Tendsto (fun h : P ↦ (h,v)) (𝓝 0) (𝓝 0 ×ˢ ⊤) :=
    tendsto_id.prodMk tendsto_top
  exact ⟨hf.deriv.comp_tendsto (show Tendsto (fun h : P ↦ (h,v)) ⊤ ⊤ from tendsto_top),
    hf.error.comp_tendsto ht⟩

theorem gradeJet_uniform {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N : ℕ → Seminorm ℝ X} {V : Set P} {f : P → X} {J : JetSeq P X}
    (hJ : GradeJetOn N V f J) (hV : IsOpen V) {a : P} (ha : a ∈ V)
    {n j : ℕ} (u : I → Fin j → P) {R : ℝ} (hR : 0 ≤ R) (hu : ∀ v i, ‖u v i‖ ≤ R) :
    UniformDeriv (N n) a (fun b v ↦ J j b (u v)) (fun h v ↦ J (j+1) a (Fin.cons h (u v))) := by
  have hprod (v : I) : (∏ i, ‖u v i‖) ≤ R^j := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin j ↦ R)
      (fun i _ ↦ norm_nonneg (u v i)) (fun i _ ↦ hu v i)
    simpa using h
  obtain ⟨⟨B,hB,hJB⟩,he⟩ := hJ.2 n j a ha
  obtain ⟨D,hD,hJD⟩ := (hJ.2 n (j+1) a ha).1
  refine ⟨⟨B*R^j,by positivity,fun v ↦ (hJB _).trans (mul_le_mul_of_nonneg_left (hprod v) hB)⟩,?_,?_⟩
  · refine IsBigO.of_bound (D*R^j) (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _),Real.norm_of_nonneg (norm_nonneg _)]
    have h := hJD (Fin.cons q.1 (u q.2))
    rw [Fin.prod_univ_succ,Fin.cons_zero] at h
    simp only [Fin.cons_succ,← mul_assoc] at h
    exact (h.trans (mul_le_mul_of_nonneg_left (hprod q.2) (mul_nonneg hD (norm_nonneg q.1)))).trans_eq (by ring)
  · refine IsLittleO.of_bound fun c hc ↦
      (eventually_uniform_iff (p := fun h v ↦
        ‖(N n) (J j (a+h) (u v)-J j a (u v)-J (j+1) a (Fin.cons h (u v)))‖ ≤ c*‖‖h‖‖)).mpr ?_
    let c' := c/(1+R^j)
    have hc' : 0 < c' := by unfold c'; positivity
    obtain ⟨t,ht,htJ⟩ := he c' hc'
    have ht' : ∀ᶠ h : P in 𝓝 0, ‖h‖ < t := tendsto_norm_zero.eventually (eventually_lt_nhds ht)
    have haV : ∀ᶠ h : P in 𝓝 0, a+h ∈ V := by
      have h := (continuous_const_add a).tendsto (0 : P)
      rw [add_zero] at h
      exact h.eventually (hV.mem_nhds ha)
    filter_upwards [ht',haV] with h hh hha v
    rw [Real.norm_of_nonneg (apply_nonneg _ _), Real.norm_of_nonneg (norm_nonneg _)]
    refine (htJ h hh hha (u v)).trans ?_
    have hc'' : c'*R^j ≤ c := by
      unfold c'
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hc])
    calc
      _ ≤ (c'*‖h‖)*R^j := mul_le_mul_of_nonneg_left (hprod v) (mul_nonneg hc'.le (norm_nonneg _))
      _ = (c'*R^j)*‖h‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc'' (norm_nonneg _)

end GPFilament.NashMoser.SmoothFamily

end
