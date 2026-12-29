/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PhaseFormSpatial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Localizing the fluxes by a cutoff -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff Topology

namespace GPFilament.PhaseForm

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

/-- Bounds for a coefficient and its first derivatives at all points of a set. -/
structure Coefficient (S : Set ℝ³) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ³ → E) : Prop where
  diff (x) : x ∈ S → DifferentiableAt ℝ f x
  bound : ∃ B ≥ 0, ∀ x ∈ S, ‖f x‖ ≤ B ∧ ∀ i, ‖dx i f x‖ ≤ B

namespace Coefficient

variable {S : Set ℝ³} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem congr {f g : ℝ³ → E} (hf : Coefficient S f) (hg : ∀ x ∈ S, f =ᶠ[𝓝 x] g) : Coefficient S g := by
  obtain ⟨B,hB,hbf⟩ := hf.bound
  refine ⟨fun x hx ↦ (hf.diff x hx).congr_of_eventuallyEq (hg x hx).symm,B,hB,fun x hx ↦ ?_⟩
  rw [← (hg x hx).eq_of_nhds]
  refine ⟨(hbf x hx).1,fun i ↦ ?_⟩
  unfold dx
  rw [← (hg x hx).fderiv_eq]
  exact (hbf x hx).2 i

theorem const (a : E) : Coefficient S (fun _ ↦ a) := by
  refine ⟨fun _ _ ↦ differentiableAt_const _,‖a‖,norm_nonneg _,fun x hx ↦ ⟨le_rfl,fun i ↦ ?_⟩⟩
  simp [dx]

theorem add {f g : ℝ³ → E} (hf : Coefficient S f) (hg : Coefficient S g) :
    Coefficient S (fun x ↦ f x + g x) := by
  obtain ⟨B,hB,hbf⟩ := hf.bound
  obtain ⟨C,hC,hcg⟩ := hg.bound
  refine ⟨fun x hx ↦ (hf.diff x hx).add (hg.diff x hx),B+C,add_nonneg hB hC,fun x hx ↦
    ⟨(norm_add_le _ _).trans (add_le_add (hbf x hx).1 (hcg x hx).1),fun i ↦ ?_⟩⟩
  unfold dx
  rw [fderiv_fun_add (hf.diff x hx) (hg.diff x hx)]
  change ‖dx i f x + dx i g x‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add ((hbf x hx).2 i) ((hcg x hx).2 i))

theorem neg {f : ℝ³ → E} (hf : Coefficient S f) : Coefficient S (fun x ↦ -f x) := by
  obtain ⟨B,hB,hbf⟩ := hf.bound
  refine ⟨fun x hx ↦ (hf.diff x hx).neg,B,hB, fun x hx ↦ ⟨by simpa using (hbf x hx).1,fun i ↦ ?_⟩⟩
  unfold dx
  rw [fderiv_fun_neg]
  change ‖-dx i f x‖ ≤ _
  rw [norm_neg]
  exact (hbf x hx).2 i

theorem sub {f g : ℝ³ → E} (hf : Coefficient S f) (hg : Coefficient S g) :
    Coefficient S (fun x ↦ f x - g x) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ³ → E} (hf : ∀ i ∈ s, Coefficient S (f i)) :
    Coefficient S (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using const (S := S) (0 : E)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

theorem map (L : E →L[ℝ] F) {f : ℝ³ → E} (hf : Coefficient S f) : Coefficient S (fun x ↦ L (f x)) := by
  obtain ⟨B,hB,hbf⟩ := hf.bound
  refine ⟨fun x hx ↦ L.differentiableAt.comp x (hf.diff x hx),‖L‖*B,by positivity,fun x hx ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbf x hx).1 (norm_nonneg _))
  · have h := congrArg (fun A : ℝ³ →L[ℝ] F ↦ A (e i))
      (L.hasFDerivAt.comp x (hf.diff x hx).hasFDerivAt).fderiv
    change dx i (fun x ↦ L (f x)) x = L (dx i f x) at h
    rw [h]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hbf x hx).2 i) (norm_nonneg _))

theorem mul {K : Type*} [NormedRing K] [NormedAlgebra ℝ K] {f g : ℝ³ → K}
    (hf : Coefficient S f) (hg : Coefficient S g) : Coefficient S (fun x ↦ f x * g x) := by
  obtain ⟨B,hB,hbf⟩ := hf.bound
  obtain ⟨C,hC,hcg⟩ := hg.bound
  have hBC : 0 ≤ B*C := mul_nonneg hB hC
  refine ⟨fun x hx ↦ (hf.diff x hx).mul (hg.diff x hx),2*(B*C),by positivity,fun x hx ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · exact ((norm_mul_le _ _).trans (mul_le_mul (hbf x hx).1 (hcg x hx).1 (norm_nonneg _) hB)).trans (by linarith)
  · rw [dx_mul_at (hf.diff x hx) (hg.diff x hx)]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul (hbf x hx).1 ((hcg x hx).2 i) (norm_nonneg _) hB))
      ((norm_mul_le _ _).trans (mul_le_mul ((hbf x hx).2 i) (hcg x hx).1 (norm_nonneg _) hB)))).trans_eq (by ring)

theorem inv {g : ℝ³ → ℂ} (hg : Coefficient S g) {m : ℝ} (hm : 0 < m) (hmin : ∀ x ∈ S, m ≤ ‖g x‖) :
    Coefficient S (fun x ↦ (g x)⁻¹) := by
  obtain ⟨B,hB,hbg⟩ := hg.bound
  have hn x hx : g x ≠ 0 := norm_ne_zero_iff.mp (hm.trans_le (hmin x hx)).ne'
  have he x (hx : x ∈ S) : ‖(g x)⁻¹‖ ≤ m⁻¹ := by rw [norm_inv]; exact inv_anti₀ hm (hmin x hx)
  refine ⟨fun x hx ↦ (differentiableAt_inv (𝕜 := ℝ) (hn x hx)).comp x (hg.diff x hx),
    m⁻¹ + B*m⁻¹*m⁻¹,by positivity,fun x hx ↦ ⟨(he x hx).trans (le_add_of_nonneg_right (by positivity)),fun i ↦ ?_⟩⟩
  have hd := direction_div (f := fun _ ↦ (1 : ℂ)) (differentiableAt_const _) (hg.diff x hx) (hn x hx) (e i)
  have hdx : dx i (fun x ↦ (g x)⁻¹) x = -(dx i g x / g x^2) := by
    change fderiv ℝ (fun x ↦ (g x)⁻¹) x (e i) = _
    rw [show (fun x ↦ (g x)⁻¹) = fun x ↦ 1 / g x by simp]
    rw [hd]
    simp [dx,div_eq_mul_inv,pow_two]
    ring
  rw [hdx,norm_neg,norm_div,norm_pow,div_eq_mul_inv,← inv_pow,pow_two,← norm_inv]
  exact (mul_le_mul ((hbg x hx).2 i) (mul_le_mul (he x hx) (he x hx) (norm_nonneg _) (by positivity))
    (by positivity) hB).trans (by nlinarith [inv_nonneg.mpr hm.le])

end Coefficient

theorem coefficient_of_bounded {S : Set ℝ³} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hd : ∀ x ∈ S, DifferentiableAt ℝ f x) (h0 : Bounded f)
    (h1 : ∀ i, Bounded (dx i f)) : Coefficient S f := by
  obtain ⟨M,hM⟩ := h0.2
  choose N hN using fun i ↦ (h1 i).2
  let B := |M| + ∑ i, |N i|
  refine ⟨hd,B,by dsimp [B]; positivity,fun x _ ↦ ⟨(hM x).trans ?_,fun i ↦ (hN i x).trans ?_⟩⟩
  · exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  · exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i ↦ |N i|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg _)))

theorem slab_coefficient {S : Set ℝ³} {T t : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : IsSlabBounded T f) (ht : t ∈ Icc 0 T) : Coefficient S (f · t) :=
  coefficient_of_bounded (fun x _ ↦ (smooth_at_time hf.1 ht).differentiable (by simp) x)
    (bounded_slice hf ht) (fun i ↦ partial_bounded_slice hT hf i ht)

theorem space_coefficient {S : Set ℝ³} {T t : ℝ} (hT : 0 < T) {f : ℝ³ → ℝ → ℂ}
    (hf : IsSlabBounded T f) (ht : t ∈ Icc 0 T) (i : Fin 3) : Coefficient S (dx i (f · t)) := by
  rw [← space_eq hT hf.1 i ht]
  exact slab_coefficient hT (dir_bounded hT hf (e i,0)) ht

theorem cutoff_coefficient {S : Set ℝ³} {a : ℝ³ → ℝ} (ha : IsBoundedSmooth a) : Coefficient S a := by
  obtain ⟨M,hM⟩ := ha.2 0
  obtain ⟨N,hN⟩ := ha.2 1
  refine ⟨fun x _ ↦ ha.1.differentiable (by simp) x, |M|+|N|,by positivity,fun x _ ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · exact ((norm_iteratedFDeriv_zero (f := a)).symm.le.trans (hM x)).trans (by linarith [le_abs_self M,abs_nonneg N])
  · have he := (fderiv ℝ a x).le_opNorm (e i)
    have he₁ : ‖e i‖ = 1 := by simp [EuclideanSpace.single,PiLp.norm_single]
    rw [he₁,mul_one,← norm_iteratedFDeriv_one] at he
    exact (he.trans (hN x)).trans (by linarith [le_abs_self N,abs_nonneg M])

end GPFilament.PhaseForm
