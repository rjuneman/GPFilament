/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Superposition operators on spaces of continuous functions

For a smooth map `g` on an open set `O` and a compact space `K`, the map `u ↦ g ∘ u` is smooth from the continuous functions
`K → O` to the continuous functions `K → F`. Part of node S5 of `BLUEPRINT.md`.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff Uniformity

noncomputable section

namespace GPFilament

universe u

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The pointwise application of a continuous family of linear maps, as a linear map of continuous functions. -/
def pointwiseApply (K : Type*) [TopologicalSpace K] [CompactSpace K] (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : C(K, E →L[ℝ] F)) (w : C(K, E)) ↦ (⟨fun x ↦ A x (w x), by fun_prop⟩ : C(K, F)))
      (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp))
    1 fun (A : C(K, E →L[ℝ] F)) (w : C(K, E)) ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg w))).mpr fun x ↦ ?_
      exact ((A x).le_opNorm (w x)).trans
        (mul_le_mul (A.norm_coe_le_norm x) (w.norm_coe_le_norm x) (norm_nonneg (w x)) (norm_nonneg A))

@[simp] theorem pointwiseApply_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (A : C(K, E →L[ℝ] F)) (w : C(K, E)) (x : K) : pointwiseApply K E F A w x = A x (w x) := rfl

/-- The continuous functions with values in an open set form an open set. -/
theorem isOpen_forall_mem {E : Type*} [NormedAddCommGroup E] {O : Set E} (hO : IsOpen O) :
    IsOpen {u : C(K, E) | ∀ x, u x ∈ O} := by
  have h := ContinuousMap.isOpen_setOfPred_mapsTo (X := K) isCompact_univ hO
  simpa only [MapsTo, mem_univ, forall_true_left] using h

/-- Near a compact subset of the open set `O`, the first-order remainder of `g` is uniformly small. -/
private theorem uniform_remainder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {O s : Set E} (hO : IsOpen O) {g : E → F} (hg : DifferentiableOn ℝ g O) (hg' : ContinuousOn (fderiv ℝ g) O)
    (hs : IsCompact s) (hsO : s ⊆ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y, ‖y - x‖ < δ → ‖g y - g x - fderiv ℝ g x (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := hs.exists_thickening_subset_open hO hsO
  have h2 := hs.uniformContinuousAt_of_continuousAt (fderiv ℝ g) (fun a ha ↦ hg'.continuousAt (hO.mem_nhds (hsO ha)))
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_uniformity_dist.mp h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy ↦ ?_⟩
  have hball : ∀ z ∈ Metric.ball x (min δ₁ δ₂), z ∈ O ∧ ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ ε := fun z hz ↦ by
    refine ⟨h1 (Metric.mem_thickening_iff.mpr ⟨x, hx, (Metric.mem_ball.mp hz).trans_le (min_le_left _ _)⟩), ?_⟩
    have h := h2 (a := x) (b := z) (by rw [dist_comm]; exact (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)) hx
    rw [← dist_eq_norm, dist_comm]
    exact le_of_lt h
  exact (convex_ball x (min δ₁ δ₂)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz ↦ ((hg z (hball z hz).1).differentiableAt (hO.mem_nhds (hball z hz).1)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (hball z hz).2) (Metric.mem_ball_self (lt_min hδ₁ hδ₂)) (by rwa [Metric.mem_ball, dist_eq_norm])

open Classical in
/-- The superposition operator of `g`; it is `0` at functions with values outside `O`. -/
def superposition {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (O : Set E) (g : E → F) (u : C(K, E)) : C(K, F) :=
  if h : ContinuousOn g O ∧ ∀ x, u x ∈ O then ⟨fun x ↦ g (u x), h.1.comp_continuous u.continuous h.2⟩ else 0

omit [CompactSpace K] in
theorem superposition_apply {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {O : Set E} {g : E → F}
    (hg : ContinuousOn g O) {u : C(K, E)} (hu : ∀ x, u x ∈ O) (x : K) : superposition O g u x = g (u x) := by
  rw [superposition, dite_eq_left ⟨hg, hu⟩]
  rfl

/-- The derivative of a superposition operator is the pointwise derivative. -/
theorem hasFDerivAt_superposition {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} (hO : IsOpen O) {g : E → F} (hg : DifferentiableOn ℝ g O) (hg' : ContinuousOn (fderiv ℝ g) O)
    {u : C(K, E)} (hu : ∀ x, u x ∈ O) :
    HasFDerivAt (superposition O g) (pointwiseApply K E F (superposition O (fderiv ℝ g) u)) u := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := uniform_remainder hO hg hg' (isCompact_range u.continuous) (range_subset_iff.mpr hu) hε
  filter_upwards [(isOpen_forall_mem hO).mem_nhds hu, Metric.ball_mem_nhds u hδ] with v hv hvu
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  have hx : ‖v x - u x‖ ≤ ‖v - u‖ := (v - u).norm_coe_le_norm x
  have hvu' : ‖v - u‖ < δ := by rwa [← dist_eq_norm]
  have key := h (u x) (mem_range_self x) (v x) (hx.trans_lt hvu')
  simp only [sub_apply, pointwiseApply_apply, superposition_apply hg.continuousOn hv,
    superposition_apply hg.continuousOn hu, superposition_apply hg' hu]
  exact key.trans (mul_le_mul_of_nonneg_left hx hε.le)

/-- A superposition operator is as smooth as the function. -/
theorem contDiffOn_superposition_nat {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set E} (hO : IsOpen O) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F}, ContDiffOn ℝ ∞ g O →
      ContDiffOn ℝ n (superposition (K := K) O g) {u | ∀ x, u x ∈ O} := by
  have hU := isOpen_forall_mem (K := K) hO
  induction n with
  | zero =>
    intro F _ _ g hg
    have hd := hg.differentiableOn (by simp)
    have hd' := hg.continuousOn_fderiv_of_isOpen hO (by simp)
    exact contDiffOn_zero.mpr fun u hu ↦ (hasFDerivAt_superposition hO hd hd' hu).continuousAt.continuousWithinAt
  | succ n ih =>
    intro F _ _ g hg
    have hd := hg.differentiableOn (by simp)
    have hg' : ContDiffOn ℝ ∞ (fderiv ℝ g) O := hg.fderiv_of_isOpen hO (by simp)
    have h (u : C(K, E)) (hu : u ∈ {u : C(K, E) | ∀ x, u x ∈ O}) := hasFDerivAt_superposition hO hd hg'.continuousOn hu
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = n + 1 by norm_cast, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun u hu ↦ (h u hu).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hs := (pointwiseApply K E F).contDiff.comp_contDiffOn (n := n) (ih hg')
    exact hs.congr fun u hu ↦ (h u hu).fderiv

/-- **Smoothness of superposition.** If `G u = g ∘ u` for all `u` with values in the open set `O`, then `G` is smooth there. -/
theorem contDiffOn_superposition {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} (hO : IsOpen O) {g : E → F} (hg : ContDiffOn ℝ ∞ g O) {G : C(K, E) → C(K, F)}
    (hG : ∀ u : C(K, E), (∀ x, u x ∈ O) → ∀ x, G u x = g (u x)) : ContDiffOn ℝ ∞ G {u | ∀ x, u x ∈ O} := by
  refine (contDiffOn_infty.mpr fun n ↦ contDiffOn_superposition_nat hO n hg).congr fun u hu ↦ ?_
  ext x
  rw [hG u hu x, superposition_apply hg.continuousOn hu]

end GPFilament

end
