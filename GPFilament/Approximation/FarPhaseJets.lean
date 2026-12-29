/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseRegular
public import GPFilament.Phase.Quantitative

@[expose] public noncomputable section

open Set Metric Function MeasureTheory Filter
open scoped ContDiff

namespace GPFilament.FarPhase

open PhaseKernel

variable {H E F G : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Joint derivative bounds with a point-dependent right-hand side. -/
structure Bounds (n : ℕ) (S : Set H) (f : H → E) (B : H → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f S
  bound : ∀ i ≤ n, ∀ x ∈ S, ‖iteratedFDerivWithin ℝ i f S x‖ ≤ B x

namespace Bounds

variable {n : ℕ} {S : Set H} {f : H → E} {g : H → F} {B C : H → ℝ}

theorem ofJetBound {A : ℝ} (h : JetBound n S f A) : Bounds n S f (fun _ ↦ A) :=
  ⟨h.smooth,h.bound⟩

theorem mono (h : Bounds n S f B) (hBC : ∀ x ∈ S, B x ≤ C x) : Bounds n S f C :=
  ⟨h.smooth,fun i hi x hx ↦ (h.bound i hi x hx).trans (hBC x hx)⟩

theorem congr (h : Bounds n S f B) {g : H → E} (he : EqOn g f S) : Bounds n S g B :=
  ⟨h.smooth.congr he,fun i hi x hx ↦ by
    rw [he.iteratedFDerivWithin i hx]
    exact h.bound i hi x hx⟩

theorem add (h : Bounds n S f B) {g : H → E} (hg : Bounds n S g C) (hS : UniqueDiffOn ℝ S) :
    Bounds n S (fun x ↦ f x+g x) (fun x ↦ B x+C x) := by
  refine ⟨h.smooth.add hg.smooth,fun i hi x hx ↦ ?_⟩
  have H := iteratedFDerivWithin_add_apply ((h.smooth x hx).of_le (by simp : (i:ℕ∞ω) ≤ ∞))
    ((hg.smooth x hx).of_le (by simp : (i:ℕ∞ω) ≤ ∞)) hS hx
  change ‖iteratedFDerivWithin ℝ i (f+g) S x‖ ≤ _
  rw [H]
  exact (norm_add_le _ _).trans (add_le_add (h.bound i hi x hx) (hg.bound i hi x hx))

theorem clm (h : Bounds n S f B) (L : E →L[ℝ] F) (hS : UniqueDiffOn ℝ S) :
    Bounds n S (L ∘ f) (fun x ↦ ‖L‖*B x) :=
  ⟨L.contDiff.comp_contDiffOn h.smooth,fun i hi x hx ↦
    (L.norm_iteratedFDerivWithin_comp_left (h.smooth x hx) hS hx (by simp : (i:ℕ∞ω) ≤ ∞)).trans
      (mul_le_mul_of_nonneg_left (h.bound i hi x hx) (norm_nonneg _))⟩

theorem bilinear (L : E →L[ℝ] F →L[ℝ] G) (h : Bounds n S f B) (hg : Bounds n S g C)
    (hS : UniqueDiffOn ℝ S) :
    Bounds n S (fun x ↦ L (f x) (g x)) (fun x ↦ ‖L‖*(2:ℝ)^n*B x*C x) := by
  refine ⟨(L.contDiff.comp_contDiffOn h.smooth).clm_apply hg.smooth,fun i hi x hx ↦ ?_⟩
  have hB := (norm_nonneg _).trans (h.bound 0 (Nat.zero_le _) x hx)
  have hC := (norm_nonneg _).trans (hg.bound 0 (Nat.zero_le _) x hx)
  apply (bilinear_iterated_bound L hS hx (h.smooth.of_le (by simp)) (hg.smooth.of_le (by simp))
    hB hC (fun j hj ↦ h.bound j (hj.trans hi) x hx) (fun j hj ↦ hg.bound j (hj.trans hi) x hx)).trans
  have hp : (2:ℝ)^i ≤ 2^n := pow_le_pow_right₀ (by norm_num) hi
  gcongr

theorem of_le_order {k : ℕ} (h : Bounds n S f B) (hk : k ≤ n) : Bounds k S f B :=
  ⟨h.smooth,fun i hi x hx ↦ h.bound i (hi.trans hk) x hx⟩

theorem affine {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J] {V : Set J}
    (h : Bounds n S f B) (A : J →ᴬ[ℝ] H) (hS : UniqueDiffOn ℝ S) (hV : UniqueDiffOn ℝ V)
    (hm : MapsTo A V S) (hA : ‖A.contLinear‖ ≤ 1) :
    Bounds n V (f ∘ A) (B ∘ A) := by
  refine ⟨h.smooth.comp A.contDiff.contDiffOn hm,fun i hi x hx ↦ ?_⟩
  apply (affine_iterated_bound A hS hV hm hx (h.smooth.of_le (by simp))).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hA)).trans
    (h.bound i hi _ (hm hx))

theorem integrate {U : Set H} (hS : Convex ℝ S) (hU : IsOpen U) (hu : UniqueDiffOn ℝ (S ∩ U))
    {a b : ℝ} (hab : a < b) {F : H → ℝ → E}
    (hF : ContDiffOn ℝ ∞ (uncurry F) ((S ∩ U) ×ˢ Icc a b))
    (h : ∀ t ∈ Icc a b, Bounds n (S ∩ U) (F · t) B) :
    Bounds n (S ∩ U) (fun x ↦ ∫ t in a..b, F x t) (fun x ↦ (b-a)*B x) := by
  refine ⟨interval_integral_contDiffOn hS hU hu hab hF,fun i hi x hx ↦ ?_⟩
  rw [interval_integral_iterated hS hU hu hab (hF.of_le (by simp : (i:ℕ∞ω) ≤ ∞)) hx]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (fun t ht ↦ (h t (by simpa only [uIcc_of_le hab.le] using uIoc_subset_uIcc ht)).bound i hi x hx)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab.le),mul_comm (B x)] using H

end Bounds

end GPFilament.FarPhase
