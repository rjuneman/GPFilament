/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FamilyPath
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Joint jet estimates on a slab with an extra real parameter -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.SeedCurve
open PhaseKernel

variable {E Q P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem familyBound_mono {V : Set P} {f : ℝ → P → E} {n m : ℕ} {B C : ℝ}
    (h : IsBoundedFamily m (fun _ ↦ B) V f) (hn : n ≤ m) (hBC : B ≤ C) :
    IsBoundedFamily n (fun _ ↦ C) V f :=
  ⟨h.smooth, fun j hj x hx ↦ (h.bound j (hj.trans hn) x hx).trans hBC⟩

theorem familyBound_congr {V : Set P} {f g : ℝ → P → E} {n : ℕ} {B : ℝ}
    (h : IsBoundedFamily n (fun _ ↦ B) V f)
    (he : ∀ s p, p ∈ V → g s p = f s p) : IsBoundedFamily n (fun _ ↦ B) V g := by
  have he' : EqOn (uncurry g) (uncurry f) (univ ×ˢ V) := fun x hx ↦ he x.1 x.2 hx.2
  exact ⟨h.smooth.congr he', fun j hj x hx ↦ by
    rw [he'.iteratedFDerivWithin j hx]; exact h.bound j hj x hx⟩

theorem familyBound_jet {V : Set P} {f : ℝ → P → E} {n : ℕ} {B : ℝ}
    (h : IsBoundedFamily n (fun _ ↦ B) V f) (hB : 0 ≤ B) :
    JetBound n (univ ×ˢ V) (uncurry f) B :=
  ⟨hB,h.smooth,h.bound⟩

theorem familyBound_nonnegative {V : Set P} {f : ℝ → P → E} {n : ℕ} {B : ℝ}
    (h : IsBoundedFamily n (fun _ ↦ B) V f) :
    IsBoundedFamily n (fun _ ↦ max 0 B) V f :=
  familyBound_mono h le_rfl (le_max_right _ _)

theorem familyBound_zero (V : Set P) (n : ℕ) :
    IsBoundedFamily n (fun _ ↦ 0) V (0 : ℝ → P → E) := by
  have h := JetBound.const (N := n) (S := (univ : Set ℝ) ×ˢ V) (0 : E)
  rw [norm_zero] at h
  exact ⟨h.smooth,h.bound⟩

theorem familyBound_add {V : Set P} {f g : ℝ → P → E} {n : ℕ} {B C : ℝ}
    (hV : UniqueDiffOn ℝ V) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : IsBoundedFamily n (fun _ ↦ B) V f) (hg : IsBoundedFamily n (fun _ ↦ C) V g) :
    IsBoundedFamily n (fun _ ↦ B+C) V (f+g) :=
  let h := (familyBound_jet hf hB).add (familyBound_jet hg hC) (uniqueDiffOn_univ.prod hV)
  ⟨h.smooth,h.bound⟩

theorem jet_smul_const {V : Set Q} {f : Q → E} {n : ℕ} {B : ℝ} (a : ℝ)
    (hV : UniqueDiffOn ℝ V) (hf : JetBound n V f B) :
    JetBound n V (fun x ↦ a • f x) (|a| * B) := by
  let A : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hA : ‖A‖ ≤ |a| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
    intro x
    change ‖a • x‖ ≤ |a| * ‖x‖
    rw [norm_smul,Real.norm_eq_abs]
  exact (hf.clm A hV).mono (mul_le_mul_of_nonneg_right hA hf.nonneg)

/-- Adjoin a real coordinate on which the original function does not depend. -/
theorem jet_extend_general {V : Set Q} {W : Set P} {f : Q → E} {n : ℕ} {B : ℝ}
    (hV : UniqueDiffOn ℝ V) (hW : UniqueDiffOn ℝ W) (hf : JetBound n V f B) :
    JetBound n (V ×ˢ W) (fun x : Q × P ↦ f x.1) B :=
  hf.affine (fst ℝ Q P).toContinuousAffineMap hV (hV.prod hW) (fun _ hx ↦ hx.1)
    (ContinuousLinearMap.norm_fst_le ℝ Q P)

def scaleInterval : Set ℝ := Ioo (-1) 2

theorem scaleInterval_open : IsOpen scaleInterval := isOpen_Ioo

theorem scaleInterval_convex : Convex ℝ scaleInterval := convex_Ioo _ _

theorem unit_subset_scaleInterval : Icc (0 : ℝ) 1 ⊆ scaleInterval :=
  fun _ h ↦ ⟨by linarith [h.1],by linarith [h.2]⟩

/-- A scaled family loses no differentiability in its original variables. -/
theorem jet_scale {V : Set Q} {f : Q → E} {n : ℕ} {B : ℝ}
    (hV : UniqueDiffOn ℝ V) (hf : JetBound n V f B) :
    JetBound n (V ×ˢ scaleInterval) (fun x : Q × ℝ ↦ x.2 • f x.1) (2 * (2:ℝ)^n * B) := by
  have hu := hV.prod scaleInterval_open.uniqueDiffOn
  have hτ : JetBound n (V ×ˢ scaleInterval) (snd ℝ Q ℝ) 2 :=
    JetBound.linear _ hu ((ContinuousLinearMap.norm_snd_le ℝ Q ℝ).trans (by norm_num))
      (fun x hx ↦ by
        have h : -1 < x.2 ∧ x.2 < 2 := hx.2
        change ‖x.2‖ ≤ 2
        rw [Real.norm_eq_abs,abs_le]
        constructor <;> linarith [h.1,h.2])
  let A : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖a • x‖ ≤ (1 * ‖a‖) * ‖x‖
    rw [norm_smul,one_mul]
  refine (hτ.bilinear A (jet_extend_general hV scaleInterval_open.uniqueDiffOn hf) hu).mono ?_
  have hB := hf.nonneg
  calc
    _ ≤ 1 * (2:ℝ)^n * 2 * B := by gcongr
    _ = _ := by ring

/-- Difference of slices, estimated through one further joint derivative. -/
theorem jet_slice_difference {V : Set Q} {f : Q × ℝ → E} {n : ℕ} {B a : ℝ}
    (hV : UniqueDiffOn ℝ V) (hVconv : Convex ℝ V) (ha : a ∈ Icc (0 : ℝ) 1)
    (hf : JetBound (n+1) (V ×ˢ scaleInterval) f B) :
    JetBound n V (fun x ↦ f (x,a) - f (x,0)) (B*a) := by
  let S := V ×ˢ scaleInterval
  have hS : UniqueDiffOn ℝ S := hV.prod scaleInterval_open.uniqueDiffOn
  have ha' := unit_subset_scaleInterval ha
  have h0 := unit_subset_scaleInterval (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  let A (b : ℝ) : Q →ᴬ[ℝ] Q × ℝ := freezeRight b
  have hA {b : ℝ} (hb : b ∈ scaleInterval) : MapsTo (A b) V S := fun x hx ↦ ⟨hx,hb⟩
  have hs {b : ℝ} (hb : b ∈ scaleInterval) : ContDiffOn ℝ ∞ (f ∘ A b) V :=
    hf.smooth.comp (A b).contDiff.contDiffOn (hA hb)
  refine ⟨mul_nonneg hf.nonneg ha.1, (hs ha').sub (hs h0), ?_⟩
  intro j hj x hx
  let H := iteratedFDerivWithin ℝ j f S
  have hd := iterated_smooth hS hf.smooth j
  have hL : ‖H (x,a) - H (x,0)‖ ≤ B * ‖(x,a) - (x,0)‖ := by
    refine (hVconv.prod scaleInterval_convex).norm_image_sub_le_of_norm_fderivWithin_le
      (hd.differentiableOn (by simp)) (fun y hy ↦ ?_) ⟨hx,h0⟩ ⟨hx,ha'⟩
    rw [norm_fderivWithin_iteratedFDerivWithin]
    exact hf.bound (j+1) (by omega) y hy
  have hsub : ‖(x,a) - (x,0)‖ = a := by
    have h := ha.1
    simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg h,h]
  rw [hsub] at hL
  let I : Q →L[ℝ] Q × ℝ := (A 0).contLinear
  have hI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖(v, (0 : ℝ))‖ ≤ 1 * ‖v‖
    simp
  change ‖iteratedFDerivWithin ℝ j (fun x ↦ (f ∘ A a) x - (f ∘ A 0) x) V x‖ ≤ _
  rw [fun_iteratedFDerivWithin_sub_apply ((hs ha').of_le (by simp) x hx)
    ((hs h0).of_le (by simp) x hx) hV hx,
    affine_iterated (A a) hS hV (hA ha') hx (hf.smooth.of_le (by simp)),
    affine_iterated (A 0) hS hV (hA h0) hx (hf.smooth.of_le (by simp))]
  change ‖(H (x,a)).compContinuousLinearMap (fun _ ↦ I) -
    (H (x,0)).compContinuousLinearMap (fun _ ↦ I)‖ ≤ _
  rw [show (H (x,a)).compContinuousLinearMap (fun _ ↦ I) -
      (H (x,0)).compContinuousLinearMap (fun _ ↦ I) =
      (H (x,a) - H (x,0)).compContinuousLinearMap (fun _ ↦ I) from by ext; rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hI)).trans hL

end GPFilament.SeedCurve
