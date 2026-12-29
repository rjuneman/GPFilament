/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalGeometry

/-! # First-order estimates for the multiplication used in the normal discs -/

@[expose] public noncomputable section

open Set Function Filter MeasureTheory InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace GPFilament.Regional

open PhaseForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem direction_mul {f g : E → ℂ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y ↦ f y*g y) x v =
      f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  have hd := hf.hasFDerivAt.mul' hg.hasFDerivAt
  change HasFDerivAt (fun y ↦ f y*g y) _ x at hd
  rw [hd.fderiv]
  rfl

theorem scalar_quotient_error {f g : E → ℂ} {x : E} {δ a M : ℝ} (hδ : 0 ≤ δ)
    (ha : 0 < a) (hM : 0 ≤ M) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfg : ‖f x-g x‖ ≤ δ) (hd : ‖fderiv ℝ (fun y ↦ f y-g y) x‖ ≤ δ)
    (hmin : a ≤ ‖g x‖) (hgrad : ‖fderiv ℝ g x‖ ≤ M) :
    ‖f x/g x-1‖ ≤ a⁻¹*δ ∧
      ‖fderiv ℝ (fun y ↦ f y/g y) x‖ ≤ (a⁻¹+M*a⁻¹^2)*δ := by
  have hn := norm_ne_zero_iff.mp (ha.trans_le hmin).ne'
  have hi : ‖g x‖⁻¹ ≤ a⁻¹ := inv_anti₀ ha hmin
  have hv : ‖f x/g x-1‖ ≤ a⁻¹*δ := by
    rw [show f x/g x-1 = (f x-g x)/g x from by field_simp [hn]]
    rw [norm_div,div_eq_mul_inv]
    exact (mul_le_mul hfg hi (inv_nonneg.mpr (norm_nonneg _)) hδ).trans_eq (mul_comm _ _)
  refine ⟨hv,?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [direction_div hf hg hn]
  have he : fderiv ℝ f x v / g x - f x / g x * (fderiv ℝ g x v / g x) =
      (fderiv ℝ f x v - fderiv ℝ g x v) / g x - (f x/g x-1) * (fderiv ℝ g x v / g x) := by
    ring
  rw [he]
  have hb₁ : ‖fderiv ℝ f x v - fderiv ℝ g x v‖ ≤ δ*‖v‖ := by
    have H := (fderiv ℝ (fun y ↦ f y-g y) x).le_opNorm v
    rw [fderiv_fun_sub hf hg] at H hd
    exact H.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  have hb₂ := ((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hgrad (norm_nonneg _))
  calc
    _ ≤ ‖(fderiv ℝ f x v - fderiv ℝ g x v) / g x‖ +
      ‖(f x/g x-1) * (fderiv ℝ g x v / g x)‖ := norm_sub_le _ _
    _ ≤ δ*‖v‖*a⁻¹ + (a⁻¹*δ)*(M*‖v‖*a⁻¹) := by
      simp only [norm_mul, div_eq_mul_inv] at hv ⊢
      simp only [norm_inv] at hv ⊢
      gcongr
    _ = _ := by ring

theorem abs_norm_sq_diff {F : Type*} [NormedAddCommGroup F] (u v : F) :
    |‖u‖^2-‖v‖^2| ≤ ‖u-v‖*(‖u‖+‖v‖) := by
  rw [show ‖u‖^2-‖v‖^2 = (‖u‖-‖v‖)*(‖u‖+‖v‖) from by ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖u‖+‖v‖)]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)

theorem perturbed_norm_sq {F : Type*} [NormedAddCommGroup F] {u v : F} {δ D : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hD : 0 ≤ D) (hv : ‖v‖ ≤ D) (huv : ‖u-v‖ ≤ δ*D) :
    |‖u‖^2-‖v‖^2| ≤ 3*δ*D^2 := by
  have hu : ‖u‖ ≤ (1+δ)*D := by
    have H₁ : ‖u‖ ≤ ‖u-v‖+‖v‖ := by
      simpa only [sub_add_cancel] using norm_add_le (u-v) v
    linarith only [H₁,huv,hv]
  have hh : ‖u‖+‖v‖ ≤ 3*D := by linarith only [hu,hv,mul_le_mul_of_nonneg_right hδ₁ hD]
  exact ((abs_norm_sq_diff u v).trans (mul_le_mul huv hh (by positivity) (by positivity))).trans_eq (by ring)

theorem multiplier_jet_error {u m : E → ℂ} {x v : E} (hu : DifferentiableAt ℝ u x)
    (hm : DifferentiableAt ℝ m x) {δ : ℝ}
    (h₁ : ‖m x-1‖ ≤ δ) (h₂ : ‖fderiv ℝ m x v‖ ≤ δ) :
    ‖m x*u x-u x‖ ≤ δ*‖u x‖ ∧
      ‖fderiv ℝ (fun y ↦ m y*u y) x v-fderiv ℝ u x v‖ ≤ δ*(‖fderiv ℝ u x v‖+‖u x‖) := by
  constructor
  · rw [show m x*u x-u x = (m x-1)*u x by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  · rw [direction_mul hm hu,show
      m x*fderiv ℝ u x v+fderiv ℝ m x v*u x-fderiv ℝ u x v =
        (m x-1)*fderiv ℝ u x v+fderiv ℝ m x v*u x by ring]
    calc
      _ ≤ ‖(m x-1)*fderiv ℝ u x v‖ + ‖fderiv ℝ m x v*u x‖ := norm_add_le _ _
      _ ≤ δ*‖fderiv ℝ u x v‖ + δ*‖u x‖ := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
      _ = _ := by ring

theorem recover_multiplier_jet {u m : E → ℂ} {x v : E} (hu : DifferentiableAt ℝ u x)
    (hm : DifferentiableAt ℝ m x) {δ : ℝ} (hδ : δ ≤ 1/2)
    (h₁ : ‖m x-1‖ ≤ δ) (h₂ : ‖fderiv ℝ m x v‖ ≤ δ) :
    ‖u x‖ ≤ 2*‖m x*u x‖ ∧
      ‖fderiv ℝ (fun y ↦ m y*u y) x v-fderiv ℝ u x v‖ ≤
        4*δ*(‖fderiv ℝ (fun y ↦ m y*u y) x v‖+‖m x*u x‖) := by
  let U := ‖u x‖
  let Z := ‖m x*u x‖
  let A := fderiv ℝ u x v
  let B := fderiv ℝ (fun y ↦ m y*u y) x v
  have hn : (1/2:ℝ) ≤ ‖m x‖ := by
    have H := abs_norm_sub_norm_le (1:ℂ) (m x)
    rw [norm_sub_rev (1:ℂ) (m x),norm_one] at H
    linarith [(le_abs_self (1-‖m x‖)).trans H]
  have hUZ : U ≤ 2*Z := by
    change ‖u x‖ ≤ 2*‖m x*u x‖
    rw [norm_mul]
    have H := mul_le_mul_of_nonneg_right hn (norm_nonneg (u x))
    nlinarith only [H]
  refine ⟨hUZ,?_⟩
  have H := (multiplier_jet_error hu hm h₁ h₂).2
  change ‖B-A‖ ≤ δ*(‖A‖+U) at H
  have hA : ‖A‖ ≤ ‖B-A‖+‖B‖ := by simpa only [sub_add_cancel,norm_sub_rev A B] using norm_add_le (A-B) B
  have hδ₀ := (norm_nonneg _).trans h₁
  have hhalf : ‖B-A‖ ≤ 2*δ*(‖B‖+U) := by
    have H' := H.trans (mul_le_mul_of_nonneg_left (add_le_add hA (le_rfl (a := U))) hδ₀)
    nlinarith only [H',mul_le_mul_of_nonneg_right hδ (norm_nonneg (B-A))]
  change ‖B-A‖ ≤ 4*δ*(‖B‖+Z)
  calc
    _ ≤ 2*δ*(‖B‖+U) := hhalf
    _ ≤ 2*δ*(‖B‖+2*Z) := mul_le_mul_of_nonneg_left (add_le_add (le_rfl (a := ‖B‖)) hUZ) (by positivity)
    _ ≤ _ := by nlinarith only [mul_nonneg hδ₀ (norm_nonneg B)]

end GPFilament.Regional

end
