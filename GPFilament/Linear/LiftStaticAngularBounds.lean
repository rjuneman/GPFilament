/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticTangentSquare
public import GPFilament.Linear.LiftStaticExteriorNormal

/-! # The angular derivatives in the exterior box of field derivatives -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalRotation_norm (y : ℝ²) : ‖normalRotation y‖ = ‖y‖ := by
  rw [normalRotation_eq,Exterior.norm_quarterTurn]

theorem along_angular_bound {f : Q → E} {s : ℝ} {y : ℝ²} {M : ℝ}
    (hf : DifferentiableAt ℝ f (s,y)) (h : ‖fderiv ℝ (fun z ↦ f (s,z)) y‖ ≤ M) :
    ‖along angularDirection f (s,y)‖ ≤ M * ‖y‖ := by
  have he : along angularDirection f (s,y) = fderiv ℝ (fun z ↦ f (s,z)) y (normalRotation y) :=
    along_vertical_eq (g := fun s y ↦ f (s,y)) (p := (s,y)) _ hf
  rw [he]
  refine ((fderiv ℝ (fun z ↦ f (s,z)) y).le_opNorm _).trans ?_
  rw [normalRotation_norm]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

theorem angular_square_bound {f : Q → E} {s : ℝ} {y : ℝ²} {M D : ℝ}
    (hf : ContDiffAt ℝ ∞ f (s,y)) (hM : ‖fderiv ℝ (fun z ↦ f (s,z)) y‖ ≤ M)
    (hD : ‖fderiv ℝ (fderiv ℝ (fun z ↦ f (s,z))) y‖ ≤ D) :
    ‖along angularDirection (along angularDirection f) (s,y)‖ ≤
      D * ‖y‖ ^ 2 + M * ‖y‖ := by
  let V (z : ℝ²) := f (s,z)
  have he : (fun z ↦ along angularDirection f (s,z)) =ᶠ[𝓝 y]
      fun z ↦ fderiv ℝ V z (normalRotation z) := by
    have hmap : Tendsto (fun z : ℝ² ↦ (s,z)) (𝓝 y) (𝓝 (s,y)) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [hmap.eventually ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by norm_num))]
      with z hz
    exact along_vertical_eq (g := fun s y ↦ f (s,y)) (p := (s,z)) _ (hz.differentiableAt (by norm_num))
  have hs : ContDiffAt ℝ ∞ V y := hf.comp y (contDiff_prodMk_right s).contDiffAt
  have hF := ((hs.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
  have h := (hF.clm_apply normalRotation.hasFDerivAt).fderiv
  have h₀ : along angularDirection (along angularDirection f) (s,y) =
      fderiv ℝ (fun z ↦ along angularDirection f (s,z)) y (normalRotation y) :=
    along_vertical_eq (g := fun s y ↦ along angularDirection f (s,y)) (p := (s,y)) _
      ((along_smooth angularDirection_smooth.contDiffAt hf).differentiableAt (by simp))
  rw [h₀,he.fderiv_eq,h]
  change ‖fderiv ℝ V y (normalRotation (normalRotation y)) +
    (fderiv ℝ (fderiv ℝ V) y (normalRotation y)) (normalRotation y)‖ ≤ _
  refine (norm_add_le ..).trans ?_
  have h₁ := ((fderiv ℝ V y).le_opNorm (normalRotation (normalRotation y))).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have h₂ := ((fderiv ℝ (fderiv ℝ V) y (normalRotation y)).le_opNorm (normalRotation y)).trans
    (mul_le_mul_of_nonneg_right (((fderiv ℝ (fderiv ℝ V) y).le_opNorm (normalRotation y)).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (norm_nonneg _))
  simp only [normalRotation_norm] at h₁ h₂
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem normal_hessian_opNorm_le {f : ℝ² → E} {y : ℝ²} {D : ℝ}
    (hf : ContDiffAt ℝ ∞ f y) (hD : 0 ≤ D)
    (h : ∀ i : Fin 2, ‖fderiv ℝ (fun z ↦ fderiv ℝ f z (en i)) y‖ ≤ D) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ 4 * D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hw (i : Fin 2) : ‖fderiv ℝ (fderiv ℝ f) y v (en i)‖ ≤ D * ‖v‖ := by
    have hE := ((ContinuousLinearMap.apply ℝ E (en i)).hasFDerivAt.comp y
      ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    have heq : fderiv ℝ (fun z ↦ fderiv ℝ f z (en i)) y v = fderiv ℝ (fderiv ℝ f) y v (en i) :=
      congrArg (fun A : ℝ² →L[ℝ] E ↦ A v) hE
    rw [← heq]
    exact ((fderiv ℝ (fun z ↦ fderiv ℝ f z (en i)) y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))
  exact (normal_opNorm_le _ (by positivity) hw).trans (by
    calc
      _ = 2 * D * ‖v‖ := by ring
      _ ≤ _ := by gcongr; norm_num)

theorem axial_angular_bound {f : Q → E} {s : ℝ} {y : ℝ²} {D : ℝ}
    (hf : ContDiffAt ℝ ∞ f (s,y)) (hD : 0 ≤ D)
    (h : ∀ i : Fin 2, ‖deriv (fun u ↦ fderiv ℝ (fun z ↦ f (u,z)) y (en i)) s‖ ≤ D) :
    ‖along axialDirection (along angularDirection f) (s,y)‖ ≤ 2 * D * ‖y‖ := by
  let F (z : ℝ²) := along axialDirection f (s,z)
  have hF := along_smooth (X := axialDirection) contDiffAt_const hf
  have he (i : Fin 2) : fderiv ℝ F y (en i) =
      deriv (fun u ↦ fderiv ℝ (fun z ↦ f (u,z)) y (en i)) s := by
    let N := vertical (en i)
    have hv : along N (along axialDirection f) (s,y) = fderiv ℝ F y (en i) :=
      along_vertical_eq (g := fun s y ↦ along axialDirection f (s,y)) (p := (s,y)) _
        (hF.differentiableAt (by simp))
    have hc : along N (along axialDirection f) (s,y) =
        along axialDirection (along N f) (s,y) :=
      along_const_comm (v := (0,en i)) (d := (1,0)) (hf.of_le (by simp))
    have hN := along_smooth (X := N) contDiffAt_const hf
    have hmap : Tendsto (fun u : ℝ ↦ (u,y)) (𝓝 s) (𝓝 (s,y)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    have he : (fun u ↦ along N f (u,y)) =ᶠ[𝓝 s] fun u ↦ fderiv ℝ (fun z ↦ f (u,z)) y (en i) := by
      filter_upwards [hmap.eventually ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by norm_num))]
        with u hu
      exact along_vertical_eq (g := fun s y ↦ f (s,y)) (p := (u,y)) _ (hu.differentiableAt (by norm_num))
    rw [← hv,hc,along_axialDirection_eq (hN.differentiableAt (by simp)),he.deriv_eq]
  have hF' : ‖fderiv ℝ F y‖ ≤ 2 * D :=
    normal_opNorm_le _ hD (fun i ↦ (congrArg norm (he i)).le.trans (h i))
  rw [← angular_axial_comm hf]
  exact along_angular_bound (hF.differentiableAt (by simp)) hF'

end GPFilament.LiftStatic

end
