/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalGeometry

/-! # The real vector space of admissible test fields -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament.Regional

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u+v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖u‖-‖v‖)]

theorem norm_sub_sq_le {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u-v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) := by
  simpa only [sub_eq_add_neg,norm_neg] using norm_add_sq_le u (-v)

theorem sobolevSmooth_add {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
    IsSobolevSmooth (h+k) := by
  refine ⟨hh.1.add hk.1,fun j ↦ ?_⟩
  have he := iteratedFDeriv_add (hh.1.of_le (show (j:ℕ∞ω) ≤ ∞ by simp))
    (hk.1.of_le (show (j:ℕ∞ω) ≤ ∞ by simp))
  refine (((hh.2 j).add (hk.2 j)).const_mul 2).mono'
    ((((hh.1.add hk.1).continuous_iteratedFDeriv (by simp)).norm.pow 2).aestronglyMeasurable) ?_
  exact .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _),he,Pi.add_apply]
    exact norm_add_sq_le _ _

theorem sobolevSmooth_smul (a : ℝ) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    IsSobolevSmooth (a • h) := by
  refine ⟨hh.1.const_smul a,fun j ↦ ?_⟩
  have he (x : ℝ³) := iteratedFDeriv_const_smul_apply (a := a)
    ((hh.1.of_le (show (j:ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := x))
  simp_rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact (hh.2 j).const_mul _

def admissible : Submodule ℝ (ℝ³ → ℂ) where
  carrier := {h | IsSobolevSmooth h}
  zero_mem' := by
    change IsSobolevSmooth (fun _ : ℝ³ ↦ (0:ℂ))
    exact ⟨contDiff_const,fun j ↦ by simp⟩
  add_mem' := sobolevSmooth_add
  smul_mem' := sobolevSmooth_smul

theorem sobolevSmooth_sub {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
    IsSobolevSmooth (h-k) := admissible.sub_mem hh hk

theorem quotient_add (V h k : ℝ³ → ℂ) :
    quotient V (h+k) = quotient V h+quotient V k := by
  funext x
  exact add_div _ _ _

theorem quotient_sub (V h k : ℝ³ → ℂ) :
    quotient V (h-k) = quotient V h-quotient V k := by
  funext x
  exact sub_div _ _ _

theorem quotient_smul (V h : ℝ³ → ℂ) (a : ℝ) :
    quotient V (a • h) = a • quotient V h := by
  funext x
  simp only [quotient,Pi.smul_apply,Complex.real_smul,mul_div_assoc]

theorem reduced_add (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (h k : ℝ³ → ℂ) (s : ℝ) :
    B.reduced t w (h+k) s = B.reduced t w h s + B.reduced t w k s := by
  funext y
  simp only [FilamentData.reduced,Pi.add_apply,mul_add]

theorem reduced_sub (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (h k : ℝ³ → ℂ) (s : ℝ) :
    B.reduced t w (h-k) s = B.reduced t w h s - B.reduced t w k s := by
  funext y
  simp only [FilamentData.reduced,Pi.sub_apply,mul_sub]

theorem reduced_smul (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (h : ℝ³ → ℂ) (a s : ℝ) :
    B.reduced t w (a • h) s = a • B.reduced t w h s := by
  funext y
  simp only [FilamentData.reduced,Pi.smul_apply,Complex.real_smul]
  ring

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}
open Moving PhaseForm

theorem movingForm_smul (B : FilamentData) (t : ℝ)
    {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) (a d : ℝ) :
    movingForm B.c (V B t) (B.Y · t) (B.θ · t) (a • h) (d • k) =
      a*d*movingForm B.c (V B t) (B.Y · t) (B.θ · t) h k := by
  unfold movingForm
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    unfold movingDensity
    rw [((hh.1.differentiable (by simp) x).hasFDerivAt.const_smul a).fderiv,
      ((hk.1.differentiable (by simp) x).hasFDerivAt.const_smul d).fderiv]
    simp only [Pi.smul_apply,smul_apply,Complex.real_smul,
      Fin.sum_univ_three]
    rw [mul_left_comm Complex.I, mul_left_comm Complex.I]
    simp only [← Complex.real_smul,real_inner_smul_left,real_inner_smul_right]
    ring

theorem movingForm_polar (H : IsStaticBackground w K B t)
    {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
    let b := movingForm B.c (V B t) (B.Y · t) (B.θ · t)
    4*b h k = b (h+k) (h+k) - b (h-k) (h-k) := by
  have hI {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :=
    (movingForm_eq_operator (c := B.c) H.scales.2.2.1 H.data (time_mem H) hh hk).1
  let f := movingDensity B.c (V B t) (B.Y · t) (B.θ · t)
  have hAdd := sobolevSmooth_add hh hk
  have hSub := sobolevSmooth_sub hh hk
  change 4*(∫ x, f h k x) = (∫ x, f (h+k) (h+k) x)-(∫ x, f (h-k) (h-k) x)
  rw [← integral_const_mul,← integral_sub (hI hAdd hAdd) (hI hSub hSub)]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    unfold f movingDensity
    dsimp only
    have hh' := hh.1.differentiable (by simp) x
    have hk' := hk.1.differentiable (by simp) x
    rw [(hh'.hasFDerivAt.add hk'.hasFDerivAt).fderiv,(hh'.hasFDerivAt.sub hk'.hasFDerivAt).fderiv]
    simp only [Pi.add_apply,Pi.sub_apply,add_apply,sub_apply,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,mul_add,mul_sub,Fin.sum_univ_three]
    simp only [real_inner_comm ((fderiv ℝ k x) _) ((fderiv ℝ h x) _),real_inner_comm (k x) (h x)]
    ring

end GPFilament.Regional

end
