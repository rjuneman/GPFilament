/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.UpdateVortex
public import GPFilament.Approximation.EllipticInverse
public import GPFilament.Inner.LeadingProfileProjectionOrder
public import GPFilament.Inner.LeadingProfileTailSplit
public import GPFilament.Inner.LeadingProfileGram
public import GPFilament.Inner.LeadingProfileBase

/-! # The translation moments of the first slow source -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.EllipticBatch

open ProfileUpdate SymbolCalculus LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Fields" => ProfileUpdate.Field

def moment (w : ℝ → ℝ) (f : Fields ℂ) (j : Fin 2) : Fields ℝ :=
  fun d v _ ↦ ∫ y, matchingCutoff d.R y * ⟪f d v y, translation w j y⟫_ℝ

def momentSource (w : ℝ → ℝ) (f : Fields ℂ) : Fields ℂ :=
  fun d v ↦ dualField w (globalCoefficients w (cutSource f d v))

def orthogonalSource (w : ℝ → ℝ) (f : Fields ℂ) : Fields ℂ :=
  fun d v ↦ globalProject w (cutSource f d v)

theorem momentSource_eq (w : ℝ → ℝ) (f : Fields ℂ) (d : Input) (v : ℝ × d.P) (y : ℝ²) :
    momentSource w f d v y =
      ∑ j : Fin 2, (((dualMass w)⁻¹ * moment w f j d v y : ℝ) : ℂ) *
        (dualField w (EuclideanSpace.single j 1) y) := by
  let c := globalCoefficients w (cutSource f d v)
  have hc : ∀ j, c j = (dualMass w)⁻¹ * moment w f j d v y := by
    intro j
    rw [globalCoefficients_apply]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp [cutSource, ← Complex.real_smul,real_inner_smul_left]
  have hv : c = ∑ j : Fin 2, (c j) • EuclideanSpace.single j (1:ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two,PiLp.add_apply]
  change dualField w c y = _
  conv_lhs => unfold dualField; rw [hv,map_sum]
  simp only [map_smul,Complex.real_smul,Finset.mul_sum,dualField]
  simp [Fin.sum_univ_two,hc,mul_left_comm]

theorem fixed_order_field {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : Input → Prop}
    {m : ℕ} {a b B : ℝ} {f : ℝ² → ℂ} (hs : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (h : HasOrder w m B a b 0 f) (r : Rate) :
    FieldBound w S m uniform a b r (fun _ _ ↦ f) := by
  have H (p : ℝ) (L : ℂ →L[ℝ] ℝ)
      (hJ : ∀ k ≤ m, ∀ y, 1 ≤ ‖y‖ →
        ‖iteratedFDeriv ℝ k (fun y ↦ L (GLSolvability.psi w f y)) y‖ ≤ B*‖y‖^(p-(k:ℝ))) :
      Estimate S m (annulus r) uniform p (fun _ _ y ↦ L (GLSolvability.psi w f y)) := by
    let V := {y : ℝ² | 1 < ‖y‖}
    let D := (2:ℝ)^max ((m:ℝ)-p) 0
    have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
    have hV0 : V ⊆ ({0}ᶜ : Set ℝ²) := fun y hy ↦ mem_compl_singleton_iff.mpr (by
      intro e
      change 1 < ‖y‖ at hy
      norm_num [e] at hy)
    exact Estimate.lift_jet (V := annulus r) hV (fun d y hy ↦ hy.1)
      ((L.contDiff.comp_contDiffOn (contDiffOn_psi_smooth hw hs)).mono hV0)
      (show 0 ≤ D*B by positivity) (fun k hk y hy ↦ by
        have hK : (k:ℝ) ≤ m := by exact_mod_cast hk
        have hr := FamilyInverse.from_radial (le_of_lt (show 1 < ‖y‖ from hy))
          (show -(p-(k:ℝ)) ≤ (m:ℝ)-p by linarith)
        exact (hJ k hk y hy.le).trans ((mul_le_mul_of_nonneg_left hr hB).trans_eq (by dsimp [D]; ring)))
      (annulus_open r)
  apply FieldBound.assemble (core_fixed hs) (H a Complex.reCLM ?_) (H b Complex.imCLM ?_) (fun _ _ ↦ zero_le_one)
  · intro k hk y hy
    simpa only [pow_zero,mul_one,Complex.reCLM_apply] using h.phase k hk y hy
  · intro k hk y hy
    simpa only [pow_zero,mul_one,Complex.imCLM_apply] using h.amplitude k hk y hy

theorem momentSource_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {S : Input → Prop}
    {m : ℕ} {A : Rate} {a b : ℝ} {f : Fields ℂ}
    (h : ∀ j, Estimate S m (fun _ ↦ univ) A 0 (moment w f j)) (hA : ∀ d, S d → 0 ≤ A d)
    (r : Rate) : FieldBound w S m A a b r (momentSource w f) := by
  obtain ⟨B,hB,H⟩ := dualField_order hw m a b
  let L : ℝ →L[ℝ] ℝ := ((dualMass w)⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hf (j : Fin 2) := fixed_order_field (S := S) hw
    (dualField_smooth hw (EuclideanSpace.single j 1)) (mul_nonneg hB (norm_nonneg _)) (H (EuclideanSpace.single j 1)) r
  have hm (j : Fin 2) := (h j).linear (fun _ ↦ isOpen_univ) L
  have H' (j : Fin 2) := ((hf j).realMul
    ((hm j).restrict core_open (fun _ ↦ subset_univ _))
    ((hm j).restrict (annulus_open r) (fun _ ↦ subset_univ _))
    (fun d hd ↦ by simpa only [uniform,mul_one] using hA d hd)).reindex
      (B := A) (fun _ _ ↦ mul_one _) rfl rfl
  have he (d : Input) (v : ℝ × d.P) (y : ℝ²) :
      (L (moment w f 0 d v y) : ℂ)*dualField w (EuclideanSpace.single 0 1) y +
      (L (moment w f 1 d v y) : ℂ)*dualField w (EuclideanSpace.single 1 1) y = momentSource w f d v y := by
    rw [momentSource_eq,Fin.sum_univ_two]
    rfl
  exact ((H' 0).add (H' 1) hA).congr (fun d _ z _ ↦ he d z.1 z.2)
    (fun d _ z _ ↦ he d z.1 z.2)

theorem momentSource_supported {w : ℝ → ℝ} {S : Input → Prop} (f : Fields ℂ) :
    Supported S (momentSource w f) := by
  intro d hd v hv y hy
  have h : 2 ≤ ‖y‖ := (by linarith [radius_ge_twenty d] : (2:ℝ) ≤ d.R).trans hy
  simp [momentSource,dualField,dual_zero h]

theorem orthogonalSource_orthogonal {w : ℝ → ℝ} {S : Input → Prop} {m : ℕ}
    {A : Rate} {a b : ℝ} {f : Fields ℂ} (hw : IsVortexProfile w)
    (h : FieldBound w S m A a b extended (cutSource f)) :
    ∀ d, S d → ∀ v ∈ uSet d.K, GLSolvability.SatisfiesOrthogonality w (orthogonalSource w f d v) := by
  intro d hd v hv
  have hs := global_smooth hw h (cutSource_supported f) d hd
  have H := source_mem hs (cutSource_supported (S := S) f d hd) hv
  exact globalProject_orthogonal hw H.1.continuous H.2

theorem split_source (w : ℝ → ℝ) (f : Fields ℂ) (d : Input) :
    orthogonalSource w f d + momentSource w f d = cutSource f d := by
  funext v y
  simp [orthogonalSource,momentSource,globalProject,sub_add_cancel]

theorem moment_periodic {f : Fields ℂ} {d : Input} {u : ℝ} {w : ℝ → ℝ}
    (h : PeriodicOn d.K univ u (cutSource f d)) :
    PeriodicOn d.K univ u (momentSource w f d) ∧ PeriodicOn d.K univ u (orthogonalSource w f d) := by
  have H (v : ℝ × d.P) (hv : v ∈ uSet d.K) : cutSource f d (v.1+u,v.2) = cutSource f d v :=
    funext fun y ↦ h (x := (v,y)) ⟨hv,mem_univ _⟩
  exact ⟨fun z hz ↦ congrArg (fun c ↦ dualField w (globalCoefficients w c) z.2) (H z.1 hz.1),
    fun z hz ↦ congrArg (fun c ↦ globalProject w c z.2) (H z.1 hz.1)⟩

end GPFilament.EllipticBatch
