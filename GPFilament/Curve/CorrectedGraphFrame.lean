/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceBounds
import GPFilament.Curve.Coefficients
import GPFilament.Curve.CurveExistenceSpeed

/-! # The spatial and temporal derivatives of the prescribed frame -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.CorrectedGraph

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem framed_slice {L T : ℝ} {c e₁ e₂ : ℝ → ℝ → ℝ³}
    (hc : IsAdmissibleFlow L T c) (he : IsOrientedNormalFrame L T c e₁ e₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsFramedCurve 1 (c · t) (e₁ · t) (e₂ · t) :=
  ⟨zero_lt_one,contDiff_slice hc.embedded.smooth ht,contDiff_slice he.smooth.1 ht,
    contDiff_slice he.smooth.2 ht,hc.unit_speed t ht,he.orthonormal t ht,fun s ↦ by
      simpa only [hc.unit_speed t ht s,inv_one,one_smul] using he.cross_eq t ht s⟩

private theorem curvature_frame {c u v : ℝ → ℝ³} (F : IsFramedCurve 1 c u v) (s : ℝ) :
    deriv (deriv c) s = ⟪deriv (deriv c) s,u s⟫_ℝ • u s + ⟪deriv (deriv c) s,v s⟫_ℝ • v s := by
  have hc := (F.smooth.deriv' (n := ∞)).differentiable (by simp)
  have he := deriv_inner_of_const hc hc (fun r ↦ by
    rw [real_inner_self_eq_norm_sq,F.speed,one_pow]) s
  rw [real_inner_comm (deriv (deriv c) s) (deriv c s)] at he
  have hz : ⟪deriv (deriv c) s,deriv c s⟫_ℝ = 0 := by linarith
  simpa only [framedTangent,inv_one,one_smul,hz,zero_smul,zero_add] using
    (F.expand s (deriv (deriv c) s)).symm

theorem spatial_frame {c u v : ℝ → ℝ³} {α : ℝ}
    (F : IsFramedCurve 1 c u v) (ha : ∀ s, frameConnection u v s = α) (s : ℝ) :
    let k₁ := ⟪deriv (deriv c) s,u s⟫_ℝ
    let k₂ := ⟪deriv (deriv c) s,v s⟫_ℝ
    deriv (deriv c) s = k₁ • u s + k₂ • v s ∧
      deriv u s = (-k₁) • deriv c s + α • v s ∧
      deriv v s = (-k₂) • deriv c s - α • u s := by
  dsimp only
  exact ⟨curvature_frame F s,by simpa [normalCurvature,framedTangent,ha] using F.frame_derivatives s⟩

theorem binormal_components {c u v : ℝ → ℝ³} (F : IsFramedCurve 1 c u v) (s : ℝ) :
    Field.cross (deriv c s) (deriv (deriv c) s) =
      (-⟪deriv (deriv c) s,v s⟫_ℝ) • u s + ⟪deriv (deriv c) s,u s⟫_ℝ • v s := by
  let k₁ := ⟪deriv (deriv c) s,u s⟫_ℝ
  let k₂ := ⟪deriv (deriv c) s,v s⟫_ℝ
  have hcurv : deriv (deriv c) s = NormalKernel.columns (u s) (v s) !₂[k₁,k₂] :=
    curvature_frame F s
  calc
    _ = Field.cross (framedTangent 1 c s) (NormalKernel.columns (u s) (v s) !₂[k₁,k₂]) :=
      congrArg₂ (fun x y ↦ Field.cross x y) (by simp [framedTangent]) hcurv
    _ = _ := by
      rw [NormalKernel.cross_tangent_columns F,NormalKernel.rotR_apply,NormalKernel.columns_apply]
      rfl

theorem background_tangent_rate {L T α : ℝ} {c e₁ e₂ : ℝ → ℝ → ℝ³}
    (hc : IsAdmissibleFlow L T c) (he : IsOrientedNormalFrame L T c e₁ e₂)
    (ha : ∀ t ∈ Icc 0 T, ∀ s, frameConnection (e₁ · t) (e₂ · t) s = α)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    let k₁ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₁ x t⟫_ℝ
    let k₂ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₂ x t⟫_ℝ
    HasDerivWithinAt (fun τ ↦ deriv (c · τ) s)
      ((-(deriv k₂ s+α*k₁ s)) • e₁ s t + (deriv k₁ s-α*k₂ s) • e₂ s t) (Icc 0 T) t := by
  let F := framed_slice hc he ht
  let k₁ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₁ x t⟫_ℝ
  let k₂ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₂ x t⟫_ℝ
  have h₁ : Differentiable ℝ k₁ := ((F.smooth.deriv' (n := ∞)).deriv' (n := ∞)
    |>.inner ℝ F.smooth_fst).differentiable (by simp)
  have h₂ : Differentiable ℝ k₂ := ((F.smooth.deriv' (n := ∞)).deriv' (n := ∞)
    |>.inner ℝ F.smooth_snd).differentiable (by simp)
  have hv : (fun x ↦ derivWithin (c x) (Icc 0 T) t) =
      fun x ↦ (-k₂ x) • e₁ x t+k₁ x • e₂ x t := by
    funext x
    exact (hc.binormal t ht x).trans (binormal_components F x)
  have H := CurveExistence.spatialSlice_time_derivative hc.time_pos hc.embedded.smooth
    hc.embedded.periodic ht 1 s
  rw [hv] at H
  simp only [iteratedDeriv_one] at H
  have hD : HasDerivAt (fun x ↦ (-k₂ x) • e₁ x t+k₁ x • e₂ x t)
      ((-k₂ s) • deriv (e₁ · t) s+(-deriv k₂ s) • e₁ s t+
        (k₁ s • deriv (e₂ · t) s+deriv k₁ s • e₂ s t)) s :=
    (((h₂ s).hasDerivAt.neg).smul (F.smooth_fst.differentiable (by simp) s).hasDerivAt).add
      ((h₁ s).hasDerivAt.smul (F.smooth_snd.differentiable (by simp) s).hasDerivAt)
  rw [hD.deriv] at H
  obtain ⟨_,hE₁,hE₂⟩ := spatial_frame F (ha t ht) s
  rw [hE₁,hE₂] at H
  convert H using 1
  module

private theorem inner_rate_zero {T t r : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    {u v : ℝ → ℝ³} {u' v' : ℝ³}
    (hu : HasDerivWithinAt u u' (Icc 0 T) t) (hv : HasDerivWithinAt v v' (Icc 0 T) t)
    (h : ∀ τ ∈ Icc 0 T, ⟪u τ,v τ⟫_ℝ = r) :
    ⟪u',v t⟫_ℝ+⟪u t,v'⟫_ℝ = 0 := by
  have H := (hu.inner ℝ hv).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [derivWithin_congr h (h t ht)] at H
  change derivWithin (Function.const ℝ r) _ _ = _ at H
  rw [derivWithin_const] at H
  simpa only [Pi.zero_apply,add_comm] using H.symm

theorem background_normal_rates {L T α : ℝ} {c e₁ e₂ : ℝ → ℝ → ℝ³}
    (hc : IsAdmissibleFlow L T c) (he : IsOrientedNormalFrame L T c e₁ e₂)
    (ha : ∀ t ∈ Icc 0 T, ∀ s, frameConnection (e₁ · t) (e₂ · t) s = α)
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) :
    let k₁ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₁ x t⟫_ℝ
    let k₂ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₂ x t⟫_ℝ
    let μ := ⟪derivWithin (e₁ s) (Icc 0 T) t,e₂ s t⟫_ℝ
    derivWithin (e₁ s) (Icc 0 T) t =
      (deriv k₂ s+α*k₁ s) • deriv (c · t) s+μ • e₂ s t ∧
    derivWithin (e₂ s) (Icc 0 T) t =
      (-(deriv k₁ s-α*k₂ s)) • deriv (c · t) s-μ • e₁ s t := by
  dsimp only
  let F := framed_slice hc he ht
  let τ (t : ℝ) := deriv (c · t) s
  let u := e₁ s
  let v := e₂ s
  let u' := derivWithin u (Icc 0 T) t
  let v' := derivWithin v (Icc 0 T) t
  let μ := ⟪u',v t⟫_ℝ
  let k₁ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₁ x t⟫_ℝ
  let k₂ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₂ x t⟫_ℝ
  let q₁ := deriv k₁ s-α*k₂ s
  let q₂ := deriv k₂ s+α*k₁ s
  have hτ : HasDerivWithinAt τ ((-q₂) • u t+q₁ • v t) (Icc 0 T) t :=
    background_tangent_rate hc he ha ht s
  have hu : HasDerivWithinAt u u' (Icc 0 T) t :=
    CurveExistence.timeSlice_differentiable he.smooth.1 ht s
  have hv : HasDerivWithinAt v v' (Icc 0 T) t :=
    CurveExistence.timeSlice_differentiable he.smooth.2 ht s
  have huu (x : ℝ) (hx : x ∈ Icc 0 T) : ⟪u x,u x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,show ‖u x‖ = 1 from (he.orthonormal x hx s).norm_eq_one 0,one_pow]
  have hvv (x : ℝ) (hx : x ∈ Icc 0 T) : ⟪v x,v x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,show ‖v x‖ = 1 from (he.orthonormal x hx s).norm_eq_one 1,one_pow]
  have huv (x : ℝ) (hx : x ∈ Icc 0 T) : ⟪u x,v x⟫_ℝ = 0 :=
    (he.orthonormal x hx s).inner_eq_zero (i := 0) (j := 1) (by decide)
  have htu (x : ℝ) (hx : x ∈ Icc 0 T) : ⟪τ x,u x⟫_ℝ = 0 := by
    simpa only [framedTangent,inv_one,one_smul] using (framed_slice hc he hx).inner_tangent_fst s
  have htv (x : ℝ) (hx : x ∈ Icc 0 T) : ⟪τ x,v x⟫_ℝ = 0 := by
    simpa only [framedTangent,inv_one,one_smul] using (framed_slice hc he hx).inner_tangent_snd s
  have hu₀ := inner_rate_zero hc.time_pos ht hτ hu htu
  have hv₀ := inner_rate_zero hc.time_pos ht hτ hv htv
  have hu₁ := inner_rate_zero hc.time_pos ht hu hu huu
  have hv₂ := inner_rate_zero hc.time_pos ht hv hv hvv
  have huv' := inner_rate_zero hc.time_pos ht hu hv huv
  have hvu : ⟪v t,u t⟫_ℝ = 0 := (real_inner_comm _ _).trans (huv t ht)
  simp only [inner_add_left,real_inner_smul_left,huu t ht,hvv t ht,huv t ht,hvu,mul_zero,
    mul_one,zero_add,add_zero] at hu₀ hv₀
  rw [real_inner_comm u' (τ t)] at hu₀
  rw [real_inner_comm v' (τ t)] at hv₀
  rw [real_inner_comm u' (u t)] at hu₁
  rw [real_inner_comm v' (u t)] at huv'
  rw [real_inner_comm v' (v t)] at hv₂
  have huT : ⟪u',τ t⟫_ℝ = q₂ := by linarith
  have hvT : ⟪v',τ t⟫_ℝ = -q₁ := by linarith
  have huu' : ⟪u',u t⟫_ℝ = 0 := by linarith
  have hvv' : ⟪v',v t⟫_ℝ = 0 := by linarith
  have hvu' : ⟪v',u t⟫_ℝ = -μ := by change _ = -⟪u',v t⟫_ℝ; linarith
  change u' = q₂ • τ t+μ • v t ∧ v' = (-q₁) • τ t-μ • u t
  have hEx (w : ℝ³) : ⟪w,τ t⟫_ℝ • τ t+⟪w,u t⟫_ℝ • u t+⟪w,v t⟫_ℝ • v t = w := by
    simpa only [framedTangent,inv_one,one_smul] using F.expand s w
  exact ⟨by simpa only [huT,huu',zero_smul,add_zero] using (hEx u').symm,
    by simpa only [hvT,hvu',hvv',neg_smul,sub_eq_add_neg,zero_smul,add_zero] using (hEx v').symm⟩

end GPFilament.CorrectedGraph
