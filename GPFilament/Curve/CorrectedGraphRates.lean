/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CorrectedGraphFrame
import GPFilament.Curve.CurveExistenceSpeed

/-! # The evolution of the three graph coefficients -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.CorrectedGraph

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem graph_rates {L T α : ℝ} {c e₁ e₂ Γ : ℝ → ℝ → ℝ³}
    (hc : IsAdmissibleFlow L T c) (he : IsOrientedNormalFrame L T c e₁ e₂)
    (ha : ∀ t ∈ Icc 0 T, ∀ s, frameConnection (e₁ · t) (e₂ · t) s = α)
    (hΓ : ContDiffOn ℝ ∞ (uncurry Γ) (univ ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) (s : ℝ) {G : ℝ³} (hG : derivWithin (Γ s) (Icc 0 T) t = G) :
    let k₁ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₁ x t⟫_ℝ
    let k₂ (x : ℝ) := ⟪deriv (deriv (c · t)) x,e₂ x t⟫_ℝ
    let q₁ := deriv k₁ s-α*k₂ s
    let q₂ := deriv k₂ s+α*k₁ s
    let μ := ⟪derivWithin (e₁ s) (Icc 0 T) t,e₂ s t⟫_ℝ
    let ξ (x : ℝ) := Γ s x-c s x
    let τ (x : ℝ) := deriv (c · x) s
    derivWithin (fun x ↦ ⟪ξ x,e₁ s x⟫_ℝ) (Icc 0 T) t =
      ⟪G,e₁ s t⟫_ℝ+k₂ s+⟪ξ t,τ t⟫_ℝ * q₂ + μ * ⟪ξ t,e₂ s t⟫_ℝ ∧
    derivWithin (fun x ↦ ⟪ξ x,e₂ s x⟫_ℝ) (Icc 0 T) t =
      ⟪G,e₂ s t⟫_ℝ-k₁ s-⟪ξ t,τ t⟫_ℝ * q₁ - μ * ⟪ξ t,e₁ s t⟫_ℝ ∧
    derivWithin (fun x ↦ ⟪ξ x,τ x⟫_ℝ) (Icc 0 T) t =
      ⟪G,τ t⟫_ℝ-⟪ξ t,e₁ s t⟫_ℝ * q₂+⟪ξ t,e₂ s t⟫_ℝ * q₁ := by
  dsimp only
  let F := framed_slice hc he ht
  have hc' := CurveExistence.timeSlice_differentiable hc.embedded.smooth ht s
  rw [(hc.binormal t ht s).trans (binormal_components F s)] at hc'
  have hΓ' := CurveExistence.timeSlice_differentiable hΓ ht s
  rw [hG] at hΓ'
  have hξ := hΓ'.sub hc'
  have hu := CurveExistence.timeSlice_differentiable he.smooth.1 ht s
  have hv := CurveExistence.timeSlice_differentiable he.smooth.2 ht s
  obtain ⟨hu',hv'⟩ := background_normal_rates hc he ha ht s
  rw [hu'] at hu
  rw [hv'] at hv
  have hτ := background_tangent_rate hc he ha ht s
  have htd := uniqueDiffOn_Icc hc.time_pos t ht
  have h11 : ⟪e₁ s t,e₁ s t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,show ‖e₁ s t‖ = 1 from (F.orthonormal s).norm_eq_one 0,one_pow]
  have h22 : ⟪e₂ s t,e₂ s t⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,show ‖e₂ s t‖ = 1 from (F.orthonormal s).norm_eq_one 1,one_pow]
  have h12 : ⟪e₁ s t,e₂ s t⟫_ℝ = 0 := (F.orthonormal s).inner_eq_zero (i := 0) (j := 1) (by decide)
  have h21 : ⟪e₂ s t,e₁ s t⟫_ℝ = 0 := (real_inner_comm _ _).trans h12
  have h1t : ⟪e₁ s t,deriv (c · t) s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simpa only [framedTangent,inv_one,one_smul] using F.inner_tangent_fst s
  have h2t : ⟪e₂ s t,deriv (c · t) s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simpa only [framedTangent,inv_one,one_smul] using F.inner_tangent_snd s
  refine ⟨?_,?_,?_⟩
  · change derivWithin (fun x ↦ ⟪(Γ s-c s) x,e₁ s x⟫_ℝ) (Icc 0 T) t = _
    rw [(hξ.inner ℝ hu).derivWithin htd]
    simp only [Pi.sub_apply,inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      h11,h21,mul_one,mul_zero,add_zero]
    ring
  · change derivWithin (fun x ↦ ⟪(Γ s-c s) x,e₂ s x⟫_ℝ) (Icc 0 T) t = _
    rw [(hξ.inner ℝ hv).derivWithin htd]
    simp only [Pi.sub_apply,inner_sub_left,inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      h12,h22,mul_one,mul_zero,zero_add]
    ring
  · change derivWithin (fun x ↦ ⟪(Γ s-c s) x,deriv (c · x) s⟫_ℝ) (Icc 0 T) t = _
    rw [(hξ.inner ℝ hτ).derivWithin htd]
    simp only [Pi.sub_apply,inner_sub_left,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      h1t,h2t,mul_zero,add_zero,sub_zero]
    ring

end GPFilament.CorrectedGraph
