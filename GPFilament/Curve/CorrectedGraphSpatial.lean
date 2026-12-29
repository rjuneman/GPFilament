/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CorrectedGraphFrame
import GPFilament.Curve.FieldChart

/-! # The constant-speed constraint in graph coordinates -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.CorrectedGraph

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem spatial_constraint {L α lam : ℝ} {c u v Γ : ℝ → ℝ³} {f₁ f₂ f₃ : ℝ → ℝ}
    (F : IsFramedLoop L 1 α c u v)
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (hf₃ : ContDiff ℝ ∞ f₃)
    (hΓ : ∀ s, Γ s = c s+f₃ s • deriv c s+f₁ s • u s+f₂ s • v s)
    (hlam : ∀ s, ‖deriv Γ s‖ = lam) (s : ℝ) (hpos : 0 < ⟪deriv Γ s,deriv c s⟫_ℝ) :
    let k₁ := ⟪deriv (deriv c) s,u s⟫_ℝ
    let k₂ := ⟪deriv (deriv c) s,v s⟫_ℝ
    deriv f₃ s = k₁*f₁ s+k₂*f₂ s-1+√(lam^2-(deriv f₁ s-α*f₂ s+k₁*f₃ s)^2
      -(deriv f₂ s+α*f₁ s+k₂*f₃ s)^2) := by
  let b : Background := ⟨c,u,v,0,0,0⟩
  have hb : b.IsSmooth L α :=
    ⟨F,⟨contDiff_const,fun _ ↦ rfl⟩,⟨contDiff_const,fun _ ↦ rfl⟩,⟨contDiff_const,fun _ ↦ rfl⟩⟩
  let f (x : ℝ) : ℝ² := !₂[f₁ x,f₂ x]
  let P := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hdf : HasDerivAt f !₂[deriv f₁ s,deriv f₂ s] s := by
    have H (i : Fin 2) : HasDerivAt (fun x ↦ ![f₁ x,f₂ x] i) (![deriv f₁ s,deriv f₂ s] i) s := by
      fin_cases i
      · exact (hf₁.differentiable (by simp) s).hasDerivAt
      · exact (hf₂.differentiable (by simp) s).hasDerivAt
    exact P.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.mpr H)
  have he : b.graph f f₃ = Γ := by
    funext x
    exact (hΓ x).symm
  have hdf₃ := (hf₃.differentiable (by simp) s).hasDerivAt
  have hVel := FieldChart.graph_velocity hb hdf.differentiableAt hdf₃ (β := 0)
  have hSq := FieldChart.graph_speed_sq hb hdf.differentiableAt hdf₃ (β := 0)
  let k₁ := ⟪deriv (deriv c) s,u s⟫_ℝ
  let k₂ := ⟪deriv (deriv c) s,v s⟫_ℝ
  let p₀ := 1+deriv f₃ s-k₁*f₁ s-k₂*f₂ s
  let p₁ := deriv f₁ s-α*f₂ s+k₁*f₃ s
  let p₂ := deriv f₂ s+α*f₁ s+k₂*f₃ s
  have hu₀ : FieldChart.tangentCoeff (FieldChart.bgChartData b f 0 s) (deriv f₃ s) = p₀ := rfl
  have hconn : frameConnection b.e₁ b.e₂ s = α := F.connection s
  have hu₁ : (chartNormal (FieldChart.bgChartData b f 0 s) (f₃ s)).1 = p₁ := by
    simp only [chartNormal,FieldChart.bgChartData,hdf.deriv,hconn]
    rfl
  have hu₂ : (chartNormal (FieldChart.bgChartData b f 0 s) (f₃ s)).2 = p₂ := by
    simp only [chartNormal,FieldChart.bgChartData,hdf.deriv,hconn]
    rfl
  dsimp only at hVel hSq
  rw [he,hu₀,hu₁,hu₂,hlam] at hSq
  rw [he,hu₀,hu₁,hu₂] at hVel
  change deriv Γ s = p₀ • deriv c s+p₁ • u s+p₂ • v s at hVel
  have hT₁ : ⟪u s,deriv c s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simpa only [framedTangent,inv_one,one_smul] using F.framed.inner_tangent_fst s
  have hT₂ : ⟪v s,deriv c s⟫_ℝ = 0 := by
    rw [real_inner_comm]
    simpa only [framedTangent,inv_one,one_smul] using F.framed.inner_tangent_snd s
  have hp₀ : 0 < p₀ := by
    simpa only [hVel,inner_add_left,real_inner_smul_left,hT₁,hT₂,real_inner_self_eq_norm_sq,
      F.framed.speed,one_pow,mul_one,mul_zero,add_zero] using hpos
  have hroot : √(lam^2-p₁^2-p₂^2) = p₀ := by
    rw [show lam^2-p₁^2-p₂^2 = p₀^2 by linarith only [hSq], Real.sqrt_sq hp₀.le]
  change deriv f₃ s = k₁*f₁ s+k₂*f₂ s-1+√(lam^2-p₁^2-p₂^2)
  rw [hroot]
  dsimp [p₀]
  ring

end GPFilament.CorrectedGraph
