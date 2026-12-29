/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.Coordinates

/-! # The constant-speed constraint for the off-solution residual -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.Coordinate

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]

/-- Subtract a multiple of the reciprocal tangent coefficient to obtain mean zero. -/
def centerWithDensity (L : ℝ) (d v : ℝ → ℝ) (s : ℝ) : ℝ :=
  v s - (circleMean L v / circleMean L d) * d s

omit [Fact (0 < L)] in
theorem mean_centerWithDensity {d v : ℝ → ℝ} (hd : Continuous d) (hv : Continuous v)
    (hmean : circleMean L d ≠ 0) : circleMean L (centerWithDensity L d v) = 0 := by
  unfold centerWithDensity
  rw [ChartPrimitive.mean_sub hv (hd.const_mul _), ChartPrimitive.mean_mul, div_mul_cancel₀ _ hmean, sub_self]

/-- Integrating the forced tangential constraint by parts eliminates derivatives of the direction. -/
theorem forced_tangent_primitive {A B η : ℝ → ℝ} {C X : ℝ → ℝ³} {μ β : ℝ}
    (hA : ContDiff ℝ ∞ A) (hA₀ : ∀ s, A s ≠ 0) (hB : Continuous B)
    (hC : ContDiff ℝ ∞ C) (hX : IsSmoothPeriodic L X) (hη : IsSmoothPeriodic L η)
    (hAp : Periodic A L) (hCp : Periodic C L) (hβ : circleMean L η = β)
    (hμ : ∀ s, A s * deriv η s + B s * η s = μ + ⟪C s, deriv X s⟫_ℝ)
    (hm : circleMean L (fun s ↦ (A s)⁻¹) ≠ 0) :
    let d := fun s ↦ (A s)⁻¹
    let e := fun s ↦ B s / A s
    let q := fun s ↦ (A s)⁻¹ • C s
    let φ := fun s ↦ ⟪q s, X s⟫_ℝ
    let v := fun s ↦ η s - φ s
    let w := fun s ↦ ⟪deriv q s, X s⟫_ℝ + e s * φ s
    ∀ s, v s + meanPrimitive L (centerWithDensity L d (fun x ↦ e x * v x)) s =
      β - circleMean L φ - meanPrimitive L (centerWithDensity L d w) s := by
  intro d e q φ v w
  have hd : ContDiff ℝ ∞ d := hA.inv hA₀
  have he : Continuous e := hB.div hA.continuous hA₀
  have hq : ContDiff ℝ ∞ q := hd.smul hC
  have hφ : ContDiff ℝ ∞ φ := hq.inner ℝ hX.smooth
  have hv : Continuous v := hη.smooth.continuous.sub hφ.continuous
  have hq' := (hq.deriv' (n := ∞)).continuous
  have hw : Continuous w := (hq'.inner hX.smooth.continuous).add (he.mul hφ.continuous)
  let g (s : ℝ) := e s * v s + w s
  have hg : Continuous g := (he.mul hv).add hw
  have hvD (s : ℝ) : HasDerivAt v (μ * d s - g s) s := by
    have hηD := (hη.smooth.differentiable (by simp) s).hasDerivAt
    have hφD := ((hq.differentiable (by simp) s).hasDerivAt).inner ℝ
      ((hX.smooth.differentiable (by simp) s).hasDerivAt)
    refine (hηD.sub hφD).congr_deriv ?_
    have hh := congrArg (fun x : ℝ ↦ x / A s) (hμ s)
    have heq : deriv η s =
        μ / A s + ⟪C s, deriv X s⟫_ℝ / A s - (B s / A s) * η s := by
      field_simp [hA₀ s] at hh ⊢
      linarith
    rw [heq]
    simp only [q, real_inner_smul_left, g, d, w, e, φ, v]
    ring
  have hvp : Periodic v L := fun s ↦ by
    dsimp [v,φ,q]
    rw [hη.periodic s,hX.periodic s,hAp s,hCp s]
  have hmean : μ * circleMean L d = circleMean L g := by
    have hcont : Continuous (fun s ↦ μ * d s - g s) := (hd.continuous.const_mul μ).sub hg
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hvD s) (hcont.intervalIntegrable 0 L)
    have heq : v L = v 0 := by simpa using hvp 0
    rw [heq,sub_self] at h
    have hz : circleMean L (fun s ↦ μ * d s - g s) = 0 := by simp [circleMean,h]
    rw [ChartPrimitive.mean_sub (hd.continuous.const_mul _) hg, ChartPrimitive.mean_mul] at hz
    exact sub_eq_zero.mp hz
  have hμeq : μ = circleMean L g / circleMean L d := (eq_div_iff hm).mpr hmean
  have hvmean : circleMean L v = β - circleMean L φ := by
    rw [show v = fun s ↦ η s - φ s from rfl, ChartPrimitive.mean_sub hη.smooth.continuous hφ.continuous, hβ]
  have hg' : Continuous (centerWithDensity L d g) := hg.sub (hd.continuous.const_mul _)
  have hprim : (fun s ↦ circleMean L v - v s) = meanPrimitive L (centerWithDensity L d g) := by
    refine ChartPrimitive.primitive_unique hg' (fun s ↦ ?_) ?_
    · rw [mean_centerWithDensity hd.continuous hg hm, sub_zero, centerWithDensity]
      simpa only [hμeq, neg_sub] using (hvD s).const_sub (circleMean L v)
    · rw [ChartPrimitive.mean_sub continuous_const hv, ChartPrimitive.mean_const, sub_self]
  have hadd :
      meanPrimitive L (centerWithDensity L d g) =
        fun s ↦ meanPrimitive L (centerWithDensity L d (fun x ↦ e x * v x)) s +
          meanPrimitive L (centerWithDensity L d w) s := by
    have hg₁ : Continuous (fun x ↦ e x * v x) := he.mul hv
    have h₁ : Continuous (centerWithDensity L d (fun x ↦ e x * v x)) :=
      hg₁.sub (hd.continuous.const_mul _)
    have h₂ : Continuous (centerWithDensity L d w) := hw.sub (hd.continuous.const_mul _)
    symm
    refine ChartPrimitive.primitive_unique hg' (fun s ↦ ?_) ?_
    · have h := (ChartPrimitive.primitive_hasDerivAt (L := L) h₁ s).add
        (ChartPrimitive.primitive_hasDerivAt (L := L) h₂ s)
      rw [mean_centerWithDensity hd.continuous hg₁ hm, mean_centerWithDensity hd.continuous hw hm,
        sub_zero, sub_zero] at h
      rw [mean_centerWithDensity hd.continuous hg hm, sub_zero]
      refine h.congr_deriv ?_
      simp only [centerWithDensity, g, ChartPrimitive.mean_add hg₁ hw]
      ring
    · rw [ChartPrimitive.mean_add (ChartPrimitive.primitive_continuous h₁) (ChartPrimitive.primitive_continuous h₂),
        ChartPrimitive.primitive_mean h₁, ChartPrimitive.primitive_mean h₂, add_zero]
  intro s
  have hs := congrFun (hprim.trans hadd) s
  rw [hvmean] at hs
  linarith

end GPFilament.Coordinate
