/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinatePrincipal
public import GPFilament.Curve.NormalSymbolConvolution

/-! # Fourier coefficients of the variable first-order transport -/

@[expose] public noncomputable section

open Function MeasureTheory
open scoped ContDiff

namespace GPFilament.Coordinate

open NormalKernel KernelFourier

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)

local instance : CompleteSpace EndC := FiniteDimensional.completeSpace ℂ EndC

variable {L : ℝ} [Fact (0 < L)]

theorem transport_fourier {b : ℝ → ℝ} (hb : Continuous b) (hbp : Periodic b L)
    {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s ↦ b s • complexComponents (deriv y s)) n =
      ∑' k : ℤ, AddCircle.fourierCoeff (toCircle L fun s ↦ ((b s / L : ℝ) : ℂ)) (n-k) •
        (2 * Real.pi * Complex.I * k : ℂ) • AddCircle.fourierCoeff (toCircle L (complexComponents ∘ y)) k := by
  let c (s : ℝ) := ((b s / L : ℝ) : ℂ)
  let w := complexComponents ∘ y
  let v (s : ℝ) := (L : ℂ) • deriv w s
  have hc : Continuous c := Complex.ofRealCLM.continuous.comp (hb.div_const _)
  have hcp : Periodic c L := hbp.comp (fun r : ℝ ↦ ((r/L : ℝ) : ℂ))
  have hw : IsSmoothPeriodic L w := ⟨complexComponents.contDiff.comp hy.smooth,hy.periodic.comp _⟩
  have hv : IsSmoothPeriodic L v := ⟨hw.deriv.smooth.const_smul _,hw.deriv.periodic.comp _⟩
  let A : ℂ →L[ℂ] EndC := (ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ ℂ²)
  let c₀ := ContinuousLinearMap.compLeftContinuous ℂ _ A (toCircle L c)
  let v₀ := toCircle L v
  let J : C(AddCircle L,ℂ²) := ⟨fun x ↦ c₀ x (v₀ x), c₀.continuous.clm_apply v₀.continuous⟩
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < L).ne'
  have he (s : ℝ) : J (s : AddCircle L) = b s • complexComponents (deriv y s) := by
    change (A (toCircle L c (s : AddCircle L))) (v₀ (s : AddCircle L)) = _
    rw [toCircle_apply hc hcp,toCircle_apply hv.smooth.continuous hv.periodic]
    have hd := (complexComponents.hasFDerivAt.comp_hasDerivAt s ((hy.smooth.differentiable (by simp)) s).hasDerivAt).deriv
    change c s • ((L : ℂ) • deriv w s) = _
    rw [hd,smul_smul,RCLike.real_smul_eq_coe_smul (K := ℂ)]
    congr 1
    dsimp [c]
    push_cast
    field_simp [hL]
  rw [toCircle_of_pointwise J he]
  change AddCircle.fourierCoeff (fun x ↦ c₀ x (v₀ x)) n = _
  rw [fourierCoeff_pointwise c₀ v₀ (summable_smooth_coeff (hv.smooth.of_le (by simp)) hv.periodic)]
  have hv₀ : v₀ = (L : ℂ) • toCircle L (deriv w) :=
    toCircle_of_pointwise _ fun s ↦ by rw [smul_apply,toCircle_apply hw.deriv.smooth.continuous hw.deriv.periodic]
  have hc₀ (j : ℤ) : AddCircle.fourierCoeff c₀ j = AddCircle.fourierCoeff (toCircle L c) j •
      ContinuousLinearMap.id ℂ ℂ² := coefficient_map A (toCircle L c) j
  have hvC (j : ℤ) : AddCircle.fourierCoeff v₀ j = (L : ℂ) • AddCircle.fourierCoeff (toCircle L (deriv w)) j := by
    rw [hv₀,← coefficient_apply,map_smul,coefficient_apply]
  apply tsum_congr
  intro j
  rw [hc₀,hvC,fourierCoeff_derivative hw,smul_apply,ContinuousLinearMap.id_apply]
  simp only [smul_smul]
  congr 1
  field_simp [hL]
  exact mul_comm _ _

omit [Fact (0 < L)] in
theorem rotSymbol_add (p p' q q' : ℝ) :
    rotSymbol (p+p') (q+q') = rotSymbol p q + rotSymbol p' q' := by
  unfold rotSymbol
  push_cast
  module

omit [Fact (0 < L)] in
theorem rotSymbol_smul (c p q : ℝ) : rotSymbol (c*p) (c*q) = c • rotSymbol p q := by
  change rotSymbol (c*p) (c*q) = (c : ℂ) • rotSymbol p q
  unfold rotSymbol
  push_cast
  module

end GPFilament.Coordinate
