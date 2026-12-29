/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldSymbol
public import GPFilament.Approximation.TubeOperatorExpansion
public import GPFilament.Approximation.WaveResidualVortex

/-! # Phase and amplitude bounds for a directional derivative of the vortex -/

@[expose] public noncomputable section

open Set Function Metric
open scoped ContDiff

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem vortex_derivative_psi {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²} (hy : y ≠ 0)
    (X : ℝ²) :
    psi w (fun z ↦ Complex.I * fderiv ℝ (vortex w) z X) y =
      ∑ i : Fin 2, (X i : ℂ)*vortexLogDerivative w i y := by
  have hn := hw.toGL.vortex_ne_zero hy
  rw [psi,TubeOperator.fderiv_coordinates]
  simp only [vortexLogDerivative,Finset.mul_sum,Finset.sum_div,Complex.real_smul]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [Complex.I_ne_zero,hn]
  rw [vortex_eq]

theorem vortex_derivative_symbols {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) :
    ∃ B ≥ 0, ∀ {S : Set Q} {D : Set ℝ²}, UniqueDiffOn ℝ S → IsOpen D →
      (∀ y ∈ D, 3 < ‖y‖) → ∀ {A p : ℝ} {X : Q → ℝ² → ℝ²}, 0 ≤ A →
      IsSymbol n A p S D X →
      IsSymbol n (B*A) (p-3) S D
        (fun v y ↦ (psi w (fun z ↦ Complex.I * fderiv ℝ (vortex w) z (X v z)) y).re) ∧
      IsSymbol n (B*A) (p-1) S D
        (fun v y ↦ (psi w (fun z ↦ Complex.I * fderiv ℝ (vortex w) z (X v z)) y).im) := by
  obtain ⟨C,hC,hLog⟩ := vortex_log_jets (Q := Q) hw n
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let B := 2*‖L‖*(2:ℝ)^n*C*max ‖Complex.reCLM‖ ‖Complex.imCLM‖
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro S D hS hD hR A p X hA hX
  have hProj (i : Fin 2) : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa using (PiLp.norm_apply_le x i)
  have he {v : Q} {y : ℝ²} (hy : y ∈ D) :
      psi w (fun z ↦ Complex.I * fderiv ℝ (vortex w) z (X v z)) y =
        ∑ i : Fin 2, (X v y i : ℂ)*vortexLogDerivative w i y := by
    exact vortex_derivative_psi hw (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3).trans (hR y hy))) _
  have bound (π : ℂ →L[ℝ] ℝ) (hπ : ‖π‖ ≤ max ‖Complex.reCLM‖ ‖Complex.imCLM‖)
      {k : ℝ} (Y : Fin 2 → ℝ² → ℂ) (hY : ∀ i, IsSymbol n C k S D (fun _ y ↦ Y i y)) :
      IsSymbol n (B*A) (p+k) S D (fun v y ↦ ∑ i : Fin 2, X v y i * π (Y i y)) := by
    have H := Envelope.sum (Finset.univ : Finset (Fin 2)) hS hD (fun i _ ↦
      Envelope.bilinear hS hD L (Envelope.ofSymbol
        ((SymbolCalculus.linear (EuclideanSpace.proj (𝕜 := ℝ) i) hS hD hX).mono le_rfl
          (mul_le_of_le_one_left hA (hProj i)))) ((Envelope.ofSymbol (hY i)).linear hS hD π))
    refine Envelope.toSymbol (H.mono ?_)
    intro y hy
    rw [Fin.sum_univ_two,← two_mul,Real.rpow_add (scale_pos y)]
    calc
      _ = (2*‖L‖*2^n*C*‖π‖)*A*(scale y^p*scale y^k) := by ring
      _ ≤ _ := by
        unfold B
        gcongr; positivity [scale_pos y]
  constructor
  · have H := bound Complex.reCLM (le_max_left _ _) (fun i y ↦ ((vortexLogDerivative w i y).re : ℂ))
      (fun i ↦ (hLog hS hD hR i).2)
    rw [show p + -3 = p-3 by ring] at H
    exact symbol_congr H (by
      intro z hz
      change ∑ i : Fin 2, X z.1 z.2 i * (vortexLogDerivative w i z.2).re = (psi w (fun y ↦ Complex.I * fderiv ℝ (vortex w) y (X z.1 y)) z.2).re
      rw [he hz.2,Fin.sum_univ_two,Fin.sum_univ_two]
      simp)
  · have H := bound Complex.imCLM (le_max_right _ _) (vortexLogDerivative w) (fun i ↦ (hLog hS hD hR i).1)
    rw [show p + -1 = p-1 by ring] at H
    exact symbol_congr H (by
      intro z hz
      change ∑ i : Fin 2, X z.1 z.2 i * (vortexLogDerivative w i z.2).im = (psi w (fun y ↦ Complex.I * fderiv ℝ (vortex w) y (X z.1 y)) z.2).im
      rw [he hz.2,Fin.sum_univ_two,Fin.sum_univ_two]
      simp)

end GPFilament.InnerField
