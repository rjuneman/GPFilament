/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualModulus
public import GPFilament.Approximation.InnerFieldGlobalSymbols
public import GPFilament.Approximation.InnerResidualExteriorAmplitude
public import GPFilament.Approximation.UpdateAnalytic

/-! # The potential error from the matching modulus -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem modulus_potential_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) {H : ℝ} (_hH : 0 ≤ H) :
    ∃ B ≥ 0, ∀ {K : Set P} {R A : ℝ} {μ : ℝ² → ℝ}, UniqueDiffOn ℝ K → 5 ≤ R → 0 ≤ A →
      (∀ y ∈ exteriorDisc R, |μ y| ≤ H) →
      IsSymbol n A 0 (uSet K) (exteriorDisc R) (fun _ y ↦ μ y) →
      IsSymbol n (B*A*(max 1 (2*A))^n) 0 (uSet K) (exteriorDisc R)
        (fun _ y ↦ (Real.exp (2*μ y) - 1) * ‖vortex w y‖^2) := by
  obtain ⟨C,hC,hExp⟩ := compact_symbol_map (Q := ℝ × P) expOne_smooth n (2*H)
  obtain ⟨D,hD,hVortex⟩ := vortex_family_symbol (P := P) hw n
  let I : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  let mul : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let c := ‖mul‖*(2:ℝ)^n
  let B := c*c*2*C*(‖I‖*(2:ℝ)^n*D*D)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨B,by unfold B; positivity,?_⟩
  intro K R A μ hK hR hA hVal hμ
  let S := uSet K
  let V := exteriorDisc R
  let E := max 1 (2*A)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV := exteriorDisc_open R
  have h₂ : IsSymbol n (2*A) 0 S V (fun _ y ↦ 2*μ y) :=
    TubeOperator.symbol_scale hS hV hμ (by norm_num)
  have ha := hExp hS hV (le_max_left _ _) (h₂.mono le_rfl (le_max_right _ _)) (fun v hv y hy ↦ by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hVal y hy) (by norm_num))
  have hA' := Envelope.bilinear hS hV mul (Envelope.ofSymbol h₂) (Envelope.ofSymbol ha)
  have hW := Envelope.ofSymbol (restrict_normal (hVortex hK) hV (exteriorDisc_subset R))
  have hW' := Envelope.bilinear hS hV I hW hW
  have H := Envelope.bilinear hS hV mul hA' hW'
  refine Envelope.toSymbol ((H.congr ?_).mono ?_)
  · intro z hz
    change (2*μ z.2*expOne (2*μ z.2)) * ⟪GLSolvability.vortex w z.2,GLSolvability.vortex w z.2⟫_ℝ = _
    rw [expOne_mul,real_inner_self_eq_norm_sq,vortex_eq]
    rfl
  · intro y hy
    simp only [Real.rpow_zero,mul_one]
    unfold B c
    ring_nf
    rfl

end GPFilament.InnerField
