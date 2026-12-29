/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCoarse
public import GPFilament.Approximation.InnerResidualDefect
public import GPFilament.Approximation.TubeOperatorModel

/-! # The stage residual estimate when the enlarged stage budget is large -/

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.InnerField

open LeadingProfile WaveResidual ProfileUpdate SymbolCalculus PhaseKernel TubeOperator

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem large_inner_stage {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (M : ℕ → ℝ) (n : ℕ) (Z : ℝ) :
    ∃ B ≥ 0, ∀ {ε a R R₁ G H : ℝ} {K : Set (ℝ × P)} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {κ Ξ : Family (ℝ × P)} {𝒯 : TubeCoefficients (ℝ × P)},
      IsStageScale G ε R K → ε ≤ 1 → R ≤ R₁ → ε*R ≤ 1 → |Real.log ε| ≤ G →
      G ≤ H → 1 ≤ ε*H → IsTubeFamily L (n+4) M m K lam γ e₁ e₂ →
      IsBoundedFamily (n+4) M K (timeVelocity a K γ) →
      IsSmallOperator n H ε K R 𝒯 → IsSmallBackground w (n+2) H ε K R κ Ξ →
      (∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) R, |(κ v y+logPart w (Ξ v) y).re| ≤ Z) →
      IsFieldSymbol w n (B*ε^2*H^(n+10)) (-2) 0 (uSet K) R (fun v y ↦
        stageResidual w 𝒯 K κ Ξ v y - Complex.I*ε*fderiv ℝ (vortex w) y
          (curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2) (timeVelocity a K γ · v.2) v.1)) := by
  obtain ⟨B,hB,hRes⟩ := coarse_stage_from_background (P := ℝ × P) hw n Z
  obtain ⟨C,hC,hDefect⟩ := curveDefect_jetBound (P := ℝ × P) (L := L) hw hm M n
  obtain ⟨D,hD,hGrad⟩ := vortex_direction_family (P := ℝ × P) hw n
  obtain ⟨J,hJ,hConvert⟩ := global_symbol_to_field (P := ℝ × P) hw n
  let E := B+D*C
  have hE : 0 ≤ E := by unfold E; positivity
  refine ⟨4*J*E,by positivity,?_⟩
  intro ε a R R₁ G H K lam γ e₁ e₂ κ Ξ T hs hε' hRR₁ hεR hLog hGH hLarge hTube hVel hT hBg hZ
  obtain ⟨hG,hε,_,hR,hεR',_,_⟩ := hs.scales
  let S := uSet K
  let V := ball (0:ℝ²) R
  let d (v : ℝ × (ℝ × P)) :=
    curveDefect w L (lam v.2) ε R₁ (γ · v.2) (e₁ · v.2) (e₂ · v.2)
      (timeVelocity a K γ · v.2) v.1
  let F : Family (ℝ × P) := fun v y ↦ stageResidual w T K κ Ξ v y - Complex.I*ε*fderiv ℝ (vortex w) y (d v)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hs.unique
  have hV : IsOpen V := isOpen_ball
  have hH := hG.trans hGH
  have hR₀ : 0 < R := by linarith
  have hR' : 5 ≤ R := by linarith
  have h := hRes hs.unique hε hε' hR (hεR'.trans hGH) hH hH hT hBg hZ
  have hd := hDefect hs.convex hs.unique hTube hVel hε (show 8 ≤ R₁ by linarith) hG hLog
  have hGrad' := symbol_nonpositive_order (show 0 ≤ D*(C*G) by positivity)
    (by norm_num : (-1:ℝ) ≤ 0) (hGrad (R := R) hs.unique hd)
  have hd' : IsSymbol n (D*C*H) 0 S V (fun v y ↦ -(Complex.I*ε)*fderiv ℝ (vortex w) y (d v)) := by
    refine Envelope.toSymbol (((Envelope.ofSymbol hGrad').scalar hS hV (-(Complex.I*ε))).mono ?_)
    intro y hy
    simp only [norm_neg,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hε.le,Real.rpow_zero,mul_one]
    calc
      _ ≤ 1*(D*(C*H)) := by gcongr
      _ = _ := by ring
  have hF : IsSymbol n (E*H^(n+6)) 0 S V F := by
    refine symbol_congr ((h.add hS hV hd').mono le_rfl ?_) ?_
    · have hH' : H ≤ H^(n+6) := le_self_pow₀ hH (by omega)
      calc
        _ ≤ B*H^(n+6)+D*C*H^(n+6) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left hH' (by positivity))
          rw [show n+6 = 3+(n+3) by omega,pow_add]
          exact le_of_eq (by ring)
        _ = _ := by unfold E; ring
    · intro z hz
      simp only [uncurry,F,sub_eq_add_neg,neg_mul]
  have H' := large_regime_field_bound hε hε' hR₀ hεR hLarge
    (show 0 ≤ J*(E*H^(n+6)) by positivity) (hConvert hs.unique hR' (by positivity) hF)
  have hEq : 4*(J*(E*H^(n+6)))*ε^2*H^4 = (4*J*E)*ε^2*H^(n+10) := by
    rw [show n+10 = (n+6)+4 by omega,pow_add]
    ring
  rw [hEq] at H'
  exact H'

end GPFilament.InnerField
