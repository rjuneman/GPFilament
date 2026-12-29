/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualLeadingTail
public import GPFilament.Approximation.InnerResidualTubeModel
public import GPFilament.Approximation.InnerResidualExteriorAmplitude
public import GPFilament.Phase.IntegratedRest

/-! # The radial amplitude term of the exterior residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus PhaseKernel TubeOperator LeadingProfile

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem radial_tail_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w) {m A : ℝ} (hm : 0 < m)
    (n : ℕ) {L : ℝ} [Fact (0 < L)] (M : ℕ → ℝ) :
    ∃ B ≥ 0, ∀ {K : Set (ℝ × P)} {ε R G a : ℝ} {lam : ℝ × P → ℝ}
      {γ e₁ e₂ : ℝ → ℝ × P → ℝ³} {N : ℕ},
      Convex ℝ K → UniqueDiffOn ℝ K → IsTubeFamily L N M m K lam γ e₁ e₂ → n+4 ≤ N →
      0 < ε → ε ≤ 1/2 → ε*R ≤ 1 → 20 ≤ R → 1 ≤ G → |Real.log ε| ≤ G → Real.log R ≤ G →
      let u := sample a K γ e₁ e₂
      JetBound n (univ ×ˢ K) u A →
      (∀ v ∈ univ ×ˢ K, m ≤ ‖tangent (u v)‖) →
      (∀ v ∈ univ ×ˢ K, ∀ y ∈ ball (0:ℝ²) R, 1/2 ≤ factor (u v) (ε • y)) →
      IsSymbol n (B*ε^2) (-2) (univ ×ˢ K) (exteriorDisc R)
        (fun v y ↦
          let k := frameCurvature lam γ e₁ e₂ v
          ε * (deriv w ‖y‖ / w ‖y‖) *
            ((tubeFactor (lam v.2) (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y))⁻¹-1) *
            ⟪k,‖y‖⁻¹ • y⟫_ℝ) := by
  let Q := ℝ × (ℝ × P)
  let B₀ := max 2 A
  let F (z : Inputs) := (factor z.1 z.2.1)⁻¹ * ∑ j : Fin 2, TubeOperator.curvature z.1 j * z.2.2.1 j
  have hF : ContDiffOn ℝ ∞ F modelDomain := by
    refine (model_factor_smooth.inv (fun p hp ↦ hp.2.ne')).mul ?_
    simp only [Fin.sum_univ_two]
    exact ((model_curvature_smooth 0).mul (by fun_prop)).add
      ((model_curvature_smooth 1).mul (by fun_prop))
  obtain ⟨C,hC,hModel⟩ := modelSymbol (Q := Q) hF n 1 hm (le_max_left _ _ : 2 ≤ B₀)
  obtain ⟨D,hD,hProf⟩ := radial_fixed (Q := Q) (m := n) (p := -3)
    (by norm_num) (profile_deriv_ratio_order hw n).1 (profile_deriv_ratio_order hw n)
  obtain ⟨E,hE,hFrame⟩ := frame_bounds (P := ℝ × P) (L := L) hm n M
  obtain ⟨J,hJ,hUnit⟩ := unitNormal_exterior_symbol (Q := ℝ × P) n
  let I : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ := innerSL ℝ
  let M' : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let t := ‖M'‖*(2:ℝ)^n
  let B := t*t*C*D*(‖I‖*(2:ℝ)^n*E*J)
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨B,by unfold B; positivity,?_⟩
  intro K ε R G a lam γ e₁ e₂ N hK hKu hTube hN hε hε' hεR hR hG hLog hLogR
  dsimp only
  intro hu hSpeed hFactor
  let S : Set Q := univ ×ˢ K
  let V := exteriorDisc R
  let u := sample a K γ e₁ e₂
  let k := frameCurvature lam γ e₁ e₂
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hKu
  have hV := exteriorDisc_open R
  have h := hModel hS (hu.mono (le_max_right _ _)) hε hε' hεR le_rfl
    (r := 0) (l := 0) (a := 0) (by simp) (by simp) (by simp) hSpeed hFactor
    (by
      intro z r
      have he (j : Fin 2) : (r • z.2.2.1 : ℝ²) j = r * z.2.2.1 j := rfl
      simp only [F,pow_one,he,Fin.sum_univ_two]
      change _ = r * _
      ring)
  have h' := (restrict_normal h hV (exteriorDisc_subset R))
  have hk := (hFrame hK hKu (PhaseKernel.IsTubeFamily.of_le hTube hN) hε hG hLog).1
  have hY := hUnit hKu hR hG hLogR
  have hI := Envelope.bilinear hS hV I (parameter_envelope hS hV hk) (Envelope.ofSymbol hY)
  have hD' := Envelope.ofSymbol (hProf hS hV (fun y hy ↦ (by norm_num : (1:ℝ) ≤ 3).trans hy.1.le))
  have H := Envelope.bilinear hS hV M' (Envelope.bilinear hS hV M' hD' (Envelope.ofSymbol h')) hI
  let l : ℝ →L[ℝ] ℝ := (ε^2) • ContinuousLinearMap.id ℝ ℝ
  refine Envelope.toSymbol (((H.linear hS hV l).congr ?_).mono ?_)
  · intro z hz
    let x := z.1
    let y := z.2
    have Hk := (sample_frame_drift (a := a) hTube hz.1).1
    have hInner (y : ℝ²) : ⟪k x,y⟫_ℝ = ∑ j : Fin 2, TubeOperator.curvature (u x) j * y j := by
      change ⟪frameCurvature lam γ e₁ e₂ z.1,y⟫_ℝ = _
      rw [← Hk]
      simp [residual_inner_plane,Fin.sum_univ_two,u,x]
    have hFactorEq :
        tubeFactor (lam x.2) (γ · x.2) (e₁ · x.2) (e₂ · x.2) x.1 (ε • y) =
          factor (u x) (ε • y) := by
      change 1 - ⟪k x, ε • y⟫_ℝ = _
      rw [hInner]
      rfl
    have hf₀ : factor (u x) (ε • y) ≠ 0 :=
      ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le (hFactor x hz.1 y (exteriorDisc_subset R hz.2)))
    have hId : (factor (u x) (ε • y))⁻¹-1 =
        ε * ((factor (u x) (ε • y))⁻¹ * ∑ j : Fin 2, TubeOperator.curvature (u x) j * y j) := by
      field_simp [hf₀]
      rw [factor]
      simp only [Fin.sum_univ_two,PiLp.smul_apply,smul_eq_mul]
      ring
    simp only [uncurry]
    rw [hFactorEq,hId]
    change ε^2 * ((deriv w ‖y‖ / w ‖y‖) *
      ((factor (u x) (ε • y))⁻¹ * ∑ j, TubeOperator.curvature (u x) j * y j) * ⟪k x,‖y‖⁻¹ • y⟫_ℝ) = _
    ring
  · intro y hy
    simp only [l,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ε),ContinuousLinearMap.norm_id,
      mul_one,Real.rpow_zero,Nat.cast_one,Real.rpow_one]
    rw [show (-2:ℝ) = -3 + 1 by norm_num,Real.rpow_add (scale_pos y),Real.rpow_one]
    unfold B t
    ring_nf
    rfl

end GPFilament.InnerField
