/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldCutoffPhase
public import GPFilament.Approximation.InnerFieldFrameBounds
public import GPFilament.Inner.PhaseRateNormal

/-! # The bound for the scaled leading relative phase -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.InnerField

open LeadingProfile PhaseKernel SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem leadingPhase_symbol (n : ℕ) :
    ∃ B ≥ 0, ∀ {K : Set P} {ε R G A : ℝ} {k b : ℝ × P → ℝ²},
      UniqueDiffOn ℝ K → 0 < ε → 20 ≤ R → ε*R ≤ 1 → 1 ≤ G → |Real.log ε| ≤ G →
      0 ≤ A → JetBound n (univ ×ˢ K) k A → JetBound n (univ ×ˢ K) b (A*G) →
      IsSymbol n (B*A*ε*G) 1 (univ ×ˢ K) (ball 0 R)
        (fun v y ↦ ε*leadingPhase (k v) (b v) y) := by
  obtain ⟨C,hC⟩ := PhaseRate.normal_coordinates (Q := P) n (ρ := 1) le_rfl
  obtain ⟨J,hJ⟩ := PhaseRate.log_symbol (Q := P) n (ρ := 1) le_rfl
  obtain ⟨D,hD,hCut⟩ := phaseCutoff_envelope (P := ℝ × P) n
  let L : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ := innerSL ℝ
  let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let t : ℝ := ‖M‖*2^n
  let u : ℝ := ‖L‖*2^n
  let H : ℝ := (6:ℝ)^n*max 0 C
  let J' : ℝ := (6:ℝ)^n*(max 0 J)*3+1
  let B := t*D*(t*(1/2)*(u*H + t*u*‖rotation‖*H*J'))
  have hB : 0 ≤ B := by unfold B t u H J'; positivity
  refine ⟨B,hB,?_⟩
  intro K ε R G A k b hK hε hR hεR hG hlog hA hk hb
  let S : Set (ℝ × P) := univ ×ˢ K
  let U := ball (0:ℝ²) 1
  let V := {y : ℝ² | 1/2 < ‖y‖ ∧ ‖y‖ < R}
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hVr (y : ℝ²) (hy : y ∈ V) : ε*‖y‖ < 1 :=
    (mul_lt_mul_of_pos_left hy.2 hε).trans_le hεR
  have hN := scaled_tube_envelope (D := V) hK hV hε (fun _ hy ↦ hy.1.le) hVr hC
  have hN' : Envelope n S V (fun _ y ↦ ε • y) (fun y ↦ H*ε*scale y) := hN.mono (by
    intro y hy
    simp only [zpow_one,pow_zero,mul_one,norm_smul,Real.norm_of_nonneg hε.le,H,mul_assoc]
    have hn : ‖y‖ ≤ scale y := le_add_of_nonneg_left zero_le_one
    gcongr
    exact le_max_right _ _)
  have hL₁ := scaled_tube_envelope (D := V) hK hV hε (fun _ hy ↦ hy.1.le) hVr hJ
  have hL₂ := hL₁.add hS hV (Envelope.const (Q := ℝ × P) (m := n) (S := S) (D := V) (-Real.log ε))
  have hL' : Envelope n S V (fun _ y ↦ Real.log ‖y‖) (fun _ ↦ J'*G) := by
    refine (hL₂.congr ?_).mono ?_
    · intro z hz
      change Real.log ‖ε • z.2‖ + -Real.log ε = Real.log ‖z.2‖
      have hz₀ : ‖z.2‖ ≠ 0 := by linarith [hz.2.1]
      rw [norm_smul,Real.norm_of_nonneg hε.le,Real.log_mul hε.ne' hz₀]
      ring
    · intro y hy
      simp only [zpow_zero,mul_one,pow_one,norm_smul,Real.norm_of_nonneg hε.le,Real.norm_eq_abs,abs_neg]
      calc
        _ ≤ (6:ℝ)^n*(max 0 J*(3*G))+G := by
          have hr := scaled_log_bound hε hG hlog hy.1.le (hVr _ hy).le
          have hM : 0 ≤ max 0 J := le_max_left _ _
          gcongr
          exact le_max_right _ _
        _ = _ := by unfold J'; ring
  have heK := parameter_envelope hS hV (hk.clm rotation hS)
  have heB := parameter_envelope hS hV hb
  have hb' := Envelope.bilinear hS hV L heB hN'
  have hk' := Envelope.bilinear hS hV L heK hN'
  have hprod := Envelope.bilinear hS hV M hk' hL'
  have hneg := hprod.linear hS hV (-(ContinuousLinearMap.id ℝ ℝ))
  have hsum := hb'.add hS hV hneg
  have hhalf := Envelope.bilinear hS hV M
    (Envelope.const (Q := ℝ × P) (m := n) (S := S) (D := V) (1/2:ℝ)) hsum
  have hResult := Envelope.bilinear hS hV M (hCut hS hV) hhalf
  let f (v : ℝ × P) (y : ℝ²) := ε * leadingPhase (k v) (b v) y
  have HV : IsSymbol n (B*A*ε*G) 1 S V f := Envelope.toSymbol
    ((hResult.congr (g := f) (by
      intro z hz
      change phaseCutoff z.2 * (1/2 * (⟪b z.1,ε • z.2⟫_ℝ +
        -(⟪rotation (k z.1),ε • z.2⟫_ℝ * Real.log ‖z.2‖))) = _
      simp only [f,leadingPhase,real_inner_smul_right]
      change _ = ε*(phaseCutoff z.2*(1/2*(⟪b z.1,z.2⟫_ℝ - ⟪rotation (k z.1),z.2⟫_ℝ * Real.log ‖z.2‖)))
      ring)).mono (by
        intro y hy
        simp only [B,H,J',t,u,Real.rpow_one,norm_neg,ContinuousLinearMap.norm_id,one_mul,
          Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
        ring_nf
        rfl))
  have HU : IsSymbol n (B*A*ε*G) 1 S U f := by
    have H := (Envelope.const (Q := ℝ × P) (m := n) (S := S) (D := U) (0:ℝ)).congr
      (g := f) (by
        intro z hz
        change 0 = ε * leadingPhase _ _ _
        simp [leadingPhase,cutoff_zero (mem_ball_zero_iff.mp hz.2).le])
    exact Envelope.toSymbol (H.mono (by intro y hy; rw [norm_zero]; positivity [scale_pos y]))
  apply restrict_normal (union_normal HU HV isOpen_ball hV) isOpen_ball
  intro y hy
  by_cases h : ‖y‖ < 1
  · exact Or.inl (mem_ball_zero_iff.mpr h)
  · exact Or.inr ⟨by linarith [le_of_not_gt h],mem_ball_zero_iff.mp hy⟩

end GPFilament.InnerField
