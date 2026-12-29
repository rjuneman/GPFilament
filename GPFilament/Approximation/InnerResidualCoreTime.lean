/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerFieldAxisRate
public import GPFilament.Approximation.InnerFieldDirections
public import GPFilament.Approximation.InnerResidualCoreBounds
public import GPFilament.Approximation.InnerResidualTime
public import GPFilament.Approximation.InnerResidualTime

/-! # The weighted time derivative of the uncorrected exponent in the core -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open PhaseKernel ProfileUpdate SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem core_weighted_time {K : Set (ℝ × P)} {V : Set ℝ²}
    {a ε G A B : ℝ} {n : ℕ} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hε : 0 < ε) (ha : 0 < a) (_hG : 1 ≤ G) (hLog : |Real.log ε| ≤ G) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {κ : Family (ℝ × P)} {β : ℝ → ℝ × P → ℝ} {r : ℝ × (ℝ × P) → ℝ² → ℝ}
    (hβ : ContDiffOn ℝ ∞ (uncurry β) (uSet K))
    (hr : IsSymbol (n+1) (ε*A) 0 (uSet K) V r)
    (hβt : JetBound n (uSet K)
      (fun v ↦ a⁻¹ * fderivWithin ℝ (β v.1) K v.2 (1,0)) B)
    (he : ∀ v ∈ uSet K, ∀ y ∈ V, κ v y = Complex.I * ((β v.1 v.2 + r v y : ℝ) : ℂ))
    {σ : ℝ} (hσ : |σ| ≤ 2*ε) (hσa : σ*a = ε^2*|Real.log ε|) :
    IsSymbol n (‖Complex.ofRealCLM‖ * (G*B+2*A) * ε^2) 0 (uSet K) V
      (fun v y ↦ Complex.I * σ * paramDeriv K (1,0) κ v y) := by
  let S := uSet K
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  have hL : ‖L‖ = ‖Complex.ofRealCLM‖ := by simp [L,norm_smul]
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hvτ : ‖((1,0) : ℝ × P)‖ ≤ 1 := by simp [Prod.norm_def]
  have hεA : 0 ≤ ε*A := mul_nonneg hε.le hA
  have hr' := SymbolCalculus.linear L hS hV hr
  have hd := directional_symbol hK hV (mul_nonneg (norm_nonneg _) hεA) hvτ hr' .time
  simp only [Direction.normalCount,Nat.cast_zero,sub_zero] at hd
  let M : ℂ →L[ℝ] ℂ := (Complex.I * (σ:ℂ)) • ContinuousLinearMap.id ℝ ℂ
  have hm : ‖M‖ = |σ| := by simp [M,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hRem := SymbolCalculus.linear M hS hV hd
  have hRem' : IsSymbol n (‖Complex.ofRealCLM‖ * 2*A*ε^2) 0 S V (fun v y ↦ M (D K (1,0) .time (fun x z ↦ L (r x z)) v y)) := by
    refine hRem.mono le_rfl ?_
    rw [hm,hL]
    exact (mul_le_mul_of_nonneg_right hσ (mul_nonneg (norm_nonneg _) hεA)).trans_eq (by ring)
  let N : ℝ →L[ℝ] ℂ := ((-(ε^2*|Real.log ε|) : ℝ)) • Complex.ofRealCLM
  have hn : ‖N‖ = (ε^2*|Real.log ε|)*‖Complex.ofRealCLM‖ := by
    simp [N,norm_smul,Real.norm_eq_abs]
  have hAxis := parameter_envelope hS hV (hβt.clm N hS)
  have hAxis' : IsSymbol n (‖Complex.ofRealCLM‖ * G*B*ε^2) 0 S V (fun v _ ↦ N (a⁻¹ * fderivWithin ℝ (β v.1) K v.2 (1,0))) := Envelope.toSymbol
    (hAxis.mono (by
      intro y hy
      rw [hn,Real.rpow_zero,mul_one]
      calc
        _ ≤ (ε^2*G)*‖Complex.ofRealCLM‖*B := by gcongr
        _ = _ := by ring))
  have H := hAxis'.add hS hV hRem'
  refine symbol_congr (H.mono le_rfl (by ring_nf; rfl)) ?_
  intro z hz
  let f (v : ℝ × (ℝ × P)) (y : ℝ²) := L (β v.1 v.2)
  let g (v : ℝ × (ℝ × P)) (y : ℝ²) := L (r v y)
  have hf : Smooth K V f := L.contDiff.comp_contDiffOn
    (hβ.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1))
  have hg : Smooth K V g := hr'.smooth
  have hEq : EqOn (uncurry κ) (uncurry (f+g)) (S ×ˢ V) := by
    intro x hx
    change κ x.1 x.2 = L (β x.1.1 x.1.2) + L (r x.1 x.2)
    rw [← map_add]
    exact he x.1 hx.1 x.2 hx.2
  have h := (D_congr hV hEq (1,0) .time hz).trans (D_add hK hV hf hg hz.1 hz.2 (1,0) .time)
  have hB₀ : paramDeriv K (1,0) f z.1 z.2 = L (fderivWithin ℝ (β z.1.1) K z.1.2 (1,0)) := by
    have H₀ := hβ.comp (show ContDiffOn ℝ ∞ (fun v : ℝ × P ↦ (z.1.1,v)) K from by fun_prop)
      (fun v hv ↦ show (z.1.1,v) ∈ S from ⟨mem_univ _,hv⟩)
    have HD := L.hasFDerivAt.comp_hasFDerivWithinAt z.1.2
      ((H₀ z.1.2 hz.1.2).differentiableWithinAt (by simp)).hasFDerivWithinAt
    change _ = _
    exact congrArg (fun A : (ℝ × P) →L[ℝ] ℂ ↦ A (1,0))
      (HD.fderivWithin (hK z.1.2 hz.1.2))
  change N (a⁻¹ * fderivWithin ℝ (β z.1.1) K z.1.2 (1,0)) + M (paramDeriv K (1,0) g z.1 z.2) =
    Complex.I * ↑σ * paramDeriv K (1,0) κ z.1 z.2
  change paramDeriv K (1,0) κ z.1 z.2 = _ at h
  rw [h]
  simp only [D]
  rw [hB₀]
  change ((-(ε^2*|Real.log ε|) : ℝ) : ℂ) * (a⁻¹ * fderivWithin ℝ (β z.1.1) K z.1.2 (1,0) : ℝ) +
    Complex.I * ↑σ * paramDeriv K (1,0) g z.1 z.2 = _
  push_cast
  have he' : (σ : ℂ) * a = (ε : ℂ)^2 * (|Real.log ε| : ℝ) := by exact_mod_cast hσa
  rw [← he']
  field_simp [show (a:ℂ) ≠ 0 by exact_mod_cast ha.ne']
  simp only [L,FunLike.coe_smul,Pi.smul_apply,Complex.ofRealCLM_apply,smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem core_corrected_time_symbol {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {K : Set P} {V : Set ℝ²} {ε A B : ℝ} {n : ℕ} {T : TubeCoefficients P} {κ Ξ : Family P}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) (hε : 0 < ε) (hε' : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hσ : |T.σ| ≤ 2*ε) (hτ : ‖T.τ‖ ≤ 1)
    (hκ : Smooth K V κ) (hΞ : Smooth K V Ξ)
    (hDκ : IsSymbol n B 0 (uSet K) V (paramDeriv K T.τ κ))
    (hcut : IsSymbol (n+1) (ε*A) 0 (uSet K) V (cutPart Ξ))
    (hlog : IsSymbol (n+1) (ε*A) 0 (uSet K) V (logFamily w Ξ))
    (hW : IsSymbol n B 0 (uSet K) V (vortexFamily w)) :
    IsSymbol n (2*ε^2*A*(1+(2:ℝ)^n*(2*B+A))) 0 (uSet K) V
      (fun v y ↦ (stageResidual w T K κ Ξ v y-stageResidual w T K κ 0 v y) -
        (stageResidual w (withoutTime T) K κ Ξ v y-stageResidual w (withoutTime T) K κ 0 v y)) := by
  let S := uSet K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hεA : 0 ≤ ε*A := mul_nonneg hε.le hA
  have hcut' := hcut.mono (Nat.le_succ n) le_rfl
  have hd {f : Family P} (hf : IsSymbol (n+1) (ε*A) 0 S V f) :
      IsSymbol n (ε*A) 0 S V (paramDeriv K T.τ f) := by
    simpa only [Direction.normalCount,Nat.cast_zero,sub_zero,D] using
      directional_symbol hK hV hεA hτ hf .time
  have hsum := ((hd hcut).add hS hV (symbol_mul₀ hS hV hcut' hDκ)).add hS hV
    (symbol_mul₀ hS hV (hW.add hS hV hcut') (hd hlog))
  refine Envelope.toSymbol ((((Envelope.ofSymbol hsum).scalar hS hV (Complex.I*T.σ)).congr ?_).mono ?_)
  · intro z hz
    exact (corrected_time_difference hw hK hV T hκ hΞ hz.1 hz.2).symm
  · intro y hy
    simp only [norm_mul,Complex.norm_I,one_mul,Real.rpow_zero,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have hεA' : ε*A ≤ A := mul_le_of_le_one_left hA hε'
    calc
      _ ≤ (2*ε)*(ε*A+2^n*(ε*A)*B+2^n*(B+A)*(ε*A)) := by gcongr
      _ = _ := by ring

theorem inner_core_time_bound {w : ℝ → ℝ} {K : Set (ℝ × P)} {ρ ε R a G A C : ℝ} {n : ℕ}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ}
    (hK : UniqueDiffOn ℝ K) (hε : 0 < ε) (hε' : ε ≤ 1/2) (ha : 0 < a) (hR : 20 ≤ R)
    (hρ : ε*R ≤ ρ) (hρ₁ : ρ ≤ 1) (hG : 1 ≤ G) (hLog : |Real.log ε| ≤ G) (hA : 0 ≤ A)
    (ha' : a = 1 ∨ a = ε * |Real.log ε| / √2)
    (hβ : ContDiffOn ℝ ∞ (uncurry β) (uSet K))
    (hH : IsSymbol (n+1) (ε*A*G) 1 (uSet K) (ball 0 R)
      (fun v y ↦ phaseCutoff y*(Φ v.1 v.2 (ε • y)-β v.1 v.2)))
    (hRate : IsTubeSymbol n C ρ 0 1 K
      (fun s v z ↦ a⁻¹ * fderivWithin ℝ (Φ s · z) K v (1,0))) {σ : ℝ}
    (hσ : |σ| ≤ 2*ε) (hσ' : σ = 0 ∨ σ*a = ε^2*|Real.log ε|) :
    IsSymbol n (‖Complex.ofRealCLM‖ * (((6:ℝ)^n*max 0 C*3 + 12*A)*G^2+12*A*G) * ε^2)
      0 (uSet K) (ball 0 5)
      (fun v y ↦ Complex.I * σ * paramDeriv K (1,0) (innerExponent w ε R Φ β) v y) := by
  let S := uSet K
  let V := ball (0:ℝ²) 5
  let f (v : ℝ × (ℝ × P)) (y : ℝ²) :=
    phaseCutoff y*(Φ v.1 v.2 (ε • y)-β v.1 v.2)
  have he (s : ℝ) (v : ℝ × P) (hv : v ∈ K) (y : ℝ²) (hy : 2 ≤ ‖y‖) (hRy : ‖y‖ < R) :
      Φ s v (ε • y) = β s v + f (s,v) y := by
    have hc := LeadingProfile.cutoff_one hy
    simp only [f,hc,one_mul]
    ring
  have hAxis := physical_axis_rate (show ‖((1,0) : ℝ × P)‖ ≤ 1 by simp [Prod.norm_def])
    hK hε hR hρ hρ₁ hLog hG ha (time_scale_inverse_bound hε hε' ha') hβ hH hA he hRate
  have h₀ : 0 ≤ A*G := by positivity
  have hF : IsSymbol (n+1) (ε*(6*A*G)) 0 S V f := by
    have H := core_forget_order (show 0 ≤ ε*A*G by positivity)
      (restrict_normal hH isOpen_ball (ball_subset_ball (show 5 ≤ R by linarith)))
    rw [max_eq_left (by norm_num : (0:ℝ) ≤ 1),Real.rpow_one] at H
    exact H.mono le_rfl (by ring_nf; rfl)
  rcases hσ' with rfl | hs
  · have H := (Envelope.const (Q := ℝ × (ℝ × P)) (m := n) (S := S) (D := V) (0:ℂ)).congr
      (g := fun v y ↦ Complex.I * (0:ℝ) * paramDeriv K (1,0) (innerExponent w ε R Φ β) v y)
      (by intro z hz; simp)
    exact Envelope.toSymbol (H.mono (by intro y hy; simp only [norm_zero,Real.rpow_zero,mul_one]; positivity))
  · have H := core_weighted_time hK isOpen_ball hε ha hG hLog
      (show 0 ≤ 6*A*G by positivity) hAxis.nonneg hβ hF hAxis
      (κ := innerExponent w ε R Φ β) (by
        intro v hv y hy
        have hc := Matching.cutoff_one (show 0 < R/2 by linarith)
          (show ‖y‖ ≤ 7/8*(R/2) by linarith [mem_ball_zero_iff.mp hy])
        simp [innerExponent,f,hc]) hσ hs
    exact H.mono le_rfl (by ring_nf; rfl)

end GPFilament.InnerField
