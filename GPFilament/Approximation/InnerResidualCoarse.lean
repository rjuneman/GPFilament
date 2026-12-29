/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCoarseOperator
public import GPFilament.Approximation.InnerResidualLargeRegime

/-! # A polynomial bound for a normalized stage residual -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace ContDiff

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem coarse_stage_residual {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (H : ℝ) :
    ∃ C ≥ 0, ∀ {K : Set P} {ε R G A : ℝ} {T : TubeCoefficients P} {κ f : Family P},
      UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1 → ε*(1+R) ≤ G → 1 ≤ G → 1 ≤ A →
      IsSmallOperator n G ε K R T →
      Smooth K (ball 0 R) κ → Smooth K (ball 0 R) f →
      let h := vortexFamily w + cutPart f
      let μ := κ + logFamily w f
      IsSymbol (n+2) A 0 (uSet K) (ball 0 R) h →
      IsSymbol n A 0 (uSet K) (ball 0 R) (fun v y ↦ (μ v y).re) →
      (∀ i, IsSymbol (n+1) A 0 (uSet K) (ball 0 R) (D K T.τ i μ)) →
      (∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) R, |(μ v y).re| ≤ H) →
      IsSymbol n (C*G^3*A^(n+3)) 0 (uSet K) (ball 0 R) (stageResidual w T K κ f) := by
  obtain ⟨E,hE,hExp⟩ := compact_symbol_map (Q := ℝ × P)
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id) :
      ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (2*t))) n H
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := innerSL ℝ
  let M : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let c : ℝ := (2:ℝ)^n
  let j := 11*c+4
  let b := 7*c*c+2*c
  let p := ‖M‖*c*E*(‖L‖*c)
  let C := j+2*b+c*(j+b)+c*(1+p)
  have hc : 0 ≤ c := by unfold c; positivity
  have hj : 0 ≤ j := by unfold j; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro K ε R G A T κ f hK hε hε' hεR hG hA hT hκ hf
  dsimp only
  intro hh hReal hμ₁ hVal
  let S := uSet K
  let V := ball (0:ℝ²) R
  let h := vortexFamily w + cutPart f
  let μ := κ + logFamily w f
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := isOpen_ball
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hG₁ : 1 ≤ G^3 := one_le_pow₀ hG
  have h' := (show IsSymbol (n+2) A 0 S V h from hh).mono (show n ≤ n+2 by omega) le_rfl
  have ⟨h₁,h₂⟩ := coarse_directions hK hV hT.time.2 hA₀ hh
  have μ₁ (i : Direction) := (hμ₁ i).mono (Nat.le_succ n) le_rfl
  have μ₂ (i j : Direction) := symbol_nonpositive_order hA₀ (sub_nonpos.mpr (Nat.cast_nonneg _))
    (directional_symbol hK hV hA₀ hT.time.2 (hμ₁ j) i)
  have ⟨hop,hg⟩ := coarse_operator_action hK hε hε' hεR hG hT hA₀ h₁ h₂ μ₁
  have ⟨hμop,hg'⟩ := coarse_operator_action hK hε hε' hεR hG hT hA₀ μ₁ μ₂ h₁
  have ⟨_,hgg⟩ := coarse_operator_action hK hε hε' hεR hG hT hA₀ μ₁ μ₂ μ₁
  have hE' := hExp hS hV hA hReal (fun v hv y hy ↦ by
    simpa only [Real.norm_eq_abs] using hVal v hv y hy)
  have hNorm := Envelope.bilinear hS hV L (Envelope.ofSymbol h') (Envelope.ofSymbol h')
  have hPot := (Envelope.const (Q := ℝ × P) (m := n) (S := S) (D := V) (1:ℝ)).add hS hV
    ((Envelope.bilinear hS hV M (Envelope.ofSymbol hE') hNorm).linear hS hV
      (-(ContinuousLinearMap.id ℝ ℝ)))
  have hePot : IsSymbol n (c*(1+p*A^(n+2))*A) 0 S V (fun v y ↦ potential (h v y) (μ v y)) := by
    refine Envelope.toSymbol ((((hPot.ofReal hS hV).mul hS hV (Envelope.ofSymbol h')).congr ?_).mono ?_)
    · intro z hz
      change ((1 + -(Real.exp (2*(μ z.1 z.2).re)*⟪h z.1 z.2,h z.1 z.2⟫_ℝ) : ℝ) : ℂ) * h z.1 z.2 =
        potential (h z.1 z.2) (μ z.1 z.2)
      rw [real_inner_self_eq_norm_sq,← sub_eq_add_neg]
      rfl
    · intro y hy
      simp only [Real.rpow_zero,mul_one,norm_one,norm_neg,ContinuousLinearMap.norm_id,one_mul]
      unfold p c
      rw [pow_add]
      ring_nf
      rfl
  have H' := (((hop.add hS hV hg).add hS hV hg').add hS hV
    (symbol_mul₀ hS hV (hμop.add hS hV hgg) h')).add hS hV hePot
  refine symbol_congr (H'.mono le_rfl ?_) ?_
  · have H₁ : 11*c*G^3+4 ≤ j*G^3 := by unfold j; nlinarith
    have H₂ : 7*(4:ℝ)^n*G^3+2*c ≤ b*G^3 := by
      unfold b
      rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
      change 7*(c*c)*G^3+2*c ≤ _
      nlinarith
    change (11*c*G^3+4)*A + (7*(4:ℝ)^n*G^3+2*c)*A^2 +
      (7*(4:ℝ)^n*G^3+2*c)*A^2 + c*((11*c*G^3+4)*A +
      (7*(4:ℝ)^n*G^3+2*c)*A^2)*A + c*(1+p*A^(n+2))*A ≤ _
    have h₁a : A ≤ A^(n+3) := le_self_pow₀ hA (by omega)
    have h₂a : A^2 ≤ A^(n+3) := pow_le_pow_right₀ hA (by omega)
    have h₃a : A^3 ≤ A^(n+3) := pow_le_pow_right₀ hA (by omega)
    have hAa : 1 ≤ A^(n+2) := one_le_pow₀ hA
    calc
      _ ≤ j*G^3*A+b*G^3*A^2+b*G^3*A^2+c*(j*G^3*A+b*G^3*A^2)*A +
          c*(A^(n+2)+p*A^(n+2))*A := by gcongr
      _ = G^3*(j*A+2*b*A^2+c*(j*A^2+b*A^3))+c*(1+p)*A^(n+3) := by
        rw [show n+3 = (n+2)+1 by omega,pow_succ]
        ring
      _ ≤ G^3*(j*A^(n+3)+2*b*A^(n+3)+c*(j*A^(n+3)+b*A^(n+3))) +
          G^3*(c*(1+p)*A^(n+3)) := by
            apply add_le_add
            · gcongr
            · exact le_mul_of_one_le_left (by positivity) hG₁
      _ = _ := by unfold C; ring
  · intro z hz
    rw [show uncurry (stageResidual w T K κ f) z = residualForm T K μ h z.1 z.2 from
      stageResidual_eq hw hK hV hκ hf hz.1 hz.2]
    simp only [uncurry,residualForm,symGamma]
    ring

theorem coarse_stage_from_background {w : ℝ → ℝ} (hw : IsVortexProfile w) (n : ℕ) (H : ℝ) :
    ∃ C ≥ 0, ∀ {K : Set P} {ε R G A : ℝ} {T : TubeCoefficients P} {κ f : Family P},
      UniqueDiffOn ℝ K → 0 < ε → ε ≤ 1 → 20 ≤ R → ε*(1+R) ≤ G → 1 ≤ G → 1 ≤ A →
      IsSmallOperator n G ε K R T → IsSmallBackground w (n+2) A ε K R κ f →
      (∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) R, |(κ v y + logPart w (f v) y).re| ≤ H) →
      IsSymbol n (C*G^3*A^(n+3)) 0 (uSet K) (ball 0 R) (stageResidual w T K κ f) := by
  obtain ⟨B,hB,h⟩ := coarse_stage_residual (P := P) hw n H
  obtain ⟨C,hC,hΞ⟩ := complex_field_symbol (P := P) hw (n+2)
  obtain ⟨J,hJ,hParts⟩ := correction_parts_symbol (P := P) hw (n+2)
  obtain ⟨W,hW,hVortex⟩ := vortex_family_symbol (P := P) hw (n+2)
  let BB := 1+W+J*C
  have hD : 1 ≤ BB := by unfold BB; nlinarith
  refine ⟨B*BB^(n+3),by positivity,?_⟩
  intro K ε R G A T κ f hK hε hε' hR hεR hG hA hT hBkg hVal
  let S := uSet K
  let V := ball (0:ℝ²) R
  let μ : Family P := κ + logFamily w f
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := isOpen_ball
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hCA : C*(ε*A) ≤ C*A := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hA₀ hε') hC
  have hf := (hΞ hK (show 5 ≤ R by linarith) (mul_nonneg hε.le hA₀) hBkg.correction).mono le_rfl hCA
  obtain ⟨hc,hl⟩ := hParts hK (show 5 ≤ R by linarith) (mul_nonneg hC hA₀) hf
  have hF := (hVortex hK).add hS hV hc
  have hF' := hF.mono le_rfl (show W+J*(C*A) ≤ BB*A by
    have H := le_mul_of_one_le_right hW hA
    unfold BB
    nlinarith)
  have hil (i : Direction) : IsSymbol (n+1) (J*(C*A)) 0 S V (D K T.τ i (logFamily w f)) :=
    symbol_nonpositive_order (by positivity) (sub_nonpos.mpr (Nat.cast_nonneg _))
      (directional_symbol hK hV (by positivity) hT.time.2 hl i)
  have hik (i : Direction) : IsSymbol (n+1) A 0 S V (D K T.τ i κ) := by
    cases i with
    | along => exact hBkg.along.mono (Nat.le_succ (n+1)) le_rfl
    | time => exact (hBkg.param _ hT.time.2).mono (Nat.le_succ (n+1)) le_rfl
    | normal j => exact (hBkg.normal j).mono (Nat.le_succ (n+1)) (mul_le_of_le_one_left hA₀ hε')
  have hkR := symbol_nonpositive_order (mul_nonneg hε.le hA₀) (by norm_num : (-1:ℝ) ≤ 0) hBkg.modulus
  have hμR : IsSymbol n (BB*A) 0 S V (fun v y ↦ (μ v y).re) := by
    have H := ((Envelope.ofSymbol (hkR.mono (show n ≤ n+2 by omega) le_rfl)).add hS hV
      ((Envelope.ofSymbol (hl.mono (show n ≤ n+2 by omega) le_rfl)).re hS hV))
    refine Envelope.toSymbol ((H.congr (g := fun v y ↦ (μ v y).re)
      (fun z hz ↦ (Complex.add_re (κ z.1 z.2) (logFamily w f z.1 z.2)).symm)).mono ?_)
    intro y hy
    simp only [Real.rpow_zero,mul_one]
    unfold BB
    have hεA := mul_le_of_le_one_left hA₀ hε'
    nlinarith [mul_nonneg hW hA₀]
  have hμ₁ (i : Direction) : IsSymbol (n+1) (BB*A) 0 S V (D K T.τ i μ) := by
    refine symbol_congr (((hik i).add hS hV (hil i)).mono le_rfl ?_) ?_
    · unfold BB
      nlinarith [mul_nonneg hW hA₀]
    · intro z hz
      exact (D_add hK hV hBkg.smooth hl.smooth hz.1 hz.2 T.τ i).symm
  have H' := h hK hε hε' hεR hG (one_le_mul_of_one_le_of_one_le hD hA) hT hBkg.smooth hf.smooth
    hF' hμR hμ₁ hVal
  exact H'.mono le_rfl (by rw [mul_pow]; ring_nf; rfl)

end GPFilament.InnerField
