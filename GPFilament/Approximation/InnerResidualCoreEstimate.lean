/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCoreBounds
public import GPFilament.Approximation.InnerResidualVortexDrift

/-! # The uncorrected core residual in terms of the operator and phase bounds -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open ProfileUpdate SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {K : Set P} {n : ℕ}

theorem flat_normal_sum {V : Set ℝ²} {T : TubeCoefficients P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {f : Family P} {B : ℝ} (h : ∀ j, IsSymbol n B 0 (uSet K) V (D K T.τ (.normal j) (D K T.τ (.normal j) f))) :
    IsSymbol n (2*B) 0 (uSet K) V (op flat K f) := by
  have H := symbol_sum₀ (Finset.univ : Finset (Fin 2)) (uniqueDiffOn_univ.prod hK) hV (fun j _ ↦ h j)
  refine symbol_congr (H.mono le_rfl (by simp)) ?_
  intro z hz
  change _ = op flat K f z.1 z.2
  simp [uncurry,op,secondSum,firstSum,flat,D]

theorem flat_gamma_sum {V : Set ℝ²} {T : TubeCoefficients P} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {f g : Family P} {A B : ℝ}
    (hf : ∀ j, IsSymbol n A 0 (uSet K) V (D K T.τ (.normal j) f))
    (hg : ∀ j, IsSymbol n B 0 (uSet K) V (D K T.τ (.normal j) g)) :
    IsSymbol n (2*(2:ℝ)^n*A*B) 0 (uSet K) V (gamma flat K f g) := by
  have hS : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have H := symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV (fun j _ ↦ symbol_mul₀ hS hV (hf j) (hg j))
  refine symbol_congr (H.mono le_rfl ?_) ?_
  · norm_num
    ring_nf
    rfl
  · intro z hz
    change _ = gamma flat K f g z.1 z.2
    simp [uncurry,gamma,secondSum,flat,D]

theorem uncorrected_core_bound {V : Set ℝ²} {T : TubeCoefficients P} {ε H : ℝ}
    (hw : IsVortexProfile w) (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    (hε : 0 < ε) (hH : 1 ≤ H) {κ : Family P} {p : ℝ × P → ℝ² → ℝ} {d : Family P}
    (hκ : Smooth K V κ) (hp : Smooth K V (fun v y ↦ Complex.I * (p v y : ℂ)))
    (hp₂ : ∀ v ∈ uSet K, ∀ y ∈ V, ContDiffAt ℝ 2 (p v) y)
    (hIm : ∀ v ∈ uSet K, ∀ y ∈ V, (κ v y).re = 0)
    (hA : IsSymbol n (ε^2*H) 0 (uSet K) V (fun v y ↦ (T.a v y : ℂ)))
    (hA₁ : ∀ j, IsSymbol n (ε^2*H) 0 (uSet K) V (fun v y ↦ (T.a₁ j v y : ℂ)))
    (hA₂ : ∀ j l, IsSymbol n (ε^2*H) 0 (uSet K) V (fun v y ↦ (T.a₂ j l v y : ℂ)))
    (hB : ∀ i, IsSymbol n (ε^2*H) 0 (uSet K) V (T.b i))
    (hB₁ : ∀ j, IsSymbol n (ε*H) 0 (uSet K) V (T.b₁ j))
    (hκ₂ : ∀ i j, IsSymbol n H 0 (uSet K) V (D K T.τ i (D K T.τ j κ)))
    (hκ₁ : ∀ i, IsSymbol n H 0 (uSet K) V (D K T.τ i κ))
    (hκN : ∀ j, IsSymbol n (ε*H) 0 (uSet K) V (D K T.τ (.normal j) κ))
    (hTime : IsSymbol n (ε^2*H^2) 0 (uSet K) V (fun v y ↦ Complex.I * T.σ * D K T.τ .time κ v y))
    (hW : IsSymbol n H 0 (uSet K) V (vortexFamily w))
    (hW₁ : ∀ j, IsSymbol n H 0 (uSet K) V (D K T.τ j (vortexFamily w)))
    (hR₁ : ∀ j, IsSymbol n (ε^2*H) 0 (uSet K) V
      (D K T.τ (.normal j) (κ - (fun v y ↦ Complex.I * (p v y : ℂ)))))
    (hR₂ : ∀ j, IsSymbol n (ε^2*H) 0 (uSet K) V
      (D K T.τ (.normal j) (D K T.τ (.normal j) (κ - (fun v y ↦ Complex.I * (p v y : ℂ))))))
    (hd : IsSymbol n (ε^2*H) 0 (uSet K) V (opError T K (vortexFamily w) - d)) :
    IsSymbol n ((1+28*(8:ℝ)^n+20*(4:ℝ)^n+8*(2:ℝ)^n)*ε^2*H^4)
      0 (uSet K) V (fun v y ↦ stageResidual w T K κ 0 v y -
        GLSolvability.linearizedOp w (fun z ↦ Complex.I * (p v z : ℂ)*vortex w z) y - d v y) := by
  let S := uSet K
  let W := vortexFamily (P := P) w
  let l : Family P := fun v y ↦ Complex.I * (p v y : ℂ)
  let r : Family P := κ-l
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hG₁ := core_gammaError_bound hK hV hA hA₁ hA₂ hκ₁ hW₁
  have hG₂ := core_gammaError_bound hK hV hA hA₁ hA₂ hW₁ hκ₁
  have hG₃ := core_gammaError_bound hK hV hA hA₁ hA₂ hκ₁ hκ₁
  have hG₄ := flat_gamma_sum (T := T) hK hV hκN hκN
  have hG₅ := flat_gamma_sum (T := T) hK hV hR₁ (fun j ↦ hW₁ (.normal j))
  have hG₆ := flat_gamma_sum (T := T) hK hV (fun j ↦ hW₁ (.normal j)) hR₁
  have hOp₀ := core_opError_bound hK hV hA hA₁ hA₂ hB hB₁ hκ₂ (hκ₁ .along) (hκ₁ .time) hκN hTime
  have hOp₁ := flat_normal_sum (T := T) hK hV hR₂
  have H₁ := (((hd.add hS hV hG₁).add hS hV hG₂).add hS hV hG₅).add hS hV hG₆
  have H₂ := symbol_mul₀ hS hV (((hOp₀.add hS hV hOp₁).add hS hV hG₃).add hS hV hG₄) hW
  refine symbol_congr ((H₁.add hS hV H₂).mono le_rfl ?_) ?_
  · have h8 : (2:ℝ)^n*(4:ℝ)^n = (8:ℝ)^n := by rw [← mul_pow]; norm_num
    have h4 : (2:ℝ)^n*(2:ℝ)^n = (4:ℝ)^n := by rw [← mul_pow]; norm_num
    have hscale {k : ℕ} (hk : k ≤ 4) (J : ℝ) (hJ : 0 ≤ J) :
        J * (ε^2*H^k) ≤ J * (ε^2*H^4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH hk) (by positivity)) hJ
    have hBound : (1+27*4^n+7*2^n+7*8^n : ℝ) ≤
          1+28*(8:ℝ)^n+20*(4:ℝ)^n+8*(2:ℝ)^n := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (4:ℝ) ≤ 8) n
      linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n,
        pow_nonneg (by norm_num : (0:ℝ) ≤ 4) n,pow_nonneg (by norm_num : (0:ℝ) ≤ 8) n]
    calc
      _ = ε^2*H + (27*4^n+2^n)* (ε^2*H^3) +
          6*2^n*(ε^2*H^2) + 7*8^n*(ε^2*H^4) := by
        linear_combination (13*ε^2*H^3)*h4 + (7*ε^2*H^4)*h8
      _ ≤ _ := by
        have h := add_le_add (add_le_add (add_le_add (hscale (by decide : 1 ≤ 4) 1 zero_le_one)
          (hscale (by decide : 3 ≤ 4) (27*4^n+2^n) (by positivity)))
          (hscale (by decide : 2 ≤ 4) (6*2^n) (by positivity))) (le_rfl : 7*8^n*(ε^2*H^4) ≤ _)
        simp only [one_mul,pow_one] at h
        have H' := mul_le_mul_of_nonneg_right hBound (show 0 ≤ ε^2*H^4 by positivity)
        exact h.trans ((le_of_eq (by ring)).trans (H'.trans_eq (by ring)))
  · intro z hz
    have H := core_residual_split (𝒯 := T) hw hK hV hκ hp z.1 hz.1 z.2 hz.2 (hp₂ z.1 hz.1 z.2 hz.2) (hIm z.1 hz.1 z.2 hz.2)
    dsimp only at H
    change (opError T K W z.1 z.2-d z.1 z.2) +
      gammaError T K κ W z.1 z.2 + gammaError T K W κ z.1 z.2 +
      gamma flat K r W z.1 z.2 + gamma flat K W r z.1 z.2 +
      (opError T K κ z.1 z.2 + op flat K r z.1 z.2 + gammaError T K κ κ z.1 z.2 +
        gamma flat K κ κ z.1 z.2) * W z.1 z.2 = stageResidual w T K κ 0 z.1 z.2 -
      GLSolvability.linearizedOp w (fun y ↦ Complex.I * (p z.1 y : ℂ) * vortex w y) z.2 - d z.1 z.2
    rw [show stageResidual w T K κ 0 z.1 z.2 - GLSolvability.linearizedOp w
      (fun y ↦ Complex.I * (p z.1 y : ℂ) * vortex w y) z.2 = _ from H]
    simp only [symGamma,symGammaError,gammaError,Pi.add_apply,Pi.sub_apply,l,r,W]
    ring

end GPFilament.InnerField
