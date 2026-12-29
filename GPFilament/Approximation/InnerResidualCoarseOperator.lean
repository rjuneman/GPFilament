/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCoreBounds
public import GPFilament.Approximation.InnerFieldDirections

/-! # Uniform-order estimates for the stage differential operator -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open WaveResidual SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set P} {V : Set ℝ²} {n : ℕ}

theorem symbol_nonpositive_order {Q F : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set Q} {A p : ℝ} {f : Q → ℝ² → F}
    (hA : 0 ≤ A) (hp : p ≤ 0) (hf : IsSymbol n A p S V f) : IsSymbol n A 0 S V f :=
  Envelope.toSymbol ((Envelope.ofSymbol hf).mono (by
    intro y hy
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hp) hA))

theorem coarse_directions {τ : P} {f : Family P} {A : ℝ} (hK : UniqueDiffOn ℝ K)
    (hV : IsOpen V) (hτ : ‖τ‖ ≤ 1) (hA : 0 ≤ A) (hf : IsSymbol (n+2) A 0 (uSet K) V f) :
    (∀ i, IsSymbol n A 0 (uSet K) V (D K τ i f)) ∧
    (∀ i j, IsSymbol n A 0 (uSet K) V (D K τ i (D K τ j f))) := by
  have H (j : Direction) : IsSymbol (n+1) A 0 (uSet K) V (D K τ j f) :=
    symbol_nonpositive_order hA (sub_nonpos.mpr (Nat.cast_nonneg _)) (directional_symbol hK hV hA hτ hf j)
  exact ⟨fun i ↦ (H i).mono (Nat.le_succ n) le_rfl,fun i j ↦
    symbol_nonpositive_order hA (sub_nonpos.mpr (Nat.cast_nonneg _)) (directional_symbol hK hV hA hτ (H j) i)⟩

theorem coarse_operator_coefficients {T : TubeCoefficients P} {R ε G : ℝ}
    (hK : UniqueDiffOn ℝ K) (hε : 0 < ε) (hε' : ε ≤ 1) (hεR : ε*(1+R) ≤ G) (hG : 1 ≤ G)
    (hT : IsSmallOperator n G ε K R T) :
    let V := ball (0:ℝ²) R
    IsSymbol n (G^3) 0 (uSet K) V (fun v y ↦ (T.a v y : ℂ)) ∧
      (∀ j, IsSymbol n (G^3) 0 (uSet K) V (fun v y ↦ (T.a₁ j v y : ℂ))) ∧
      (∀ j k, IsSymbol n (G^3) 0 (uSet K) V (fun v y ↦ (T.a₂ j k v y : ℂ))) ∧
      (∀ j, IsSymbol n (G^3) 0 (uSet K) V (T.b j)) ∧
      ∀ j, IsSymbol n (G^3) 0 (uSet K) V (T.b₁ j) := by
  dsimp only
  let V := ball (0:ℝ²) R
  let S := uSet K
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := isOpen_ball
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hε₂ : ε^2 ≤ 1 := pow_le_one₀ hε.le hε'
  have hG₁ : G ≤ G^3 := le_self_pow₀ hG (by norm_num)
  have he {p : ℝ} {f : ℝ × P → ℝ² → ℝ} (hp : p ≤ 2)
      (hf : IsSymbol n (ε^2*G) p S V f) : IsSymbol n (G^3) 0 S V (fun v y ↦ (f v y : ℂ)) := by
    refine Envelope.toSymbol (((Envelope.ofSymbol hf).ofReal hS hV).mono ?_)
    intro y hy
    rw [Real.rpow_zero,mul_one]
    have h₀ : ε * scale y ≤ G := hεR.trans' (mul_le_mul_of_nonneg_left
      (by unfold scale; linarith [mem_ball_zero_iff.mp hy]) hε.le)
    calc
      _ ≤ ε^2*G*scale y^(2:ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_scale y) hp) (by positivity)
      _ = G*(ε*scale y)^2 := by rw [Real.rpow_two]; ring
      _ ≤ G^3 := by
        rw [show G^3 = G*G^2 by ring]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [scale_pos y]) h₀ 2) hG₀
  exact ⟨he (by norm_num) hT.along,fun j ↦ he (by norm_num) (hT.mixed j),
    fun j k ↦ he le_rfl (hT.normal j k),
    fun j ↦ (hT.params j).mono le_rfl ((mul_le_of_le_one_left hG₀ hε₂).trans hG₁),
    fun j ↦ (hT.drift j).mono le_rfl ((mul_le_of_le_one_left hG₀ hε').trans hG₁)⟩

theorem coarse_operator_action {T : TubeCoefficients P} {R ε G : ℝ}
    (hK : UniqueDiffOn ℝ K) (hε : 0 < ε) (hε' : ε ≤ 1) (hεR : ε*(1+R) ≤ G) (hG : 1 ≤ G)
    (hT : IsSmallOperator n G ε K R T) {A : ℝ} (hA : 0 ≤ A) {f g : Family P}
    (hf₁ : ∀ i, IsSymbol n A 0 (uSet K) (ball 0 R) (D K T.τ i f))
    (hf₂ : ∀ i j, IsSymbol n A 0 (uSet K) (ball 0 R) (D K T.τ i (D K T.τ j f)))
    (hg₁ : ∀ i, IsSymbol n A 0 (uSet K) (ball 0 R) (D K T.τ i g)) :
    let J := (11*(2:ℝ)^n*G^3+4)*A
    let B := (7*(4:ℝ)^n*G^3+2*(2:ℝ)^n)*A^2
    IsSymbol n J 0 (uSet K) (ball 0 R) (op T K f) ∧
      IsSymbol n B 0 (uSet K) (ball 0 R) (gamma T K f g) := by
  dsimp only
  let S := uSet K
  let V := ball (0:ℝ²) R
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hV : IsOpen V := isOpen_ball
  obtain ⟨ha,ha₁,ha₂,hb,hb₁⟩ := coarse_operator_coefficients hK hε hε' hεR hG hT
  have htime : IsSymbol n (2*A) 0 S V (fun v y ↦ Complex.I*T.σ*D K T.τ .time f v y) := by
    refine Envelope.toSymbol (((Envelope.ofSymbol (hf₁ .time)).scalar hS hV (Complex.I*T.σ)).mono ?_)
    intro y hy
    simp only [norm_mul,Complex.norm_I,one_mul,Real.rpow_zero,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hT.time.1.trans (by linarith)) hA
  have hop := core_opError_bound hK hV ha ha₁ ha₂ hb hb₁ hf₂ (hf₁ .along) (hf₁ .time)
    (fun j ↦ hf₁ (.normal j)) htime
  have hflat := symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV
    (fun j _ ↦ hf₂ (.normal j) (.normal j))
  have hg := core_gammaError_bound hK hV ha ha₁ ha₂ hf₁ hg₁
  have hgflat := symbol_sum₀ (Finset.univ : Finset (Fin 2)) hS hV
    (fun j _ ↦ symbol_mul₀ hS hV (hf₁ (.normal j)) (hg₁ (.normal j)))
  refine ⟨symbol_congr ((hop.add hS hV hflat).mono le_rfl ?_) ?_,
    symbol_congr ((hg.add hS hV hgflat).mono le_rfl ?_) ?_⟩
  · simp only [Finset.card_fin,Nat.cast_ofNat]
    ring_nf
    rfl
  · intro z hz
    change opError T K f z.1 z.2 + _ = op T K f z.1 z.2
    unfold opError
    simp [op,secondSum,firstSum,flat,D]
  · simp only [Finset.card_fin,Nat.cast_ofNat]
    ring_nf
    rfl
  · intro z hz
    change gammaError T K f g z.1 z.2 + _ = gamma T K f g z.1 z.2
    unfold gammaError
    simp [gamma,secondSum,flat,D]

end GPFilament.InnerField
