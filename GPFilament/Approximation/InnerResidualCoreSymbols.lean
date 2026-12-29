/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.InnerResidualCoreEstimate
public import GPFilament.Approximation.InnerFieldDirections

/-! # Core symbol consequences of the stage bounds -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.InnerField

open ProfileUpdate SymbolCalculus WaveResidual

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {K : Set P} {n : ℕ}

theorem core_stage_exponent {T : TubeCoefficients P} {ε R G : ℝ} {κ Ξ : Family P}
    (hK : UniqueDiffOn ℝ K) (hR : 5 ≤ R) (_hε : 0 < ε) (hε' : ε ≤ 1) (hG : 1 ≤ G)
    (hτ : ‖T.τ‖ ≤ 1) (hκ : IsSmallBackground w (n+1) G ε K R κ Ξ) :
    let V := ball (0:ℝ²) 5
    (∀ i, IsSymbol n G 0 (uSet K) V (D K T.τ i κ)) ∧
      (∀ j, IsSymbol n (ε*G) 0 (uSet K) V (D K T.τ (.normal j) κ)) ∧
      (∀ i j, IsSymbol n G 0 (uSet K) V (D K T.τ i (D K T.τ j κ))) := by
  dsimp only
  let V := ball (0:ℝ²) 5
  have hV : IsOpen V := isOpen_ball
  have hSub : V ⊆ ball 0 R := ball_subset_ball hR
  have h₀ (i : Direction) : IsSymbol (n+1) G 0 (uSet K) V (D K T.τ i κ) := by
    cases i with
    | along => exact restrict_normal hκ.along hV hSub
    | time => exact restrict_normal (hκ.param T.τ hτ) hV hSub
    | normal j =>
      exact (restrict_normal (hκ.normal j) hV hSub).mono le_rfl (mul_le_of_le_one_left (by linarith) hε')
  refine ⟨fun i ↦ (h₀ i).mono (Nat.le_succ _) le_rfl,
    fun j ↦ (restrict_normal (hκ.normal j) hV hSub).mono (Nat.le_succ _) le_rfl,?_⟩
  intro i j
  have H := directional_symbol hK hV (zero_le_one.trans hG) hτ (h₀ j) i
  have H' := core_forget_order (zero_le_one.trans hG) H
  cases i <;> simpa only [Direction.normalCount,Nat.cast_zero,Nat.cast_one,zero_sub,sub_zero,max_self,
    max_eq_right (by norm_num : (-1:ℝ) ≤ 0),Real.rpow_zero,mul_one] using H'

theorem core_stage_coefficients {T : TubeCoefficients P} {ε R G : ℝ}
    (hK : UniqueDiffOn ℝ K) (hR : 5 ≤ R) (hε : 0 < ε) (hG : 1 ≤ G)
    (hT : IsSmallOperator n G ε K R T) :
    let V := ball (0:ℝ²) 5
    let A := 36 * max 1 ‖Complex.ofRealCLM‖ * G
    IsSymbol n (ε^2*A) 0 (uSet K) V (fun v y ↦ (T.a v y : ℂ)) ∧
      (∀ j, IsSymbol n (ε^2*A) 0 (uSet K) V (fun v y ↦ (T.a₁ j v y : ℂ))) ∧
      (∀ j l, IsSymbol n (ε^2*A) 0 (uSet K) V (fun v y ↦ (T.a₂ j l v y : ℂ))) ∧
      (∀ j, IsSymbol n (ε^2*A) 0 (uSet K) V (T.b j)) ∧
      ∀ j, IsSymbol n (ε*A) 0 (uSet K) V (T.b₁ j) := by
  dsimp only
  let V := ball (0:ℝ²) 5
  let A := 36 * max 1 ‖Complex.ofRealCLM‖ * G
  let L := Complex.ofRealCLM
  have hV : IsOpen V := isOpen_ball
  have hS : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hSub : V ⊆ ball 0 R := ball_subset_ball hR
  have hA : G ≤ A := by
    unfold A
    have H := le_max_left (1:ℝ) ‖Complex.ofRealCLM‖
    nlinarith [mul_le_mul_of_nonneg_right H (show 0 ≤ G by linarith)]
  have he {p : ℝ} {f : ℝ × P → ℝ² → ℝ} (hp : p ≤ 2)
      (hf : IsSymbol n (ε^2*G) p (uSet K) (ball 0 R) f) :
      IsSymbol n (ε^2*A) 0 (uSet K) V (fun v y ↦ (f v y : ℂ)) := by
    have H := SymbolCalculus.linear L hS hV (restrict_normal hf hV hSub)
    have hC : 0 ≤ ‖L‖*(ε^2*G) := by positivity
    refine (core_forget_order hC H).mono le_rfl ?_
    have hP : (6:ℝ)^max p 0 ≤ 36 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (max_le hp (by norm_num))).trans_eq (by norm_num)
    calc
      _ ≤ ‖L‖*(ε^2*G)*36 := mul_le_mul_of_nonneg_left hP hC
      _ = ε^2*(36*‖L‖*G) := by ring
      _ ≤ _ := by
        unfold A L
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
            (by linarith)) (sq_nonneg _)
  exact ⟨he (by norm_num) hT.along,fun j ↦ he (by norm_num) (hT.mixed j),
    fun j l ↦ he le_rfl (hT.normal j l),
    fun j ↦ (restrict_normal (hT.params j) hV hSub).mono le_rfl (mul_le_mul_of_nonneg_left hA (sq_nonneg _)),
    fun j ↦ (restrict_normal (hT.drift j) hV hSub).mono le_rfl (mul_le_mul_of_nonneg_left hA hε.le)⟩

theorem uncorrected_core_from_stage {T : TubeCoefficients P} {ε R G : ℝ} {κ Ξ d : Family P}
    {p : ℝ × P → ℝ² → ℝ} (hw : IsVortexProfile w)
    (hK : UniqueDiffOn ℝ K) (hR : 5 ≤ R) (hε : 0 < ε) (hε' : ε ≤ 1) (hG : 1 ≤ G)
    (hT : IsSmallOperator n G ε K R T) (hκ : IsSmallBackground w (n+1) G ε K R κ Ξ)
    (hp : Smooth K (ball 0 5) (fun v y ↦ Complex.I * (p v y : ℂ)))
    (hp₂ : ∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) 5, ContDiffAt ℝ 2 (p v) y)
    (hIm : ∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) 5, (κ v y).re = 0)
    (hR₁ : ∀ j, IsSymbol n (ε^2*G) 0 (uSet K) (ball 0 5)
      (D K T.τ (.normal j) (κ - (fun v y ↦ Complex.I * (p v y : ℂ)))))
    (hR₂ : ∀ j, IsSymbol n (ε^2*G) 0 (uSet K) (ball 0 5)
      (D K T.τ (.normal j) (D K T.τ (.normal j) (κ - (fun v y ↦ Complex.I * (p v y : ℂ))))))
    (hTime : IsSymbol n (ε^2*G^2) 0 (uSet K) (ball 0 5)
      (fun v y ↦ Complex.I * T.σ * D K T.τ .time κ v y))
    (hW : IsSymbol n G 0 (uSet K) (ball 0 5) (vortexFamily w))
    (hW₁ : ∀ j, IsSymbol n G 0 (uSet K) (ball 0 5) (D K T.τ j (vortexFamily w)))
    (hd : IsSymbol n (ε^2*G) 0 (uSet K) (ball 0 5) (opError T K (vortexFamily w) - d)) :
    let A := 36 * max 1 ‖Complex.ofRealCLM‖ * G
    IsSymbol n ((1+28*(8:ℝ)^n+20*(4:ℝ)^n+8*(2:ℝ)^n)*ε^2*A^4)
      0 (uSet K) (ball 0 5) (fun v y ↦ stageResidual w T K κ 0 v y -
        GLSolvability.linearizedOp w (fun z ↦ Complex.I * (p v z : ℂ)*vortex w z) y - d v y) := by
  dsimp only
  let A := 36 * max 1 ‖Complex.ofRealCLM‖ * G
  have hGA : G ≤ A := by
    unfold A
    have H := le_max_left (1:ℝ) ‖Complex.ofRealCLM‖
    nlinarith [mul_le_mul_of_nonneg_right H (show 0 ≤ G by linarith)]
  have hA := hG.trans hGA
  have h₁ := mul_le_mul_of_nonneg_left hGA hε.le
  have h₂ := mul_le_mul_of_nonneg_left hGA (sq_nonneg ε)
  have h₂' := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ G by linarith) hGA 2) (sq_nonneg ε)
  obtain ⟨ha,ha₁,ha₂,hb,hb₁⟩ := core_stage_coefficients hK hR hε hG hT
  obtain ⟨hκ₁,hκN,hκ₂⟩ := core_stage_exponent hK hR hε hε' hG hT.time.2 hκ
  have hs : Smooth K (ball 0 5) κ := hκ.smooth.mono (prod_mono_right (ball_subset_ball hR))
  exact uncorrected_core_bound hw hK isOpen_ball hε hA hs hp hp₂ hIm ha ha₁ ha₂ hb hb₁
    (fun i j ↦ (hκ₂ i j).mono le_rfl hGA) (fun i ↦ (hκ₁ i).mono le_rfl hGA)
    (fun j ↦ (hκN j).mono le_rfl h₁) (hTime.mono le_rfl h₂') (hW.mono le_rfl hGA)
    (fun j ↦ (hW₁ j).mono le_rfl hGA) (fun j ↦ (hR₁ j).mono le_rfl h₂)
    (fun j ↦ (hR₂ j).mono le_rfl h₂) (hd.mono le_rfl h₂)

theorem core_normal_remainder {τ : P} {A : ℝ} {κ r p : Family P} {β : ℝ × P → ℂ}
    (hK : UniqueDiffOn ℝ K) (hτ : ‖τ‖ ≤ 1) (hA : 0 ≤ A)
    (hr : IsSymbol (n+2) A 0 (uSet K) (ball 0 5) r)
    (he : ∀ v ∈ uSet K, ∀ y ∈ ball (0:ℝ²) 5, κ v y = β v+p v y+r v y) :
    (∀ j, IsSymbol n A 0 (uSet K) (ball 0 5) (D K τ (.normal j) (κ-p))) ∧
    (∀ j k, IsSymbol n A 0 (uSet K) (ball 0 5)
      (D K τ (.normal j) (D K τ (.normal k) (κ-p)))) := by
  have H (j : Fin 2) := normal_sub_axis (τ := τ) (f := κ-p) (g := r) (β := β) isOpen_ball
    (fun v hv y hy ↦ by
      change κ v y - p v y = β v + r v y
      rw [he v hv y hy]
      ring) j
  have H' (j : Fin 2) : IsSymbol (n+1) A (-1) (uSet K) (ball 0 5) (D K τ (.normal j) r) := by
    simpa only [Direction.normalCount,Nat.cast_one,zero_sub] using
      directional_symbol hK isOpen_ball hA hτ hr (.normal j)
  have lower {j : ℕ} {a : ℝ} {f : Family P} (ha : a ≤ 0)
      (hf : IsSymbol j A a (uSet K) (ball 0 5) f) : IsSymbol j A 0 (uSet K) (ball 0 5) f := by
    have H := core_forget_order hA hf
    rw [max_eq_right ha,Real.rpow_zero,mul_one] at H
    exact H
  refine ⟨fun j ↦ symbol_congr ((lower (by norm_num) (H' j)).mono (Nat.le_succ n) le_rfl) (H j).symm,?_⟩
  intro j k
  have h := directional_symbol hK isOpen_ball hA hτ (H' k) (.normal j)
  refine symbol_congr (lower (by norm_num [Direction.normalCount]) h) ?_
  intro z hz
  exact (D_congr isOpen_ball (H k) τ (.normal j) hz).symm

end GPFilament.InnerField
