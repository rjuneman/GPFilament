/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualMetric

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem core_spatial_tail {K : Set P} {T : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) {ε G A C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hG : 1 ≤ G)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hscale : ∀ y ∈ ball (0:ℝ²) 5, ε*scale y ≤ G)
    {w a b δa u μ : Direction → Family P} {h : Family P}
    (hw₀ : Envelope m (uSet K) (ball 0 5) (w .along) (fun _ ↦ 0))
    (hw₁ : ∀ j, Envelope m (uSet K) (ball 0 5) (w (.normal j)) (fun _ ↦ C))
    (ha₀ : Envelope m (uSet K) (ball 0 5) (a .along) (fun _ ↦ C*A))
    (ha₁ : ∀ j, Envelope m (uSet K) (ball 0 5) (a (.normal j)) (fun _ ↦ C*ε*A))
    (ha' : ∀ j, Envelope m (uSet K) (ball 0 5) (δa (.normal j)) (fun y ↦ C*ε^2*A*scale y))
    (hb₀ : Envelope m (uSet K) (ball 0 5) (b .along) (fun _ ↦ C*ε*A))
    (hb₁ : ∀ j, Envelope m (uSet K) (ball 0 5) (b (.normal j)) (fun _ ↦ C*ε^2*A))
    (hu₀ : Envelope m (uSet K) (ball 0 5) (u .along) (fun _ ↦ C*G))
    (hu₁ : ∀ j, Envelope m (uSet K) (ball 0 5) (u (.normal j)) (fun _ ↦ C*ε*G))
    (hμ₀ : Envelope m (uSet K) (ball 0 5) (μ .along) (fun _ ↦ C*G))
    (hμ₁ : ∀ j, Envelope m (uSet K) (ball 0 5) (μ (.normal j)) (fun _ ↦ C*ε*G))
    (hh : Envelope m (uSet K) (ball 0 5) h (fun _ ↦ C))
    (ht₀ : Envelope m (uSet K) (ball 0 5) T.a (fun _ ↦ ε^2*G))
    (ht₁ : ∀ j, Envelope m (uSet K) (ball 0 5) (T.a₁ j) (fun y ↦ ε^2*G*scale y))
    (ht₂ : ∀ j k, Envelope m (uSet K) (ball 0 5) (T.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) :
    let l (i : Direction) (v : ℝ × P) (y : ℝ²) := Complex.I*a i v y-b i v y
    Envelope m (uSet K) (ball 0 5)
      (fun v y ↦ Complex.I*(pairError T w a v y+pairFlat w δa v y) - pairMetric T w b v y +
        pairMetric T u l v y + h v y * pairMetric T μ l v y)
      (fun _ ↦ 256*(2:ℝ)^(3*m)*(1+C)^3*G^4*ε^2*A) := by
  let V := ball (0:ℝ²) 5
  have hV : IsOpen V := isOpen_ball
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have D₀ : Envelope m (uSet K) V (fun v y ↦ Complex.I*a .along v y-b .along v y) (fun _ ↦ 2*C*A) := by
    have H := (ha₀.scalar hU hV Complex.I).add hU hV (hb₀.scalar hU hV (-1))
    have HH := H.congr (g := fun v y ↦ Complex.I*a .along v y-b .along v y)
      (fun z hz ↦ by change Complex.I*a .along z.1 z.2+(-1)*b .along z.1 z.2 = _; simp only [uncurry]; ring)
    refine HH.mono (fun y hy ↦ ?_)
    rw [Complex.norm_I,norm_neg,norm_one,one_mul,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hε₁) hA]
  have D₁ (i : Fin 2) : Envelope m (uSet K) V (fun v y ↦ Complex.I*a (.normal i) v y-b (.normal i) v y)
      (fun _ ↦ 2*C*ε*A) := by
    have H := ((ha₁ i).scalar hU hV Complex.I).add hU hV ((hb₁ i).scalar hU hV (-1))
    have HH := H.congr (g := fun v y ↦ Complex.I*a (.normal i) v y-b (.normal i) v y)
      (fun z hz ↦ by change Complex.I*a (.normal i) z.1 z.2+(-1)*b (.normal i) z.1 z.2 = _; simp only [uncurry]; ring)
    refine HH.mono (fun y hy ↦ ?_)
    rw [Complex.norm_I,norm_neg,norm_one,one_mul,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hε₁ (show 0 ≤ C*ε*A by positivity)]
  let l (i : Direction) (v : ℝ × P) (y : ℝ²) := Complex.I*a i v y-b i v y
  have hGA : Envelope m (uSet K) V (fun v y ↦ Complex.I*a .along v y-b .along v y)
      (fun _ ↦ 2*C*ε*A/ε) := by
    simpa only [mul_right_comm _ ε A,mul_div_assoc,div_self hε.ne',mul_one] using D₀
  have hWA : Envelope m (uSet K) V (a .along) (fun _ ↦ C*ε*A/ε) := by
    convert ha₀ using 1
    funext y
    field_simp [hε.ne']
  have hWB : Envelope m (uSet K) V (b .along) (fun _ ↦ C*ε^2*A/ε) := by
    convert hb₀ using 1
    funext y
    field_simp [hε.ne']
  have hU' : Envelope m (uSet K) V (u .along) (fun _ ↦ C*ε*G/ε) := by
    convert hu₀ using 1
    funext y
    field_simp [hε.ne']
  have hμ' : Envelope m (uSet K) V (μ .along) (fun _ ↦ C*ε*G/ε) := by
    convert hμ₀ using 1
    funext y
    field_simp [hε.ne']
  have hwa := pairError_scaled_normal hK hV hε hG hscale (fun _ _ ↦ hC) (fun _ _ ↦ by positivity)
    hw₀ hWA hw₁ ha₁ ht₀ ht₁ ht₂
  have hwa' := pairFlat_envelope hK hV hw₁ ha'
  have hwb := pairMetric_scaled hK hV hε hG hscale (fun _ _ ↦ hC) (fun _ _ ↦ by positivity)
    (show Envelope m (uSet K) V (w .along) (fun _ ↦ C/ε) from hw₀.mono (fun _ _ ↦ by positivity))
    hWB hw₁ hb₁ ht₀ ht₁ ht₂
  have hul := pairMetric_scaled (g := l) (H := fun _ ↦ 2*C*ε*A) hK hV hε hG hscale (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    hU' hGA hu₁ D₁ ht₀ ht₁ ht₂
  have hμl := pairMetric_scaled (g := l) (H := fun _ ↦ 2*C*ε*A) hK hV hε hG hscale (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    hμ' hGA hμ₁ D₁ ht₀ ht₁ ht₂
  have H := ((((hwa.add hU hV hwa').scalar hU hV Complex.I).add hU hV (hwb.scalar hU hV (-1))).add
    hU hV hul).add hU hV (hh.mul hU hV hμl)
  refine (H.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
  · change _ = Complex.I*(pairError T w a z.1 z.2+pairFlat w δa z.1 z.2)-pairMetric T w b z.1 z.2+
      pairMetric T u l z.1 z.2+h z.1 z.2*pairMetric T μ l z.1 z.2
    simp only [uncurry]
    ring
  · have hs : scale y ≤ 6 := by dsimp [scale]; linarith [mem_ball_zero_iff.mp hy]
    simp only [Complex.norm_I,norm_neg,norm_one,one_mul]
    have hG₄ : (1:ℝ) ≤ G^4 := one_le_pow₀ hG
    have hG₃ : G^3 ≤ G^4 := pow_le_pow_right₀ hG (by norm_num)
    have hG₂ : G^2 ≤ G^4 := pow_le_pow_right₀ hG (by norm_num)
    have hPow (j : ℕ) (hj : j ≤ 3*m) : (2:ℝ)^j ≤ 2^(3*m) := pow_le_pow_right₀ (by norm_num) hj
    have hCc : C^2 ≤ (1+C)^3 := (pow_le_pow_left₀ hC (by linarith) 2).trans
      (pow_le_pow_right₀ (by linarith) (by norm_num))
    have hCc' : C^3 ≤ (1+C)^3 := pow_le_pow_left₀ hC (by linarith) 3
    let B := (2:ℝ)^(3*m)*(1+C)^3*G^4*ε^2*A
    have H₁ : 10*(2:ℝ)^(2*m)*ε*scale y*G^2*C*(C*ε*A) ≤ 60*B := by
      calc
        _ = 10*scale y*(2^(2*m)*C^2*G^2*ε^2*A) := by ring
        _ ≤ 60*B := by dsimp [B]; gcongr <;> first | omega | linarith
    have H₂ : 4*2^m*C*(C*ε^2*A*scale y) ≤ 24*B := by
      calc
        _ = 4*scale y*(2^m*C^2*1*ε^2*A) := by ring
        _ ≤ 24*B := by dsimp [B]; gcongr <;> first | omega | linarith
    have H₃ : 18*2^(2*m)*G^3*C*(C*ε^2*A) ≤ 18*B := by
      calc
        _ = 18*(2^(2*m)*C^2*G^3*ε^2*A) := by ring
        _ ≤ _ := by dsimp [B]; gcongr <;> first | omega | linarith
    have H₄ : 18*2^(2*m)*G^3*(C*ε*G)*(2*C*ε*A) ≤ 36*B := by
      calc
        _ = 36*(2^(2*m)*C^2*G^4*ε^2*A) := by ring
        _ ≤ _ := by dsimp [B]; gcongr <;> first | omega | linarith
    have H₅ : 2^m*C*(18*2^(2*m)*G^3*(C*ε*G)*(2*C*ε*A)) ≤ 36*B := by
      calc
        _ = 36*(2^(3*m)*C^3*G^4*ε^2*A) := by
          rw [show 3*m = m+2*m by omega,pow_add]
          ring
        _ ≤ _ := by dsimp [B]; gcongr
    dsimp [B] at *
    linarith only [H₁,H₂,H₃,H₄,H₅,show 0 ≤ B by dsimp [B]; positivity]

end GPFilament.WaveResidual
