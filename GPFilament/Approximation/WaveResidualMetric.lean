/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualEnvelope
public import GPFilament.Approximation.UpdateOperatorBounds

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The tube coefficient estimates restricted to an open normal region. -/
theorem metric_envelopes {K : Set P} {V : Set ℝ²} {ε G R : ℝ} {m n : ℕ} (hm : m ≤ n)
    {T : TubeCoefficients P} (hT : IsSmallOperator n G ε K R T) (hV : IsOpen V) (hVR : V ⊆ ball 0 R) :
    Envelope m (uSet K) V T.a (fun _ ↦ ε^2*G) ∧
      (∀ j, Envelope m (uSet K) V (T.a₁ j) (fun y ↦ ε^2*G*scale y)) ∧
      (∀ j k, Envelope m (uSet K) V (T.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) ∧
      (∀ i, Envelope m (uSet K) V (T.b i) (fun _ ↦ ε^2*G)) ∧
      (∀ j, Envelope m (uSet K) V (T.b₁ j) (fun _ ↦ ε*G)) := by
  refine ⟨?_,fun j ↦ ?_,fun j k ↦ ?_,fun i ↦ ?_,fun j ↦ ?_⟩
  · simpa only [Real.rpow_zero,mul_one] using ((Envelope.ofSymbol hT.along).restrict hV hVR).order hm
  · simpa only [Real.rpow_one] using ((Envelope.ofSymbol (hT.mixed j)).restrict hV hVR).order hm
  · simpa only [Real.rpow_two] using ((Envelope.ofSymbol (hT.normal j k)).restrict hV hVR).order hm
  · simpa only [Real.rpow_zero,mul_one] using ((Envelope.ofSymbol (hT.params i)).restrict hV hVR).order hm
  · simpa only [Real.rpow_zero,mul_one] using ((Envelope.ofSymbol (hT.drift j)).restrict hV hVR).order hm

def pairError (T : TubeCoefficients P) (u w : Direction → Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  secondTail T v y (fun i j ↦ u i v y*w j v y+ w i v y*u j v y)

def pairFlat (u w : Direction → Family P) (v : ℝ × P) (y : ℝ²) : ℂ :=
  2*∑ j, u (.normal j) v y * w (.normal j) v y

def pairMetric (T : TubeCoefficients P) (u w : Direction → Family P) : Family P :=
  fun v y ↦ pairFlat u w v y + pairError T u w v y

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem pairFlat_sub_right (u w w₀ : Direction → Family P) (v : ℝ × P) (y : ℝ²) :
    pairFlat u w v y-pairFlat u w₀ v y =
      pairFlat u (fun i v y ↦ w i v y-w₀ i v y) v y := by
  simp only [pairFlat,Fin.sum_univ_two]
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem pairFlat_re (u : Direction → Family P) (w : Direction → ℝ × P → ℝ² → ℝ)
    (v : ℝ × P) (y : ℝ²) :
    ((pairFlat u (fun i v y ↦ (w i v y : ℂ)) v y).re : ℂ) =
      pairFlat (fun i v y ↦ ((u i v y).re : ℂ)) (fun i v y ↦ (w i v y : ℂ)) v y := by
  simp only [pairFlat,Fin.sum_univ_two,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,sub_zero]
  push_cast
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem pairError_re (T : TubeCoefficients P) (u : Direction → Family P)
    (w : Direction → ℝ × P → ℝ² → ℝ) (v : ℝ × P) (y : ℝ²) :
    ((pairError T u (fun i v y ↦ (w i v y : ℂ)) v y).re : ℂ) =
      pairError T (fun i v y ↦ ((u i v y).re : ℂ)) (fun i v y ↦ (w i v y : ℂ)) v y := by
  simp only [pairError,secondTail,Fin.sum_univ_two,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero]
  push_cast
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem pairFlat_div_left (u w : Direction → Family P) (v : ℝ × P) (y : ℝ²) (c : Family P) :
    pairFlat u w v y / c v y = pairFlat (fun i v y ↦ u i v y / c v y) w v y := by
  simp only [pairFlat,Fin.sum_univ_two,div_eq_mul_inv]
  ring

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem pairError_div_left (T : TubeCoefficients P) (u w : Direction → Family P)
    (v : ℝ × P) (y : ℝ²) (c : Family P) :
    pairError T u w v y / c v y = pairError T (fun i v y ↦ u i v y / c v y) w v y := by
  simp only [pairError,secondTail,Fin.sum_univ_two,div_eq_mul_inv]
  ring

theorem pairMetric_eq_symGamma (T : TubeCoefficients P) (K : Set P) (f g : Family P) :
    pairMetric T (fun i ↦ D K T.τ i f) (fun i ↦ D K T.τ i g) = symGamma T K f g := by
  funext v y
  unfold pairMetric pairFlat pairError symGamma gamma secondSum secondTail
  simp only [Finset.sum_add_distrib,Finset.mul_sum,mul_add]
  have H (j : Fin 2) : D K T.τ (.normal j) g v y * D K T.τ (.normal j) f v y =
      D K T.τ (.normal j) f v y * D K T.τ (.normal j) g v y := mul_comm _ _
  simp only [H,Fin.sum_univ_two]
  ring

theorem pairError_envelope {K : Set P} {V : Set ℝ²} {T : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {f g : Direction → Family P} {F₀ F₁ G₀ G₁ A B C : ℝ² → ℝ}
    (hf₀ : Envelope m (uSet K) V (f .along) F₀)
    (hg₀ : Envelope m (uSet K) V (g .along) G₀)
    (hf₁ : ∀ j, Envelope m (uSet K) V (f (.normal j)) F₁)
    (hg₁ : ∀ j, Envelope m (uSet K) V (g (.normal j)) G₁)
    (ha : Envelope m (uSet K) V T.a A)
    (hb : ∀ j, Envelope m (uSet K) V (T.a₁ j) B)
    (hc : ∀ j k, Envelope m (uSet K) V (T.a₂ j k) C) :
    Envelope m (uSet K) V (pairError T f g)
      (fun y ↦ (2:ℝ)^(2*m)*(2*A y*F₀ y*G₀ y + 2*B y*(F₀ y*G₁ y+F₁ y*G₀ y) + 8*C y*F₁ y*G₁ y)) := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have h₀ := (ha.ofReal hU hV).mul hU hV ((hf₀.mul hU hV hg₀).add hU hV (hg₀.mul hU hV hf₀))
  have h₁ := Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV (fun j _ ↦
    ((hb j).ofReal hU hV).mul hU hV ((hf₀.mul hU hV (hg₁ j)).add hU hV (hg₀.mul hU hV (hf₁ j))))
  have h₂ := Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV (fun j _ ↦
    Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV (fun k _ ↦
      ((hc j k).ofReal hU hV).mul hU hV
        (((hf₁ j).mul hU hV (hg₁ k)).add hU hV ((hg₁ j).mul hU hV (hf₁ k)))))
  refine ((h₀.add hU hV h₁).add hU hV h₂).mono (fun y hy ↦ ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,pow_mul]
  have H : (2:ℝ)^(m*2) = (4:ℝ)^m := by rw [Nat.mul_comm m 2,pow_mul]; norm_num
  ring_nf
  rw [H]

theorem pairFlat_envelope {K : Set P} {V : Set ℝ²} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {f g : Direction → Family P} {F G : ℝ² → ℝ}
    (hf : ∀ j, Envelope m (uSet K) V (f (.normal j)) F)
    (hg : ∀ j, Envelope m (uSet K) V (g (.normal j)) G) :
    Envelope m (uSet K) V (pairFlat f g) (fun y ↦ 4*2^m*F y*G y) := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have H := (Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV
    (fun j _ ↦ (hf j).mul hU hV (hg j))).scalar hU hV 2
  refine H.mono (fun y hy ↦ ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,Complex.norm_ofNat]
  ring_nf
  exact le_refl (_ : ℝ)

theorem pairMetric_envelope {K : Set P} {V : Set ℝ²} {T : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {f g : Direction → Family P} {F₀ F₁ G₀ G₁ A B C : ℝ² → ℝ}
    (hf₀ : Envelope m (uSet K) V (f .along) F₀)
    (hg₀ : Envelope m (uSet K) V (g .along) G₀)
    (hf₁ : ∀ j, Envelope m (uSet K) V (f (.normal j)) F₁)
    (hg₁ : ∀ j, Envelope m (uSet K) V (g (.normal j)) G₁)
    (ha : Envelope m (uSet K) V T.a A)
    (hb : ∀ j, Envelope m (uSet K) V (T.a₁ j) B)
    (hc : ∀ j k, Envelope m (uSet K) V (T.a₂ j k) C) :
    Envelope m (uSet K) V (pairMetric T f g)
      (fun y ↦ 4*2^m*F₁ y*G₁ y +
        (2:ℝ)^(2*m)*(2*A y*F₀ y*G₀ y + 2*B y*(F₀ y*G₁ y+F₁ y*G₀ y) + 8*C y*F₁ y*G₁ y)) :=
  (pairFlat_envelope hK hV hf₁ hg₁).add (uniqueDiffOn_univ.prod hK) hV
    (pairError_envelope hK hV hf₀ hg₀ hf₁ hg₁ ha hb hc)

theorem pairMetric_scaled {K : Set P} {V : Set ℝ²} {T : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {ε G : ℝ} (hε : 0 < ε) (hG : 1 ≤ G)
    (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {f g : Direction → Family P} {F H : ℝ² → ℝ}
    (hF : ∀ y ∈ V, 0 ≤ F y) (hH : ∀ y ∈ V, 0 ≤ H y)
    (hf₀ : Envelope m (uSet K) V (f .along) (fun y ↦ F y/ε))
    (hg₀ : Envelope m (uSet K) V (g .along) (fun y ↦ H y/ε))
    (hf₁ : ∀ j, Envelope m (uSet K) V (f (.normal j)) F)
    (hg₁ : ∀ j, Envelope m (uSet K) V (g (.normal j)) H)
    (ha : Envelope m (uSet K) V T.a (fun _ ↦ ε^2*G))
    (hb : ∀ j, Envelope m (uSet K) V (T.a₁ j) (fun y ↦ ε^2*G*scale y))
    (hc : ∀ j k, Envelope m (uSet K) V (T.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) :
    Envelope m (uSet K) V (pairMetric T f g)
      (fun y ↦ 18*(2:ℝ)^(2*m)*G^3*F y*H y) := by
  refine (pairMetric_envelope hK hV hf₀ hg₀ hf₁ hg₁ ha hb hc).mono (fun y hy ↦ ?_)
  let r := scale y
  have hr : 0 ≤ r := (scale_pos y).le
  have hFG : 0 ≤ F y*H y := mul_nonneg (hF y hy) (hH y hy)
  have he : 0 ≤ ε*r := mul_nonneg hε.le hr
  have hg1 : G ≤ G^3 := le_self_pow₀ hG (by norm_num)
  have hg2 : G^2 ≤ G^3 := pow_le_pow_right₀ hG (by norm_num)
  have hC : (2:ℝ)^m ≤ (2:ℝ)^(2*m) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ = 4*2^m*(F y*H y) +
        (2:ℝ)^(2*m)*((2*G+4*G*(ε*r)+8*G*(ε*r)^2)*(F y*H y)) := by
      change 4*2^m*F y*H y + (2:ℝ)^(2*m)*
        (2*(ε^2*G)*(F y/ε)*(H y/ε) + 2*(ε^2*G*r)*(F y/ε*H y+F y*(H y/ε)) +
          8*(ε^2*G*r^2)*F y*H y) = _
      field_simp [hε.ne']
      ring
    _ ≤ 4*((2:ℝ)^(2*m)*G^3)*(F y*H y) +
        (2:ℝ)^(2*m)*((2*G^3+4*G^3+8*G^3)*(F y*H y)) := by
      have hR : ε*r ≤ G := hscale y hy
      have H₁ : 2*G+4*G*(ε*r)+8*G*(ε*r)^2 ≤ 2*G^3+4*G^3+8*G^3 := by
        have hRg := mul_le_mul_of_nonneg_left hR (zero_le_one.trans hG)
        have hRgsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hR 2) (zero_le_one.trans hG)
        nlinarith only [hg1,hg2,hRg,hRgsq]
      exact add_le_add (by
        gcongr
        exact hC.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hG)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H₁ hFG) (by positivity))
    _ = _ := by ring

theorem pairError_scaled_normal {K : Set P} {V : Set ℝ²} {T : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {ε G : ℝ} (hε : 0 < ε) (hG : 1 ≤ G)
    (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {f g : Direction → Family P} {F H : ℝ² → ℝ}
    (hF : ∀ y ∈ V, 0 ≤ F y) (hH : ∀ y ∈ V, 0 ≤ H y)
    (hf₀ : Envelope m (uSet K) V (f .along) (fun _ ↦ 0))
    (hg₀ : Envelope m (uSet K) V (g .along) (fun y ↦ H y/ε))
    (hf₁ : ∀ j, Envelope m (uSet K) V (f (.normal j)) F)
    (hg₁ : ∀ j, Envelope m (uSet K) V (g (.normal j)) H)
    (ha : Envelope m (uSet K) V T.a (fun _ ↦ ε^2*G))
    (hb : ∀ j, Envelope m (uSet K) V (T.a₁ j) (fun y ↦ ε^2*G*scale y))
    (hc : ∀ j k, Envelope m (uSet K) V (T.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) :
    Envelope m (uSet K) V (pairError T f g)
      (fun y ↦ 10*(2:ℝ)^(2*m)*ε*scale y*G^2*F y*H y) := by
  refine (pairError_envelope hK hV hf₀ hg₀ hf₁ hg₁ ha hb hc).mono (fun y hy ↦ ?_)
  let r := scale y
  have hr : 0 ≤ r := (scale_pos y).le
  have he : 0 ≤ ε*r := mul_nonneg hε.le hr
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  calc
    _ = (2:ℝ)^(2*m)*G*(ε*r)*(2+8*(ε*r))*(F y*H y) := by
      change (2:ℝ)^(2*m)*(2*(ε^2*G)*0*(H y/ε) +
        2*(ε^2*G*r)*(0*H y+F y*(H y/ε)) + 8*(ε^2*G*r^2)*F y*H y) = _
      field_simp [hε.ne']
      ring
    _ ≤ (2:ℝ)^(2*m)*G*(ε*r)*(10*G)*(F y*H y) := by
      have H' : 2+8*(ε*r) ≤ 10*G := by linarith only [hscale y hy,hG]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' (by positivity))
        (mul_nonneg (hF y hy) (hH y hy))
    _ = _ := by ring

theorem nonTimeOp_envelope {K : Set P} {V : Set ℝ²} {T : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {f : Family P} {F₀ F₁ F₂ F₃ F₄ A B C P₀ N : ℝ² → ℝ}
    (hf₀ : Envelope m (uSet K) V (D K T.τ .along f) F₀)
    (hf₀' : Envelope m (uSet K) V (D K T.τ .time f) F₀)
    (hf₁ : ∀ j, Envelope m (uSet K) V (D K T.τ (.normal j) f) F₁)
    (hf₂ : Envelope m (uSet K) V (D K T.τ .along (D K T.τ .along f)) F₂)
    (hf₃ : ∀ j, Envelope m (uSet K) V (D K T.τ .along (D K T.τ (.normal j) f)) F₃)
    (hf₄ : ∀ j k, Envelope m (uSet K) V (D K T.τ (.normal j) (D K T.τ (.normal k) f)) F₄)
    (ha : Envelope m (uSet K) V T.a A)
    (hb : ∀ j, Envelope m (uSet K) V (T.a₁ j) B)
    (hc : ∀ j k, Envelope m (uSet K) V (T.a₂ j k) C)
    (hp : ∀ j, Envelope m (uSet K) V (T.b j) P₀)
    (hn : ∀ j, Envelope m (uSet K) V (T.b₁ j) N) :
    Envelope m (uSet K) V (fun v y ↦ op flat K f v y + nonTimeOp T K f v y)
      (fun y ↦ 2*F₄ y + (2:ℝ)^m*(A y*F₂ y + 2*B y*F₃ y + 4*C y*F₄ y +
        2*P₀ y*F₀ y + 2*N y*F₁ y)) := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  have hflat := Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV (fun j _ ↦ hf₄ j j)
  have h₀ := (ha.ofReal hU hV).mul hU hV hf₂
  have h₁ := Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV (fun j _ ↦
    ((hb j).ofReal hU hV).mul hU hV (hf₃ j))
  have h₂ := Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV (fun j _ ↦
    Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV (fun k _ ↦
      ((hc j k).ofReal hU hV).mul hU hV (hf₄ j k)))
  have h₃ := ((hp 0).mul hU hV hf₀).add hU hV ((hp 1).mul hU hV hf₀')
  have h₄ := Envelope.sum (Finset.univ : Finset (Fin 2)) hU hV (fun j _ ↦ (hn j).mul hU hV (hf₁ j))
  have H := ((((hflat.add hU hV h₀).add hU hV h₁).add hU hV h₂).add hU hV h₃).add hU hV h₄
  refine (H.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
  · simp [uncurry,op,flat,secondSum,firstSum,nonTimeOp,secondTail,paramTail,driftTail,D,
      Fin.sum_univ_two]
    ring
  · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    ring_nf
    simpa only [Nat.mul_comm m 2] using (le_rfl : (_:ℝ) ≤ _) 

end GPFilament.WaveResidual
