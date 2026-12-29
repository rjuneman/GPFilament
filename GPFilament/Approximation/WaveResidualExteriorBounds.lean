/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualMetric
public import GPFilament.Approximation.WaveResidualRates

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- First directional jets with a common bound in the scaled tangent and normal directions. -/
structure ScaledJets (m : ℕ) (K : Set P) (V : Set ℝ²) (ε : ℝ)
    (u : Direction → Family P) (F : ℝ² → ℝ) : Prop where
  nonneg : ∀ y ∈ V, 0 ≤ F y
  along : Envelope m (uSet K) V (u .along) (fun y ↦ F y/ε)
  normal : ∀ j, Envelope m (uSet K) V (u (.normal j)) F

theorem ScaledJets.mono {m : ℕ} {K : Set P} {V : Set ℝ²} {ε : ℝ} (hε : 0 ≤ ε)
    {u : Direction → Family P} {F H : ℝ² → ℝ}
    (h : ScaledJets m K V ε u F) (hle : ∀ y ∈ V, F y ≤ H y) :
    ScaledJets m K V ε u H :=
  ⟨fun y hy ↦ (h.nonneg y hy).trans (hle y hy),
    h.along.mono (fun y hy ↦ div_le_div_of_nonneg_right (hle y hy) hε),
    fun j ↦ (h.normal j).mono hle⟩

theorem ScaledJets.add {m : ℕ} {K : Set P} {V : Set ℝ²} {ε : ℝ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {u v : Direction → Family P} {F H : ℝ² → ℝ}
    (hu : ScaledJets m K V ε u F) (hv : ScaledJets m K V ε v H) :
    ScaledJets m K V ε (fun j x y ↦ u j x y+v j x y) (fun y ↦ F y+H y) := by
  have hU : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  refine ⟨fun y hy ↦ add_nonneg (hu.nonneg y hy) (hv.nonneg y hy),?_,
    fun i ↦ (hu.normal i).add hU hV (hv.normal i)⟩
  refine (hu.along.add hU hV hv.along).mono (fun y hy ↦ ?_)
  rw [add_div]

theorem scaled_amplitude_jets {m : ℕ} {K : Set P} {V : Set ℝ²} {ε G A A' C : ℝ}
    (hε : 0 < ε) (hG : 1 ≤ G) (hA : 0 ≤ A) (hA' : 0 ≤ A') (hC : 0 ≤ C)
    (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {b : Direction → Family P}
    (h₀ : Envelope m (uSet K) V (b .along) (fun y ↦ C*(ε*A+ε^4*A'*G*scale y^2)))
    (h₁ : ∀ j, Envelope m (uSet K) V (b (.normal j)) (fun y ↦ C*(ε^2*A+ε^4*A'*G*scale y))) :
    ScaledJets m K V ε b (fun y ↦ C*(ε^2*A+ε^4*A'*G^2*scale y)) := by
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hε₀ : 0 ≤ ε := hε.le
  have hr (y : ℝ²) : 0 ≤ scale y := (scale_pos y).le
  refine ⟨fun y _ ↦ by have := hr y; positivity, h₀.mono (fun y hy ↦ ?_), fun j ↦ (h₁ j).mono (fun y hy ↦ ?_)⟩
  · have := hr y
    rw [le_div_iff₀ hε]
    have H := mul_le_mul_of_nonneg_left (hscale y hy)
      (show 0 ≤ C*ε^4*A'*G*scale y by positivity)
    nlinarith only [H]
  · have := hr y
    have H := mul_le_mul_of_nonneg_left (le_self_pow₀ hG (by norm_num : (2:ℕ) ≠ 0))
      (show 0 ≤ C*ε^4*A'*scale y by positivity)
    nlinarith only [H]

theorem ScaledJets.pair {K : Set P} {V : Set ℝ²} {T : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V) {ε G : ℝ} (hε : 0 < ε) (hG : 1 ≤ G)
    (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {f g : Direction → Family P} {F H : ℝ² → ℝ}
    (hf : ScaledJets m K V ε f F) (hg : ScaledJets m K V ε g H)
    (ha : Envelope m (uSet K) V T.a (fun _ ↦ ε^2*G))
    (hb : ∀ j, Envelope m (uSet K) V (T.a₁ j) (fun y ↦ ε^2*G*scale y))
    (hc : ∀ j k, Envelope m (uSet K) V (T.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) :
    Envelope m (uSet K) V (pairMetric T f g)
      (fun y ↦ 18*(2:ℝ)^(2*m)*G^3*F y*H y) :=
  pairMetric_scaled hK hV hε hG hscale hf.nonneg hg.nonneg hf.along hg.along hf.normal hg.normal ha hb hc

theorem mixed_wave_gradient {K : Set P} {V : Set ℝ²} {D : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {ε G A A' C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hG : 1 ≤ G)
    (hA : 0 ≤ A) (hA₁ : A ≤ 1) (hA' : 0 ≤ A') (hA'₁ : A' ≤ 1)
    (hC : 0 ≤ C) (hprev : ε^2*A' ≤ A) (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {a b : Direction → Family P}
    (ha : ScaledJets m K V ε a (fun _ ↦ C*ε*A))
    (hb : ScaledJets m K V ε b (fun y ↦ C*(ε^2*A+ε^4*A'*G^2*scale y)))
    (ht₀ : Envelope m (uSet K) V D.a (fun _ ↦ ε^2*G))
    (ht₁ : ∀ j, Envelope m (uSet K) V (D.a₁ j) (fun y ↦ ε^2*G*scale y))
    (ht₂ : ∀ j k, Envelope m (uSet K) V (D.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) :
    Envelope m (uSet K) V (pairMetric D a b)
      (fun y ↦ 36*(2:ℝ)^(2*m)*C^2*G^7*ε^2*A*(scale y)⁻¹) ∧
    Envelope m (uSet K) V (pairMetric D a a)
      (fun _ ↦ 18*(2:ℝ)^(2*m)*C^2*G^3*ε^2*A) ∧
    Envelope m (uSet K) V (pairMetric D b b)
      (fun _ ↦ 72*(2:ℝ)^(2*m)*C^2*G^9*ε^2*A) := by
  have H := ha.pair hK hV hε hG hscale hb ht₀ ht₁ ht₂
  have HA := ha.pair hK hV hε hG hscale ha ht₀ ht₁ ht₂
  have hAsq : A^2 ≤ A := by nlinarith only [mul_le_mul_of_nonneg_left hA₁ hA]
  have hb' : ScaledJets m K V ε b (fun _ ↦ 2*C*ε*A*G^3) := by
    refine hb.mono hε.le (fun y hy ↦ ?_)
    have H := mul_le_mul_of_nonneg_left (hscale y hy)
      (show 0 ≤ ε^3*A'*G^2 by positivity)
    have H' := mul_le_mul_of_nonneg_left hprev (show 0 ≤ ε*G^3 by positivity)
    have H'' := mul_le_mul_of_nonneg_left hε₁ (show 0 ≤ ε*A by positivity)
    have H''' := mul_le_mul_of_nonneg_left (one_le_pow₀ hG (n := 3)) (show 0 ≤ ε*A by positivity)
    have HB : ε^2*A+ε^4*A'*G^2*scale y ≤ 2*ε*A*G^3 :=
      by nlinarith only [H,H',H'',H''']
    nlinarith only [mul_le_mul_of_nonneg_left HB hC]
  have HB := hb'.pair hK hV hε hG hscale hb' ht₀ ht₁ ht₂
  refine ⟨H.mono (fun y hy ↦ ?_),HA.mono (fun y hy ↦ ?_),HB.mono (fun y hy ↦ ?_)⟩
  · have hr : 1 ≤ scale y := one_le_scale y
    have H₁ := wave_rate hε.le hε₁ hG hr (hscale y hy) hA hA₁ hA' hA'₁ hprev
      (i := 3) (j := 2) (l := 0) (p := 3) (s := 1) (t := 1)
      (by decide) (by decide) (by decide)
    have H₂ := wave_rate hε.le hε₁ hG hr (hscale y hy) hA hA₁ hA' hA'₁ hprev
      (i := 5) (j := 1) (l := 1) (p := 5) (s := 2) (t := 2)
      (by decide) (by decide) (by decide)
    simp only [pow_zero,pow_one,mul_one,Nat.reduceAdd] at H₁ H₂
    have H₁' : ε^3*A^2*G^3*scale y ≤ ε^2*A*G^7 :=
      H₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (by norm_num)) (by positivity))
    rw [← div_eq_mul_inv,le_div_iff₀ (scale_pos y)]
    nlinarith only [mul_le_mul_of_nonneg_left H₁' (show 0 ≤ 18*(2:ℝ)^(2*m)*C^2 by positivity),
      mul_le_mul_of_nonneg_left H₂ (show 0 ≤ 18*(2:ℝ)^(2*m)*C^2 by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_left hAsq (show 0 ≤ 18*(2:ℝ)^(2*m)*C^2*G^3*ε^2 by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_left hAsq (show 0 ≤ 72*(2:ℝ)^(2*m)*C^2*G^9*ε^2 by positivity)]

theorem phase_time_gradient {K : Set P} {V : Set ℝ²} {D : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {ε G A C : ℝ} (hε : 0 < ε) (hG : 1 ≤ G) (hA : 0 ≤ A) (_hC : 0 ≤ C)
    (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {u j : Direction → Family P}
    (hu : ScaledJets m K V ε u (fun y ↦ C*((scale y)⁻¹+ε*G)))
    (hj : ScaledJets m K V ε j (fun _ ↦ C*ε*A))
    (ht₀ : Envelope m (uSet K) V D.a (fun _ ↦ ε^2*G))
    (ht₁ : ∀ j, Envelope m (uSet K) V (D.a₁ j) (fun y ↦ ε^2*G*scale y))
    (ht₂ : ∀ j k, Envelope m (uSet K) V (D.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) :
    Envelope m (uSet K) V (fun v y ↦ (ε:ℂ)*pairMetric D u j v y)
      (fun y ↦ 36*(2:ℝ)^(2*m)*C^2*G^5*ε^2*A*(scale y)⁻¹) := by
  refine ((hu.pair hK hV hε hG hscale hj ht₀ ht₁ ht₂).scalar (uniqueDiffOn_univ.prod hK) hV (ε:ℂ)).mono
    (fun y hy ↦ ?_)
  rw [Complex.norm_real,Real.norm_of_nonneg hε.le,← div_eq_mul_inv,le_div_iff₀ (scale_pos y)]
  have hid : (scale y)⁻¹*scale y = 1 := inv_mul_cancel₀ (scale_pos y).ne'
  have H := mul_le_mul_of_nonneg_left (hscale y hy) (show 0 ≤ G^4 by positivity)
  have H' : G^3 ≤ G^5 := pow_le_pow_right₀ hG (by norm_num)
  calc
    _ = 18*(2:ℝ)^(2*m)*C^2*ε^2*A*(G^3*((scale y)⁻¹*scale y)+G^4*(ε*scale y)) := by ring
    _ ≤ _ := by
      rw [hid]
      nlinarith only [mul_le_mul_of_nonneg_left H (show 0 ≤ 18*(2:ℝ)^(2*m)*C^2*ε^2*A by positivity),
        mul_le_mul_of_nonneg_left H' (show 0 ≤ 18*(2:ℝ)^(2*m)*C^2*ε^2*A by positivity)]

theorem outer_linear_wave {K : Set P} {V : Set ℝ²} {D : TubeCoefficients P} {m s : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {ε G A C : ℝ} (hε : 0 < ε) (hG : 1 ≤ G) (hA : 0 ≤ A) (_hC : 0 ≤ C)
    (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {W μ a δa : Direction → Family P}
    (hW₀ : Envelope m (uSet K) V (W .along) (fun _ ↦ 0))
    (hW₁ : ∀ i, Envelope m (uSet K) V (W (.normal i)) (fun y ↦ C/(scale y*scale y^s)))
    (hμ : ScaledJets m K V ε μ (fun y ↦ C*ε*G/scale y^s))
    (ha : ScaledJets m K V ε a (fun _ ↦ C*ε*A))
    (ha' : ∀ i, Envelope m (uSet K) V (δa (.normal i)) (fun y ↦ C*ε^2*A*scale y))
    (ht₀ : Envelope m (uSet K) V D.a (fun _ ↦ ε^2*G))
    (ht₁ : ∀ j, Envelope m (uSet K) V (D.a₁ j) (fun y ↦ ε^2*G*scale y))
    (ht₂ : ∀ j k, Envelope m (uSet K) V (D.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) :
    Envelope m (uSet K) V (fun v y ↦ pairMetric D μ a v y + pairError D W a v y + pairFlat W δa v y)
      (fun y ↦ 32*(2:ℝ)^(2*m)*C^2*G^4*ε^2*A/scale y^s) := by
  have H := hμ.pair hK hV hε hG hscale ha ht₀ ht₁ ht₂
  have H₁ := pairError_scaled_normal hK hV hε hG hscale
    (fun y _ ↦ div_nonneg _hC (mul_nonneg (scale_pos y).le (pow_nonneg (scale_pos y).le s))) ha.nonneg hW₀ ha.along hW₁ ha.normal ht₀ ht₁ ht₂
  have H₂ := pairFlat_envelope hK hV hW₁ ha'
  have hu : UniqueDiffOn ℝ (uSet K) := uniqueDiffOn_univ.prod hK
  refine ((H.add hu hV H₁).add hu hV H₂).mono (fun y hy ↦ ?_)
  let r := scale y
  have hr : 0 < r := scale_pos y
  have Hpow : (2:ℝ)^m ≤ 2^(2*m) := pow_le_pow_right₀ (by norm_num) (by omega)
  have HG : (1:ℝ) ≤ G^4 := one_le_pow₀ hG
  have HG' : G^2 ≤ G^4 := pow_le_pow_right₀ hG (by norm_num)
  change 18*2^(2*m)*G^3*(C*ε*G/r^s)*(C*ε*A) +
    10*2^(2*m)*ε*r*G^2*(C/(r*r^s))*(C*ε*A) +
    4*2^m*(C/(r*r^s))*(C*ε^2*A*r) ≤ _
  rw [le_div_iff₀ (pow_pos hr _)]
  have he : (18*2^(2*m)*G^3*(C*ε*G/r^s)*(C*ε*A) +
    10*2^(2*m)*ε*r*G^2*(C/(r*r^s))*(C*ε*A) +
    4*2^m*(C/(r*r^s))*(C*ε^2*A*r))*r^s =
    18*(2:ℝ)^(2*m)*C^2*G^4*ε^2*A+10*(2:ℝ)^(2*m)*C^2*G^2*ε^2*A+4*2^m*C^2*ε^2*A := by
    field_simp [hr.ne']
  rw [he]
  have H₀ : 4*(2:ℝ)^m ≤ 4*2^(2*m)*G^4 := by
    exact (mul_le_mul_of_nonneg_left Hpow (by norm_num)).trans (le_mul_of_one_le_right (by positivity) HG)
  nlinarith only [mul_le_mul_of_nonneg_left HG' (show 0 ≤ 10*(2:ℝ)^(2*m)*C^2*ε^2*A by positivity),
    mul_le_mul_of_nonneg_right H₀ (show 0 ≤ C^2*ε^2*A by positivity)]

theorem outer_amplitude_transport {K : Set P} {V : Set ℝ²} {D : TubeCoefficients P} {m : ℕ}
    (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {ε G A A' C : ℝ} (hε : 0 < ε) (hG : 1 ≤ G) (hA : 0 ≤ A)
    (_hC : 0 ≤ C) (hprev : ε^2*A' ≤ A) (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {u b : Direction → Family P}
    (hu : ScaledJets m K V ε u (fun y ↦ C*G/scale y))
    (hb : ScaledJets m K V ε b (fun y ↦ C*(ε^2*A+ε^4*A'*G^2*scale y)))
    (ht₀ : Envelope m (uSet K) V D.a (fun _ ↦ ε^2*G))
    (ht₁ : ∀ j, Envelope m (uSet K) V (D.a₁ j) (fun y ↦ ε^2*G*scale y))
    (ht₂ : ∀ j k, Envelope m (uSet K) V (D.a₂ j k) (fun y ↦ ε^2*G*scale y^2)) :
    Envelope m (uSet K) V (pairMetric D u b)
      (fun _ ↦ 36*(2:ℝ)^(2*m)*C^2*G^6*ε^2*A) := by
  refine (hu.pair hK hV hε hG hscale hb ht₀ ht₁ ht₂).mono (fun y hy ↦ ?_)
  have hr := scale_pos y
  have hr' : (scale y)⁻¹ ≤ 1 := (inv_le_one₀ hr).mpr (one_le_scale y)
  have HG : G^4 ≤ G^6 := pow_le_pow_right₀ hG (by norm_num)
  calc
    _ = 18*(2:ℝ)^(2*m)*C^2*(G^4*ε^2*A*(scale y)⁻¹+G^6*ε^4*A') := by field_simp [hr.ne']
    _ ≤ _ := by
      have H₁ := (mul_le_of_le_one_right (show 0 ≤ G^4*ε^2*A by positivity) hr').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HG (sq_nonneg _)) hA)
      have H₂ := mul_le_mul_of_nonneg_left hprev (show 0 ≤ G^6*ε^2 by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left H₁ (show 0 ≤ 18*(2:ℝ)^(2*m)*C^2 by positivity),
        mul_le_mul_of_nonneg_left H₂ (show 0 ≤ 18*(2:ℝ)^(2*m)*C^2 by positivity)]

end GPFilament.WaveResidual
