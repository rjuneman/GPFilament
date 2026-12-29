/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualEnvelope

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.WaveResidual

open SymbolCalculus ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

def amplitudeRemainder (ε Q W H b τ τ₀ : ℝ) : ℝ :=
  (1-W)*H - 2*(Q-W)*b + √2*ε*(1-W)*(τ-τ₀)

theorem amplitude_remainder_eq (ε Q W H τ τ₀ : ℝ) :
    -2*(Q-1)*((H+√2*ε*τ)/2) - √2*ε*τ₀*(1-W) =
      amplitudeRemainder ε Q W H ((H+√2*ε*τ)/2) τ τ₀ := by
  unfold amplitudeRemainder
  ring

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem amplitude_envelope {K : Set P} {V : Set ℝ²} {m : ℕ} (hK : UniqueDiffOn ℝ K) (hV : IsOpen V)
    {ε G A A' C : ℝ} (hε : 0 < ε) (hG : 1 ≤ G)
    (hA : 0 ≤ A) (hAA' : ε^2*A' ≤ A)
    (hscale : ∀ y ∈ V, ε*scale y ≤ G)
    {q w H b τ τ₀ : P → ℝ² → ℝ}
    (hW : Envelope m K V (fun v y ↦ (1-w v y : ℝ)) (fun y ↦ C*(scale y)⁻¹^2))
    (hQ : Envelope m K V (fun v y ↦ q v y-w v y) (fun y ↦ C*ε*G*(scale y)⁻¹))
    (hH : Envelope m K V H (fun y ↦ C*ε^4*A'*G*scale y^2))
    (hB : Envelope m K V b (fun y ↦ C*(ε*A+ε^4*A'*G*scale y^2)))
    (hτ : Envelope m K V (fun v y ↦ τ v y-τ₀ v y) (fun y ↦ C*ε*A*scale y)) :
    Envelope m K V (fun v y ↦ (amplitudeRemainder ε (q v y) (w v y) (H v y) (b v y) (τ v y) (τ₀ v y) : ℂ))
      (fun _ ↦ 8*2^m*C^2*G^3*ε^2*A) := by
  have H₁ := (hW.ofReal hK hV).mul hK hV (hH.ofReal hK hV)
  have H₂ := ((hQ.ofReal hK hV).mul hK hV (hB.ofReal hK hV)).scalar hK hV (-2)
  have H₃ := ((hW.ofReal hK hV).mul hK hV (hτ.ofReal hK hV)).scalar hK hV ((√2*ε : ℝ) : ℂ)
  refine (((H₁.add hK hV H₂).add hK hV H₃).congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
  · simp only [uncurry,amplitudeRemainder,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_ofNat]
    ring
  · have hY : 0 < scale y := scale_pos y
    have hi : (scale y)⁻¹ ≤ 1 := (inv_le_one₀ hY).mpr (one_le_scale y)
    have hG₀ : 0 ≤ G := zero_le_one.trans hG
    have hEps : ε^4*A' ≤ ε^2*A := by nlinarith only [mul_le_mul_of_nonneg_left hAA' (sq_nonneg ε)]
    have hi₂ : (scale y)⁻¹^2*scale y^2 = 1 := by field_simp [hY.ne']
    have hi₁ : (scale y)⁻¹^2*scale y = (scale y)⁻¹ := by field_simp [hY.ne']
    have hi₃ : (scale y)⁻¹*scale y^2 = scale y := by field_simp [hY.ne']
    have hg₁ : G ≤ G^3 := le_self_pow₀ hG (by norm_num)
    have hg₂ : G^2 ≤ G^3 := pow_le_pow_right₀ hG (by norm_num)
    have hUs : ε*G*scale y ≤ G^2 := by
      convert mul_le_mul_of_nonneg_left (hscale y hy) hG₀ using 1 <;> ring
    have hTerm1 : 2^m*(C*(scale y)⁻¹^2)*(C*ε^4*A'*G*scale y^2) ≤ 2^m*C^2*G^3*ε^2*A := by
      calc
        _ = 2^m*C^2*(ε^4*A')*G*((scale y)⁻¹^2*scale y^2) := by ring
        _ ≤ _ := by rw [hi₂,mul_one]; calc
          _ ≤ 2^m*C^2*(ε^2*A)*G^3 := by gcongr
          _ = _ := by ring
    have hTerm2a : 2^m*C^2*ε^2*A*G*(scale y)⁻¹ ≤ 2^m*C^2*G^3*ε^2*A := by
      refine (mul_le_of_le_one_right (by positivity) hi).trans ?_
      calc
        _ ≤ 2^m*C^2*ε^2*A*G^3 := by gcongr
        _ = _ := by ring
    have hTerm2b : 2^m*C^2*(ε^4*A')*G*(ε*G*scale y) ≤ 2^m*C^2*G^3*ε^2*A := by
      calc
        _ ≤ 2^m*C^2*(ε^2*A)*G*G^2 := by gcongr
        _ = _ := by ring
    have hTerm2 : ‖(-2:ℂ)‖*(2^m*(C*ε*G*(scale y)⁻¹)*
        (C*(ε*A+ε^4*A'*G*scale y^2))) ≤ 4*(2^m*C^2*G^3*ε^2*A) := by
      rw [norm_neg,Complex.norm_ofNat]
      calc
        _ = 2*(2^m*C^2*ε^2*A*G*(scale y)⁻¹ +
            2^m*C^2*(ε^4*A')*G*(ε*G*((scale y)⁻¹*scale y^2))) := by ring
        _ ≤ _ := by rw [hi₃]; linarith only [hTerm2a,hTerm2b]
    have hSqrt : √(2:ℝ) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have hTerm3 : ‖((√2*ε : ℝ) : ℂ)‖*(2^m*(C*(scale y)⁻¹^2)*(C*ε*A*scale y)) ≤
        2*(2^m*C^2*G^3*ε^2*A) := by
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      calc
        _ = √2*(2^m*C^2*ε^2*A*((scale y)⁻¹^2*scale y)) := by ring
        _ ≤ _ := by
          rw [hi₁]
          have hg : 1 ≤ G^3 := one_le_pow₀ hG
          calc
            _ ≤ 2*(2^m*C^2*ε^2*A*G^3) := by gcongr; exact hi.trans hg
            _ = _ := by ring
    linarith only [hTerm1,hTerm2,hTerm3,show 0 ≤ 2^m*C^2*G^3*ε^2*A by positivity]

theorem amplitude_size {ε G A A' C r : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hG : 1 ≤ G)
    (hA : 0 ≤ A) (hA₁ : A ≤ 1) (hA' : 0 ≤ A') (hA'₁ : A' ≤ 1) (hC : 0 ≤ C)
    (hr : 0 ≤ r) (hscale : ε*r ≤ G) (hprev : ε^2*A' ≤ A)
    (hsmall : 4*C*G^3*ε ≤ 1) :
    let B := C*(ε*A+ε^4*A'*G*r^2)
    0 ≤ B ∧ B ≤ 1/2 ∧ B^2 ≤ 4*C^2*G^6*ε^2*A := by
  let B := C*(ε*A+ε^4*A'*G*r^2)
  change 0 ≤ B ∧ B ≤ 1/2 ∧ B^2 ≤ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hG₃ : (1:ℝ) ≤ G^3 := one_le_pow₀ hG
  have hεr : (ε*r)^2 ≤ G^2 := pow_le_pow_left₀ (mul_nonneg hε hr) hscale _
  have hH : ε^4*A'*G*r^2 ≤ ε^2*A'*G^3 := by
    calc
      _ = ε^2*A'*G*(ε*r)^2 := by ring
      _ ≤ ε^2*A'*G*G^2 := by gcongr
      _ = _ := by ring
  have hAmp : B ≤ C*(ε*A+ε^2*A'*G^3) := by
    dsimp [B]
    gcongr
  refine ⟨hB,?_,?_⟩
  · have h₁ : ε*A ≤ ε*G^3 := mul_le_mul_of_nonneg_left (hA₁.trans hG₃) hε
    have h₂ : ε^2*A' ≤ ε := by
      calc
        _ ≤ ε^2*1 := by gcongr
        _ ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left hε₁ hε]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hG₀ 3)
    linarith only [hAmp,hsmall,mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hC]
  · have hA₂ : A^2 ≤ A := by nlinarith only [mul_le_mul_of_nonneg_left hA₁ hA]
    have hD : ε^4*A'^2 ≤ ε^2*A := by
      have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA'₁ hA') (pow_nonneg hε 4)
      have H' := mul_le_mul_of_nonneg_left hprev (sq_nonneg ε)
      nlinarith only [H,H']
    have hG₆ : (1:ℝ) ≤ G^6 := one_le_pow₀ hG
    calc
      B^2 ≤ (C*(ε*A+ε^2*A'*G^3))^2 := pow_le_pow_left₀ hB hAmp 2
      _ ≤ 2*C^2*((ε^2*A^2)+(ε^4*A'^2)*G^6) := by
        nlinarith only [mul_nonneg (sq_nonneg C) (sq_nonneg (ε*A-ε^2*A'*G^3))]
      _ ≤ 2*C^2*((ε^2*A*G^6)+(ε^2*A)*G^6) := by
        have h₁ := mul_le_mul_of_nonneg_left hA₂ (sq_nonneg ε)
        have h₂ := le_mul_of_one_le_right (show 0 ≤ ε^2*A by positivity) hG₆
        exact mul_le_mul_of_nonneg_left
          (add_le_add (h₁.trans h₂) (mul_le_mul_of_nonneg_right hD (pow_nonneg hG₀ _))) (by positivity)
      _ = _ := by ring

theorem exponential_envelope (m : ℕ) :
    ∃ C ≥ 0, ∀ {K : Set P} {V : Set ℝ²}, UniqueDiffOn ℝ K → IsOpen V →
      ∀ {q b : P → ℝ² → ℝ} {F B : ℝ² → ℝ},
        Envelope m K V q F → Envelope m K V b B →
        (∀ y ∈ V, 0 ≤ B y ∧ B y ≤ 1/2) →
        Envelope m K V (fun v y ↦ ((-q v y*(1-Real.exp (-2*b v y)-2*b v y) : ℝ) : ℂ))
          (fun y ↦ C*F y*(B y)^2) := by
  obtain ⟨J,hJ⟩ := IsSymbol.comp (Q := P) (h := expTwo) isOpen_univ
    expTwo_smooth.contDiffOn (isCompact_closedBall (0:ℝ) 1) (subset_univ _) m
  let C := 4*(2:ℝ)^(3*m)*max J 0
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro K V hK hV q b F B hq hb hb₁
  let L : ℝ →L[ℝ] ℝ := (-2:ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hL : ‖L‖ = 2 := by dsimp [L]; rw [norm_smul,ContinuousLinearMap.norm_id,mul_one]; norm_num
  have hArg : Envelope m K V (fun v y ↦ -2*b v y) (fun _ ↦ 1) := by
    refine (hb.linear hK hV L).mono (fun y hy ↦ ?_)
    rw [hL]
    linarith only [(hb₁ y hy).2]
  have hArg' : IsSymbol m 1 0 K V (fun v y ↦ -2*b v y) := by
    apply Envelope.toSymbol
    simpa only [Real.rpow_zero,mul_one] using hArg
  have hE := hJ hK hV le_rfl hArg' (fun v hv y hy ↦ mem_closedBall_zero_iff.mpr (hArg.value hv hy))
  have hE' : Envelope m K V (fun v y ↦ expTwo (-2*b v y)) (fun _ ↦ max J 0) := by
    have H := Envelope.ofSymbol hE
    refine H.mono (fun y hy ↦ ?_)
    rw [one_pow,mul_one,Real.rpow_zero,mul_one]
    exact le_max_left _ _
  have hb' := hb.ofReal hK hV
  have H := ((hq.ofReal hK hV).mul hK hV ((hb'.mul hK hV hb').mul hK hV (hE'.ofReal hK hV))).scalar hK hV 4
  refine (H.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
  · change 4*((q z.1 z.2 : ℂ)*((b z.1 z.2 : ℂ)*(b z.1 z.2 : ℂ)*(expTwo (-2*b z.1 z.2) : ℂ))) = _
    have He := congrArg Complex.ofReal (expTwo_mul (-2*b z.1 z.2))
    push_cast at He ⊢
    simp only [uncurry]
    linear_combination (q z.1 z.2 : ℂ) * He
  · rw [Complex.norm_ofNat]
    dsimp [C]
    rw [show 3*m = m+m+m by omega,pow_add,pow_add]
    ring_nf
    exact (le_rfl : (_:ℝ) ≤ _)

end GPFilament.WaveResidual
