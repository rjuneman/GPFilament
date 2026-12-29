/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticEnvelopes
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.RegionalComparison

/-! # The two uniform exterior tails in the rotated second time derivative -/

@[expose] public noncomputable section

open Set Real

namespace GPFilament.LiftRate

open TubePairing LiftStatic

/-- The phase majorant for the second material lift, without the coefficient constant. -/
def secondPhase (ε r : ℝ) : ℝ :=
  (ε^2 * |Real.log ε|) * (r⁻¹^2+ε^(1/8:ℝ)/r+ε^(9/8:ℝ))

/-- The amplitude majorant for the second material lift, without the coefficient constant. -/
def secondAmplitude (ε r : ℝ) : ℝ :=
  (ε^2 * |Real.log ε|) * (r⁻¹+ε^(1/8:ℝ))

/-- The nondecaying second-time tails obey the phase and amplitude dual budgets. -/
theorem time₂_tail_sizes :
    ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {ε d : ℝ},
      0 < ε → ε ≤ ε₀ → 0 < d → d ≤ 1 → 1 ≤ 4*d/ε →
      let c := ε^2 * |Real.log ε|
      let R := 4*d/ε
      phaseSize R (fun _ ↦ c * ε^(9/8:ℝ)) +
        amplitudeSize R (fun _ ↦ c * ε^(1/8:ℝ)) ≤ C*ε := by
  obtain ⟨A,hA⟩ := pairing_envelopes
  obtain ⟨ε₀,hε₀,hSmall⟩ := Regional.eventually_log_small (M := 1) (η := 1)
    (p := 1/8) (q := 0) zero_lt_one (by norm_num)
  let N := max A 0
  have hn := le_max_right A 0
  refine ⟨20*N,by positivity,ε₀,hε₀,?_⟩
  intro ε d he he' hd hd' hR c R
  let l (r : ℝ) := 1 + Real.log (R/r)
  have hc : 0 ≤ c := by unfold c; positivity
  have hRl : 0 ≤ R := zero_le_one.trans hR
  have h₁ (r : ℝ) (hr : r ∈ Icc 1 R) : 1 ≤ l r :=
    le_add_of_nonneg_right (Real.log_nonneg ((le_div_iff₀ (zero_lt_one.trans_le hr.1)).mpr
      (by simpa using hr.2)))
  have hl : ContinuousOn l (Icc 1 R) :=
    continuousOn_const.add (Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
      (fun r hr ↦ (zero_lt_one.trans_le hr.1).ne')) (fun r hr ↦
        div_ne_zero (zero_lt_one.trans_le hR).ne' (zero_lt_one.trans_le hr.1).ne'))
  have hcomp := (pairing_size_calculus hR (p := fun _ ↦ 1) continuousOn_const hl
    (fun _ _ ↦ zero_le_one) (fun r hr ↦ zero_le_one.trans (h₁ r hr))).1 h₁
  have hscale := (pairing_size_calculus hR (p := fun _ ↦ 1) (q := fun _ ↦ 1)
    continuousOn_const continuousOn_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one)).2.1
  have hph : phaseSize R (fun _ ↦ 1) ≤ N * R^2 :=
    hcomp.1.trans ((hA hR).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
  have ham : amplitudeSize R (fun _ ↦ 1) ≤ N * R :=
    hcomp.2.trans ((hA hR).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRl))
  have hεR : ε * R ≤ 4 := by
    dsimp only [R]
    rw [mul_div_cancel₀ _ he.ne']
    linarith only [hd']
  have hs : ε^(1/8:ℝ)*|Real.log ε| ≤ 1 := by
    have H := hSmall he he'
    rw [one_mul,Real.rpow_zero,mul_one] at H
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg he.le _)).trans H
  have e : ε^(9/8:ℝ) = ε * ε^(1/8:ℝ) := by
    rw [show (9/8:ℝ) = 1 + 1/8 by norm_num,Real.rpow_add he,Real.rpow_one]
  have hP : c * ε^(9/8:ℝ) * R^2 ≤ 16*ε := by
    have H := pow_le_pow_left₀ (mul_nonneg he.le hRl) hεR 2
    have H' := mul_le_mul H hs (by positivity : 0 ≤ ε^(1/8:ℝ)*|Real.log ε|) (by norm_num)
    have H'' := mul_le_mul_of_nonneg_right H' he.le
    rw [e]
    dsimp only [c]
    nlinarith only [H'']
  have hQ : c * ε^(1/8:ℝ) * R ≤ 4*ε := by
    have H := mul_le_mul hεR hs (by positivity : 0 ≤ ε^(1/8:ℝ)*|Real.log ε|) (by norm_num)
    have H' := mul_le_mul_of_nonneg_right H he.le
    dsimp only [c]
    nlinarith only [H']
  have hcp : 0 ≤ c * ε^(9/8:ℝ) := mul_nonneg hc (Real.rpow_nonneg he.le _)
  have hcq : 0 ≤ c * ε^(1/8:ℝ) := mul_nonneg hc (Real.rpow_nonneg he.le _)
  have E₁ : phaseSize R (fun _ ↦ c * ε^(9/8:ℝ)) ≤ 16*N*ε := by
    have h := (hscale _ hcp).1
    simp only [mul_one] at h
    rw [h]
    have H := mul_le_mul_of_nonneg_left hph hcp
    have H' := mul_le_mul_of_nonneg_left hP hn
    nlinarith only [H,H']
  have E₂ : amplitudeSize R (fun _ ↦ c * ε^(1/8:ℝ)) ≤ 4*N*ε := by
    have h := (hscale _ hcq).2
    simp only [mul_one] at h
    rw [h]
    have H := mul_le_mul_of_nonneg_left ham hcq
    have H' := mul_le_mul_of_nonneg_left hQ hn
    nlinarith only [H,H']
  linarith only [E₁,E₂]

theorem second_sizes : ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {ε d : ℝ},
    0 < ε → ε ≤ ε₀ → 0 < d → d ≤ 1 → 1 ≤ 4*d/ε →
    let c := ε^2 * |Real.log ε|
    let R := 4*d/ε
    c*√|Real.log ε| + phaseSize R (secondPhase ε) + amplitudeSize R (secondAmplitude ε) ≤ C*ε := by
  obtain ⟨A,hA⟩ := pairing_envelopes
  obtain ⟨B,hB,e,hε,hTail⟩ := time₂_tail_sizes
  obtain ⟨e₁,he₁,hSmall⟩ := Regional.eventually_log_small (M := 1) (η := 1)
    (p := 1/3) (q := 0) zero_lt_one (by norm_num)
  obtain ⟨e₂,he₂,hSmall₂⟩ := Regional.eventually_log_small (M := 1) (η := 1)
    (p := 1/8) (q := 0) zero_lt_one (by norm_num)
  let N := max A 0
  refine ⟨36*N+B+1,by positivity,min e (min e₁ e₂),lt_min hε (lt_min he₁ he₂),?_⟩
  intro ε d he he' hd hd' hR c R
  let ℓ := |Real.log ε|
  let δ := ε^(1/8:ℝ)
  let η := ε^(9/8:ℝ)
  have hN : 0 ≤ N := le_max_right _ _
  have hδ : 0 ≤ δ := Real.rpow_nonneg he.le _
  have hη : 0 ≤ η := Real.rpow_nonneg he.le _
  have hc : 0 ≤ c := by unfold c; positivity
  have hℓ : 0 ≤ ℓ := abs_nonneg _
  have hs : ε * (1+ℓ)^3 ≤ 1 := by
    have h := hSmall he (he'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [one_mul,Real.rpow_zero,mul_one] at h
    have h₁ : (ε^(1/3:ℝ)*(1+ℓ))^3 ≤ 1 :=
      pow_le_one₀ (mul_nonneg (Real.rpow_nonneg he.le _) (by positivity)) h
    have hpow : (ε^(1/3:ℝ))^3 = ε := by
      rw [← Real.rpow_natCast,← Real.rpow_mul he.le]
      norm_num
    rw [mul_pow,hpow] at h₁
    exact h₁
  have hδℓ : δ*ℓ ≤ 1 := by
    have h := hSmall₂ he (he'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [one_mul,Real.rpow_zero,mul_one] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ).trans h
  have hεR : ε * R ≤ 4 := by
    dsimp only [R]
    rw [mul_div_cancel₀ _ he.ne']
    linarith only [hd']
  have hRlog : 1+Real.log R ≤ 4*(1+ℓ) := by
    have hlog : Real.log (4*d) ≤ 3 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    rw [show R = 4*d/ε by rfl,Real.log_div (by positivity : 4*d ≠ 0) he.ne']
    linarith only [hlog,neg_le_abs (Real.log ε),hℓ]
  have hRlog₀ : 0 ≤ 1+Real.log R := by linarith only [Real.log_nonneg hR]
  have hrad₀ : c * (1+Real.log R)^2 ≤ 16*ε := by
    have H₀ := pow_le_pow_left₀ hRlog₀ hRlog 2
    have H₁ := mul_le_mul_of_nonneg_left H₀ hc
    have H₂ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show 0 ≤ 1 from zero_le_one) : ℓ ≤ 1+ℓ)
      (show 0 ≤ ε^2*(4*(1+ℓ))^2 by positivity)
    have H₃ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 16*ε by positivity)
    dsimp only [c] at H₁ ⊢
    change ε^2*ℓ*(1+Real.log R)^2 ≤ 16*ε
    change ε^2*ℓ*(1+Real.log R)^2 ≤ ε^2*ℓ*(4*(1+ℓ))^2 at H₁
    nlinarith only [H₁,H₂,H₃]
  have hrad₁ : c * (1+Real.log R) ≤ 16*ε := by
    have H := Real.log_nonneg hR
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [H,sq_nonneg (Real.log R)]) hc).trans hrad₀
  have hrad₂ : c*δ*R ≤ 4*ε := by
    have h := mul_le_mul hεR hδℓ (mul_nonneg hδ hℓ) (by norm_num)
    have h' := mul_le_mul_of_nonneg_left h he.le
    dsimp only [c]
    change ε^2*ℓ*δ*R ≤ 4*ε
    nlinarith only [h']
  have hcore : c*√ℓ ≤ ε := by
    have h : √ℓ ≤ 1+ℓ := by nlinarith only [sq_nonneg (√ℓ-1),Real.sq_sqrt hℓ]
    have h₀ : ℓ*√ℓ ≤ (1+ℓ)^3 := by
      have h₁ := mul_le_mul (show ℓ ≤ 1+ℓ by linarith) h (Real.sqrt_nonneg _) (by positivity)
      nlinarith only [h₁,mul_nonneg hℓ (sq_nonneg (1+ℓ))]
    have h₁ := mul_le_mul_of_nonneg_left h₀ (sq_nonneg ε)
    have h₂ := mul_le_mul_of_nonneg_left hs he.le
    dsimp only [c]
    change ε^2*ℓ*√ℓ ≤ ε
    nlinarith only [h₁,h₂]
  have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hi₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ r⁻¹ := inv_nonneg.mpr (zero_le_one.trans hr.1)
  have hp₀ : phaseSize R (fun r ↦ r⁻¹^2) ≤ N*(1+Real.log R)^2 := by
    have h := ((hA hR).2.2.2.2.2.2 0).1
    simp only [pow_zero,mul_one,zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hp₁ := (hA hR).1.trans (mul_le_mul_of_nonneg_right (le_max_left A 0) (zero_le_one.trans hR))
  have hq₀ : amplitudeSize R (fun r ↦ r⁻¹) ≤ N*(1+Real.log R) := by
    have h := ((hA hR).2.2.2.2.2.2 0).2
    simp only [pow_zero,mul_one,zero_add,pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRlog₀)
  let p₀ (r : ℝ) := c*r⁻¹^2
  let p₁ (r : ℝ) := (c*δ)*r⁻¹
  let p₂ (_ : ℝ) := c*η
  let q₀ (r : ℝ) := c*r⁻¹
  let q₁ (_ : ℝ) := c*δ
  have hpp₀ := ((pairing_size_calculus hR (hi.pow 2) (hi.pow 2)
    (fun r _ ↦ sq_nonneg r⁻¹) (fun r _ ↦ sq_nonneg r⁻¹)).2.1 c hc).1
  have hpp₁ := ((pairing_size_calculus hR hi hi hi₀ hi₀).2.1 _ (mul_nonneg hc hδ)).1
  have hqq₀ := ((pairing_size_calculus hR hi hi hi₀ hi₀).2.1 c hc).2
  have hP₀ : phaseSize R p₀ ≤ 16*N*ε := by
    change phaseSize R p₀ = c*phaseSize R (fun r ↦ r⁻¹^2) at hpp₀
    rw [hpp₀]
    exact (mul_le_mul_of_nonneg_left hp₀ hc).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hrad₀ hN])
  have hP₁ : phaseSize R p₁ ≤ 4*N*ε := by
    unfold p₁
    rw [hpp₁]
    exact (mul_le_mul_of_nonneg_left hp₁ (mul_nonneg hc hδ)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hrad₂ hN])
  have hQ₀ : amplitudeSize R q₀ ≤ 16*N*ε := by
    unfold q₀
    rw [hqq₀]
    exact (mul_le_mul_of_nonneg_left hq₀ hc).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hrad₁ hN])
  have hP₀c := (hi.pow 2).const_mul c
  have hP₁c := hi.const_mul (c*δ)
  have hp₀' (r : ℝ) (_hr : r ∈ Icc 1 R) : 0 ≤ p₀ r := by unfold p₀; positivity
  have hp₁' (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ p₁ r := mul_nonneg (mul_nonneg hc hδ) (hi₀ r hr)
  have hp₂' (_r : ℝ) (_hr : _r ∈ Icc 1 R) : 0 ≤ p₂ _r := mul_nonneg hc hη
  have hP₀₁ : phaseSize R (fun r ↦ p₀ r+p₁ r) ≤ phaseSize R p₀+phaseSize R p₁ :=
    (pairing_size_calculus hR hP₀c hP₁c hp₀' hp₁').2.2.1
  have hP₀₁₂ := (pairing_size_calculus hR (hP₀c.add hP₁c) (p := fun r ↦ p₀ r+p₁ r)
    (q := p₂) continuousOn_const (fun r hr ↦ add_nonneg (hp₀' r hr) (hp₁' r hr)) hp₂').2.2.1
  have hQ₀₁ := (pairing_size_calculus hR (p := q₀) (q := q₁) (hi.const_mul c) continuousOn_const
    (fun r hr ↦ mul_nonneg hc (hi₀ r hr)) (fun _ _ ↦ mul_nonneg hc hδ)).2.2.2
  have heP : secondPhase ε = fun r ↦ (p₀ r+p₁ r)+p₂ r := by
    funext r
    dsimp only [secondPhase,p₀,p₁,p₂,c,δ,η]
    ring
  have heQ : secondAmplitude ε = fun r ↦ q₀ r+q₁ r := by
    funext r
    dsimp only [secondAmplitude,q₀,q₁,c,δ]
    ring
  have hT := hTail he (he'.trans (min_le_left _ _)) hd hd' hR
  change phaseSize R p₂ + amplitudeSize R q₁ ≤ B*ε at hT
  rw [heP,heQ]
  have hP := hP₀₁₂.trans (add_le_add hP₀₁ le_rfl)
  change phaseSize R (fun r ↦ p₀ r+p₁ r+p₂ r) ≤ (phaseSize R p₀+phaseSize R p₁)+phaseSize R p₂ at hP
  change amplitudeSize R (fun r ↦ q₀ r+q₁ r) ≤ amplitudeSize R q₀+amplitudeSize R q₁ at hQ₀₁
  change c*√|Real.log ε| + phaseSize R (fun r ↦ p₀ r+p₁ r+p₂ r) +
    amplitudeSize R (fun r ↦ q₀ r+q₁ r) ≤ _
  nlinarith only [hcore,hP,hQ₀₁,hT,hP₀,hP₁,hQ₀]

end GPFilament.LiftRate

end
