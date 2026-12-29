/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRemainderExterior
import GPFilament.Linear.LiftRateRemainderDecay
import GPFilament.Linear.LiftRateRemainderGeometry
import GPFilament.Linear.LiftEnergyExteriorJets
import GPFilament.Linear.LiftEnergyCutoff
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube

/-! # Phase and amplitude estimates for the exterior remainder factors -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

set_option maxHeartbeats 850000 in
theorem exterior_remainder_basis_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ}
      (_ht : t ∈ Icc 0 B.T), B.d = d → B.ε ≤ 1 →
      ∀ i s (y : ℝ²), B.r₁ ≤ ‖y‖ → y ∈ ball 0 B.R →
        let r := ‖y‖
        let L := 1+|Real.log (B.ε*r)|
        let G := remainderBasisFactor w B μ t i
        EnergyChartJet G s y (C*B.ε*L) (C*B.ε/r) (C*B.ε*L) ∧
          |(G s y).re| ≤ C*B.ε/r := by
  obtain ⟨A,hA,hAB⟩ := lift_exterior_factor_jet hw K P
  obtain ⟨D,hD,hDB⟩ := lift_matching_cutoff_jet
  let k := max 0 K
  let M := k*(4*(P.factorial : ℝ)*Real.exp 1)+6
  let N := 2*k^6+4*k^4+k^5
  let N₁ := 64*k^10+64*k^8+4*k^6+4*k^4
  let N₂ := 8*k^6+8*k^4+2*k*(k+16*k^3+8*k^5)*N
  let E := M+N+N₁+N₂
  let J := M+k+2*A*E
  let C := (1+4*D/d)*J
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hN₁ : 0 ≤ N₁ := by unfold N₁; positivity
  have hN₂ : 0 ≤ N₂ := by unfold N₂; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hJ : 0 ≤ J := by unfold J; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he₁ i s y hr hy r L G
  have Ht := H t ht
  have hd : B.d ≤ 1 := hBd.trans_le hd₁
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hk : k = K := max_eq_right hK.le
  have he := Ht.scales.2.2.2.1
  have hT := Ht.toIsMovingTube.positive.2.1
  have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
  have hr₁ := Ht.scales.2.2.2.2.2.1.trans hr
  have hr₀ := zero_lt_one.trans_le hr₁
  have hL : 1 ≤ L := le_add_of_nonneg_right (abs_nonneg _)
  have hL₀ := zero_le_one.trans hL
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  obtain ⟨hεr,hyR⟩ := gram_scaled_radius Ht hd hy₀
  let U := ball (0:ℝ²) (8*B.d/B.ε)
  let Q : Set ℝ² := {z | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hQ : IsOpen Q := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyU : y ∈ U := mem_ball_zero_iff.mpr hyR
  have hyQ : y ∈ Q := ⟨by linarith only [hr,Ht.scales.2.2.2.2.2.1],hyR⟩
  let u := EuclideanSpace.single i (1:ℝ)
  have hu : ‖u‖ ≤ 1 := by simp [u]
  have hμ (n l : ℕ) (h : n+l ≤ 3) : ‖tubeJet B.T μ n l 1 s y t‖ ≤ M*B.ε*r⁻¹^n := by
    simpa only [M,hk] using exterior_modulus_rate_jet Ht hd he₁ h s hr hy₀
  have hhΘ₁ (l : ℕ) (hl : 1+l ≤ 3) : ‖tubeJet B.T B.Θ 1 l 1 s y t‖ ≤ k*B.ε*L := by
    simpa only [hk,L,ite_true] using exterior_phase_rate_jet Ht hd (i := 1) (k := l) (by decide) hl s hr hy₀
  have hhΘ₂ : ‖tubeJet B.T B.Θ 2 0 1 s y t‖ ≤ k*B.ε/r := by
    simpa only [hk,Nat.reduceEqDiff,ite_false,Nat.cast_ofNat,show (1-2:ℝ) = -1 by norm_num,
      Real.rpow_neg_one,div_eq_mul_inv] using
        exterior_phase_rate_jet Ht hd (i := 2) (k := 0) (by decide) (by decide) s hr hy₀
  have hμN := timeNormalEnergyJet hT ht hQ hyQ Ht.tubeSmooth.2.2 hu
    (hμ 1 0 (by decide)) (hμ 2 0 (by decide)) (hμ 1 1 (by decide))
  have hΘN := timeNormalEnergyJet hT ht isOpen_ball hyU Ht.tubeSmooth.1 hu
    (hhΘ₁ 0 (by decide)) hhΘ₂ (hhΘ₁ 1 (by decide))
  have hμ₀ := timeValueEnergyJet hT ht hQ hyQ Ht.tubeSmooth.2.2
    (hμ 0 0 (by decide)) (hμ 1 0 (by decide)) (hμ 0 1 (by decide))
  have hi : 0 ≤ r⁻¹ := inv_nonneg.mpr hr₀.le
  have hi₁ : r⁻¹ ≤ 1 := (inv_le_one₀ hr₀).mpr hr₁
  have hi₂ : r⁻¹^2 ≤ r⁻¹ := by nlinarith only [mul_nonneg hi (sub_nonneg.mpr hi₁)]
  have hX : M*B.ε*r⁻¹ ≤ M*B.ε := mul_le_of_le_one_right (by positivity) hi₁
  have hY : M*B.ε ≤ M*B.ε*L := le_mul_of_one_le_right (by positivity) hL
  have hμGrad : M*B.ε*r⁻¹^2 ≤ M*B.ε/r := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hi₂ (by positivity)
  have hμLog : M*B.ε*r⁻¹^1 ≤ M*B.ε*L := by simpa only [pow_one] using hX.trans hY
  have hμN' := hμN.mono hμLog hμGrad hμLog
  let b (u : ℝ) (z : ℝ²) := fieldDivergence (B.Y · t) (B.point t u z)/2-lengthRate B t
  let β (u : ℝ) (z : ℝ²) := derivWithin (μ u z) (Icc 0 B.T) t + (b u z : ℂ)
  have hB : ‖b s y‖ ≤ N*B.ε*r := by
    rw [Real.norm_eq_abs]
    simpa only [N,hk,b] using materialLength_remainder H ht s hy
  obtain ⟨hb₀,hb₀B⟩ := materialLength_normal_grad H ht hd s hy
  obtain ⟨b₁,hb₁,hb₁B⟩ := materialLength_axial_grad H ht hd s hy
  have hBN : ‖fderiv ℝ (b s) y‖ ≤ N₁*B.ε := by simpa only [N₁,hk,N] using hb₀B
  have hBS : ‖fderiv ℝ (fun u ↦ b u y) s‖ ≤ N₂*B.ε*r := by
    rw [← norm_deriv_eq_norm_fderiv,hb₁.deriv,Real.norm_eq_abs]
    simpa only [N₂,N,hk] using hb₁B
  have hb : EnergyChartJet b s y (N*B.ε*r) (N₁*B.ε) (N₂*B.ε*r) :=
    ⟨⟨hb₀,hB,hBN⟩,⟨hb₁.differentiableAt,hB,hBS⟩⟩
  have hβ : EnergyChartJet β s y (E*B.ε*r) (E*B.ε) (E*B.ε*r) := by
    have h := hμ₀.add hb.ofReal
    apply h.mono <;> (try simp only [pow_zero,mul_one]) <;> dsimp only [E]
    · nlinarith only [le_mul_of_one_le_right (mul_nonneg hM he.le) hr₁,
        mul_nonneg (add_nonneg hN₁ hN₂) (mul_nonneg he.le hr₀.le)]
    · nlinarith only [hX,mul_nonneg (add_nonneg hN hN₂) he.le]
    · nlinarith only [le_mul_of_one_le_right (mul_nonneg hM he.le) hr₁,
        mul_nonneg (add_nonneg hN hN₁) (mul_nonneg he.le hr₀.le)]
  let F := liftExteriorFactor w B μ t i
  obtain ⟨hF,hFre⟩ := (show EnergyChartJet F s y (A/r) (A/r^2) (A/r) ∧ |(F s y).re| ≤ A/r^2 from
    hAB Ht hd he₁ i s y hr hy₀)
  let T (a : ℝ) (z : ℝ²) := fderiv ℝ (fun v ↦ derivWithin (μ a v) (Icc 0 B.T) t) z u +
    Complex.I*(fderiv ℝ (fun v ↦ derivWithin (B.Θ a v) (Icc 0 B.T) t) z u : ℝ)+β a z*F a z
  have hT₀ : EnergyChartJet T s y (J*B.ε*L) (J*B.ε/r) (J*B.ε*L) := by
    have h := (hμN'.add (hΘN.ofReal.const_mul Complex.I)).add (hβ.mul hF)
    have e₀ : E*B.ε*r*(A/r) = A*E*B.ε := calc
      _ = E*B.ε*A*(r*r⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hr₀.ne']; ring
    have e₁ : E*B.ε*r*(A/r^2) = A*E*B.ε/r := by field_simp [hr₀.ne']
    apply h.mono <;> simp only [Complex.norm_I,one_mul,e₀,e₁] <;> dsimp only [J]
    · nlinarith only [le_mul_of_one_le_right (show 0 ≤ A*E*B.ε by positivity) hL,
        mul_nonneg (show 0 ≤ A*E*B.ε by positivity) hL₀]
    · exact le_of_eq (by ring)
    · rw [mul_comm (A/r),e₀]
      nlinarith only [le_mul_of_one_le_right (show 0 ≤ 2*A*E*B.ε by positivity) hL]
  have hχ := (EnergyChartJet.normal_only (s := s) (hDB hR y)).ofReal
  have hχN : J*B.ε*L*(D/B.R) ≤ (4*D/d)*J*B.ε/r := by
    have h := phase_log_le he hr₀ hεr
    change B.ε*L ≤ 16/r at h
    have hR' : B.R = 4*d/B.ε := by rw [FilamentData.R,hBd]
    rw [hR']
    have h₀ := mul_le_mul_of_nonneg_left h (show 0 ≤ J*D*B.ε/(4*d) by positivity)
    refine le_trans ?_ (le_trans h₀ ?_)
    · apply le_of_eq
      field_simp [hd₀.ne',he.ne']
    · apply le_of_eq
      field_simp [hd₀.ne',hr₀.ne']
      ring
  have hC : J ≤ C := le_mul_of_one_le_left hJ (le_add_of_nonneg_right (by positivity))
  have hχT : EnergyChartJet (fun a z ↦ (matchingCutoff (B.R/4) z : ℂ)*T a z) s y
      (C*B.ε*L) (C*B.ε/r) (C*B.ε*L) := by
    apply (hχ.mul hT₀).mono
    · rw [one_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC he.le) hL₀
    · rw [one_mul]
      exact (add_le_add (le_refl (J*B.ε/r)) hχN).trans_eq (by unfold C; ring)
    · rw [one_mul,mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC he.le) hL₀
  have hGT (a : ℝ) (z : ℝ²) (hz : z ∈ Q) : G a z = (matchingCutoff (B.R/4) z : ℂ)*T a z := by
    have hzu : z ∈ U := mem_ball_zero_iff.mpr hz.2
    dsimp only [G,remainderBasisFactor,T,β,b,F]
    rw [normalTimeJet_first hT ht hQ hz Ht.tubeSmooth.2.2,
      normalTimeJet_first hT ht isOpen_ball hzu Ht.tubeSmooth.1,valueTimeJet_first hT ht hQ hz Ht.tubeSmooth.2.2]
  refine ⟨⟨hχT.normal.congr (by
    filter_upwards [hQ.mem_nhds hyQ] with z hz using (hGT s z hz).symm),
    hχT.axial.congr (Eventually.of_forall fun a ↦ (hGT a y hyQ).symm)⟩,?_⟩
  have hχ₀ := gram_cutoff_abs_le B y
  have hβr : |(β s y).re| ≤ E*B.ε*r := (Complex.abs_re_le_norm _).trans hβ.normal.value
  have hβi : |(β s y).im| ≤ M*B.ε := by
    simp only [β,Complex.add_im,Complex.ofReal_im,add_zero]
    simpa only [pow_zero,mul_one] using (Complex.abs_im_le_norm _).trans hμ₀.normal.value
  have hFi := (Complex.abs_im_le_norm (F s y)).trans hF.normal.value
  have hμr : |(fderiv ℝ (fun v ↦ derivWithin (μ s v) (Icc 0 B.T) t) y u).re| ≤ M*B.ε/r := by
    simpa only [pow_one,div_eq_mul_inv] using (Complex.abs_re_le_norm _).trans hμN.normal.value
  have hProd : |(β s y*F s y).re| ≤ (E*A+M*A)*B.ε/r := by
    rw [Complex.mul_re]
    have h₀ : |(β s y).re*(F s y).re| ≤ (E*B.ε*r)*(A/r^2) := by
      rw [abs_mul]
      exact mul_le_mul hβr hFre (abs_nonneg _) (by positivity)
    have h₁ : |(β s y).im*(F s y).im| ≤ M*B.ε*(A/r) := by
      rw [abs_mul]
      exact mul_le_mul hβi hFi (abs_nonneg _) (by positivity)
    exact ((abs_sub ..).trans (add_le_add h₀ h₁)).trans_eq (by field_simp [hr₀.ne'])
  have hTr : |(T s y).re| ≤ J*B.ε/r := by
    simp only [T,Complex.add_re,Complex.mul_re Complex.I,Complex.ofReal_im,Complex.ofReal_re,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]
    refine ((abs_add_le ..).trans (add_le_add hμr hProd)).trans ?_
    have hME : M ≤ E := by unfold E; linarith only [hN,hN₁,hN₂]
    have h := mul_le_mul_of_nonneg_right hME (show 0 ≤ A*B.ε/r by positivity)
    dsimp only [J]
    simp only [div_eq_mul_inv] at h ⊢
    nlinarith only [h,show 0 ≤ k*B.ε*r⁻¹ by positivity]
  rw [hGT s y hyQ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hχ₀).trans (hTr.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC he.le) hr₀.le))

end GPFilament.LiftRate

end
