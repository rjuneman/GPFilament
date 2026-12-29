/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRemainderChart
import GPFilament.Linear.LiftEnergyCoreJets
import GPFilament.Linear.DiscPhaseBase
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramJets

/-! # Raw, reduced, and quotient charts for the material remainder -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem raw_remainder_core_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T),
      B.d ≤ 1 → B.ε ≤ 1 → 1 ≤ |Real.log B.ε| → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → ∀ s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        let E := B.ε*|Real.log B.ε|
        EnergyChartJet (fun u z ↦ materialRemainder B a t (B.point t u z)) s y
          (C*E*‖a s‖) (C*E*‖a s‖) (C*E*(‖a s‖+‖deriv a s‖)) := by
  obtain ⟨A,hA,hAB⟩ := core_remainder_sum_jet hw K
  let k := max 0 K
  let C := (2+k)*A
  refine ⟨C,by unfold C; positivity,?_⟩
  intro P B μ H t ht hd he hlog hsmall a ha hp s y hy E
  have Ht := H t ht
  have he₀ := Ht.scales.2.2.2.1
  have hK := zero_lt_one.trans_le (gram_background_K Ht)
  have hk : k = K := max_eq_right hK.le
  have hyR : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
    linarith only [Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]))
  have hyS := mem_ball_zero_iff.mpr (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hyR).le).2
  let Φ (u : ℝ) (z : ℝ²) := B.Θ u z t
  have hΦ : EnergyChartJet Φ s y ‖Φ s y‖ 1 K := by
    have hN := (tube_slice_contDiffAt ht s isOpen_ball hyS Ht.tubeSmooth.1).differentiableAt (by simp)
    have hS : ContDiffOn ℝ ∞ (fun u ↦ Φ u y) univ := Ht.tubeSmooth.1.comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).contDiffOn
      (fun u _ ↦ ⟨⟨mem_univ _,hyS⟩,ht⟩)
    have hP := Ht.corePhase s y (mem_closedBall_zero_iff.mpr hy)
    refine ⟨⟨hN,le_rfl,hP.1.trans (Real.rpow_le_one he₀.le he (by norm_num))⟩,
      ⟨(contDiffOn_univ.mp hS).differentiable (by simp) s,le_rfl,?_⟩⟩
    rw [← norm_deriv_eq_norm_fderiv,Real.norm_eq_abs]
    exact hP.2
  have hpNorm : ‖Complex.exp (Complex.I * (Φ s y : ℂ))‖ ≤ 1 := by
    simp [Complex.norm_exp,Complex.mul_re]
  let F (u : ℝ) (z : ℝ²) := Complex.exp (Complex.I*(Φ u z : ℂ))*∑ i, (a u i : ℂ)*coreRemainder B t i u z
  have hF : EnergyChartJet F s y (C*E*‖a s‖) (C*E*‖a s‖) (C*E*(‖a s‖+‖deriv a s‖)) := by
    have h := ((hΦ.ofReal.const_mul Complex.I).exp hpNorm).mul (hAB H ht hd hlog hsmall ha s y hy)
    apply h.mono <;> simp only [Complex.norm_I,one_mul] <;> dsimp only [C]
    · nlinarith only [show 0 ≤ A*E*‖a s‖ by unfold E; positivity,
        show 0 ≤ k*A*E*‖a s‖ by unfold E; positivity]
    · nlinarith only [show 0 ≤ k*A*E*‖a s‖ by unfold E; positivity]
    · rw [hk]
      nlinarith only [show 0 ≤ A*E*‖a s‖ by unfold E; positivity,
        show 0 ≤ A*E*‖deriv a s‖ by unfold E; positivity,
        show 0 ≤ K*A*E*‖deriv a s‖ by unfold E; positivity]
  exact ⟨hF.normal.congr (by filter_upwards [isOpen_ball.mem_nhds hyR] with z hz using
    (materialRemainder_core_sum Ht ha hp s hz).symm),
    hF.axial.congr (Eventually.of_forall fun u ↦ (materialRemainder_core_sum Ht ha hp u hyR).symm)⟩

theorem core_remainder_reduced_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T),
      B.d ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → 1 ≤ |Real.log B.ε| → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → ∀ s (y : ℝ²), ‖y‖ ≤ 2*B.r₁ →
        let E := B.ε*|Real.log B.ε|
        EnergyJet (B.reduced t w (materialRemainder B a t) s) y (C*E*‖a s‖) (C*E*‖a s‖) := by
  obtain ⟨A,hA,hAB⟩ := core_remainder_sum_jet hw K
  obtain ⟨D,hD,hDB⟩ := lift_core_jet_bounds hw
  obtain ⟨M,hM,hMB⟩ := lift_vortex_jets_two hw
  obtain ⟨L,hL,hLB⟩ := lift_core_cutoff_jet
  let δ := w 1 / 2
  let N := 2+δ⁻¹ + L+L*δ⁻¹ + (δ⁻¹^2*D+δ⁻¹*M)
  let C := 2*N*A
  have hδ : 0 < δ := half_pos (hw.pos one_pos)
  have hN : 0 ≤ N := by unfold N; positivity
  have hNA : 1 ≤ 2*N := by
    unfold N
    nlinarith only [inv_nonneg.mpr hδ.le,hL,mul_nonneg hL (inv_nonneg.mpr hδ.le),
      mul_nonneg (sq_nonneg δ⁻¹) hD,mul_nonneg (inv_nonneg.mpr hδ.le) hM]
  refine ⟨C,by unfold C; positivity,?_⟩
  intro P B μ H t ht hd hm hlog hsmall a ha hp s y hy E
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have he := Ht.scales.2.2.2.1
  have hyR : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
    linarith only [hy,Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]))
  have hyS : ‖y‖ < Regional.radius B := (gram_scaled_radius Ht hd (mem_ball_zero_iff.mp hyR).le).2
  let F (z : ℝ²) := ∑ i, (a s i : ℂ)*coreRemainder B t i s z
  let z := B.reduced t w (materialRemainder B a t) s
  let ψ (v : ℝ²) := (((1-B.cut ‖v‖ : ℝ) : ℂ)+(B.cut ‖v‖ : ℂ)*(GLSolvability.vortex w v/B.v s v t))
  have hz (v : ℝ²) (hv : v ∈ ball 0 B.R) : z v = ψ v*F v := by
    dsimp only [z]
    rw [FilamentData.reduced,materialRemainder_core_sum Ht ha hp s hv]
    change ψ v * Complex.exp (-Complex.I * (B.Θ s v t : ℂ)) *
      (Complex.exp (Complex.I * (B.Θ s v t : ℂ)) * F v) = ψ v * F v
    rw [neg_mul,Complex.exp_neg,mul_assoc,← mul_assoc (Complex.exp _)⁻¹,
      inv_mul_cancel₀ (Complex.exp_ne_zero _),one_mul]
  have hf : EnergyJet F y (A*E*‖a s‖) (A*E*‖a s‖) := (hAB H ht hd hlog hsmall ha s y hy).normal
  have hC : A*E*‖a s‖ ≤ C*E*‖a s‖ := by
    have h := le_mul_of_one_le_left (show 0 ≤ A*E*‖a s‖ by unfold E; positivity) hNA
    exact h.trans_eq (by unfold C; ring)
  by_cases hr : ‖y‖ < B.r₁
  · have hEq : F =ᶠ[𝓝 y] z := by
      filter_upwards [isOpen_ball.mem_nhds hyR,isOpen_lt continuous_norm continuous_const |>.mem_nhds hr] with v hv hvr
      rw [hz v hv]
      simp only [ψ,Regional.cut_zero Hs (norm_nonneg v) hvr.le,sub_zero,Complex.ofReal_one,
        Complex.ofReal_zero,zero_mul,add_zero,one_mul]
    exact (hf.congr hEq).mono hC hC
  · have hr' := le_of_not_gt hr
    have hr₁ := Ht.scales.2.2.2.2.2.1.trans hr'
    have hr₀ := zero_lt_one.trans_le hr₁
    have hV : δ ≤ ‖B.v s y t‖ := by
      unfold δ
      exact (div_le_div_of_nonneg_right
        (hw.toGL.strictMonoOn.monotoneOn (by norm_num) hr₀.le hr₁) (by norm_num)).trans
          (Regional.modulus_bounds Hs hw hm s hyS hr').1
    have hv := (hDB Ht hsmall 0 s y hy).1.normal
    have hW : EnergyJet (GLSolvability.vortex w) y 1 M := by
      refine ⟨hw.toGL.contDiff_vortex.differentiable (by simp) y,lift_vortex_norm_le hw y,?_⟩
      have h := hMB 1 (by decide) y
      simp only [norm_iteratedFDeriv_one,pow_one] at h
      exact h.trans (mul_le_of_le_one_right hM (inv_le_one_of_one_le₀ (le_max_left _ _)))
    have hu : EnergyJet (fun v ↦ (B.cut ‖v‖ : ℂ)) y 1 L :=
      (hLB B Ht.scales.2.2.2.2.2.1 y).ofReal
    have hψ := ((EnergyJet.const (1:ℂ) y).sub hu).add (hu.mul (hW.mul (hv.inv hδ hV)))
    have hψ' : EnergyJet ψ y N N := by
      simp only [ψ,Complex.ofReal_sub,Complex.ofReal_one,div_eq_mul_inv]
      apply hψ.mono
      · simp only [norm_one,one_mul]
        unfold N
        nlinarith only [hL,mul_nonneg hL (inv_nonneg.mpr hδ.le),
          mul_nonneg (sq_nonneg δ⁻¹) hD,mul_nonneg (inv_nonneg.mpr hδ.le) hM]
      · simp only [one_mul,zero_add]
        unfold N
        nlinarith only [inv_nonneg.mpr hδ.le]
    have hZ := (hψ'.mul hf).congr (by filter_upwards [isOpen_ball.mem_nhds hyR] with v hv using (hz v hv).symm)
    apply hZ.mono <;> unfold C
    · nlinarith only [show 0 ≤ N*A*E*‖a s‖ by unfold E; positivity]
    · exact le_of_eq (by ring)

theorem materialRemainder_quotient_eq {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) {a : ℝ → ℝ²}
    (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    quotient (B.V · t) (materialRemainder B a t) (B.point t s y) =
      -Complex.I*remainderFactor w B μ a t s y := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hf := H.tubeField t ht s y (mem_ball_zero_iff.mpr (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2)
  have hV : B.V (B.point t s y) t ≠ 0 := by
    rw [hf.1,hf.2 (by linarith only [hr,H.scales.2.2.2.2.2.1])]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
      (hw.toGL.vortex_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr))))
      (Complex.exp_ne_zero _))
  unfold quotient
  dsimp only
  rw [exterior_materialRemainder_eq hw H hd ha hp s hr hy]
  field_simp [hV,Complex.I_ne_zero]
  simp

theorem remainder_planarQuotient_eq {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) {a : ℝ → ℝ²}
    (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) (s : ℝ) {y : ℝ²}
    (hr : 2*B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    planarQuotient w (B.reduced t w (materialRemainder B a t) s) y =
      -Complex.I*remainderFactor w B μ a t s y := by
  have hW : GLSolvability.vortex w y ≠ 0 := hw.toGL.vortex_ne_zero
    (norm_pos_iff.mp (by linarith only [hr,H.scales.2.2.2.2.2.1]))
  unfold planarQuotient
  rw [exterior_materialRemainder_reduced hw H hd ha hp s hr hy]
  field_simp [hW,Complex.I_ne_zero]
  simp

end GPFilament.LiftRate

end
