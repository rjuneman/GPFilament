/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRemainderFields
import GPFilament.Linear.LiftRateRemainderDisc
import GPFilament.Linear.LiftRateSupport
import GPFilament.Linear.LiftEnergyTransverse
import GPFilament.Linear.RegionalDisc
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramJets

/-! # The transverse energy of the material remainder -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter
open scoped ContDiff Topology Interval

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem materialRemainder_zero_of_dist {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (hp : Periodic a B.L) {x : ℝ³} (hx : B.R/2 ≤ B.dist t x) :
    materialRemainder B a t x = 0 := by
  have hR := LiftGeometry.radius_pos (H t ht).toIsMovingTube
  have hx' : 15/64*B.R < B.dist t x := by linarith
  have hz (u : ℝ) (hu : u ∈ Icc 0 B.T) (z : ℝ³) (hz : 15/64*B.R ≤ B.dist u z) :
      B.lift u a z = 0 := ((lift_tube (H u hu).toIsMovingTube hu hp).2 z hz).2
  unfold materialRemainder timeLift
  rw [movingDeriv_zero_of_dist (H t ht).toIsMovingTube ht hz hx',hz t ht x hx'.le,smul_zero,sub_zero]

theorem remainder_transverse_eq_disc {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (hp : Periodic a B.L) :
    B.transverseEnergy t w (materialRemainder B a t) =
      B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, splitEnergy w B.R (B.reduced t w (materialRemainder B a t) s) := by
  have hR := LiftGeometry.radius_pos (H t ht).toIsMovingTube
  have hdist : Continuous (B.dist t) := Metric.continuous_infDist_pt _
  unfold FilamentData.transverseEnergy
  apply Eq.trans _ (add_zero _)
  congr 1
  calc
    _ = ∫ _ in {x : ℝ³ | B.R ≤ B.dist t x}, (0:ℝ) := by
      apply setIntegral_congr_fun (measurableSet_le measurable_const hdist.measurable)
      intro x hx
      change B.R ≤ B.dist t x at hx
      have he : quotient (B.V · t) (materialRemainder B a t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hdist.continuousAt.eventually (Ioi_mem_nhds
          (show B.R/2 < B.dist t x by linarith))] with z hz
        simp [quotient,materialRemainder_zero_of_dist H ht hp hz.le]
      dsimp only
      rw [he.eq_of_nhds,he.fderiv_eq]
      simp
    _ = 0 := integral_zero _ _

theorem remainder_transition_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ C ≥ 1, ∀ {z : ℝ² → ℂ} {y : ℝ²} {A : ℝ}, 0 ≤ A → 1 ≤ ‖y‖ →
      EnergyJet z y A A →
      ‖fderiv ℝ (planarQuotient w z) y‖ ≤ C*A ∧ |(planarQuotient w z y).im| ≤ C*A := by
  obtain ⟨D,hD,hDB⟩ := lift_vortex_jets_two hw
  let δ := w 1
  have hδ : 0 < δ := hw.pos one_pos
  let C := 1+δ⁻¹+δ⁻¹^2*D
  have hC : 1 ≤ C := by unfold C; nlinarith only [inv_nonneg.mpr hδ.le,mul_nonneg (sq_nonneg δ⁻¹) hD]
  refine ⟨C,hC,?_⟩
  intro z y A hA hy hz
  have hW : EnergyJet (GLSolvability.vortex w) y 1 D := by
    refine ⟨hw.toGL.contDiff_vortex.differentiable (by simp) y,lift_vortex_norm_le hw y,?_⟩
    have h := hDB 1 (by decide) y
    simp only [norm_iteratedFDeriv_one,pow_one] at h
    exact h.trans (mul_le_of_le_one_right hD (inv_le_one_of_one_le₀ (le_max_left _ _)))
  have hδ' : δ ≤ ‖Complex.I*GLSolvability.vortex w y‖ := by
    rw [norm_mul,Complex.norm_I,one_mul]
    exact lift_vortex_lower hw hy
  have h := hz.mul ((hW.const_mul Complex.I).inv hδ hδ')
  have hval := h.value
  have hgrad := h.gradient
  simp only [Complex.norm_I,one_mul] at hval hgrad
  simp only [planarQuotient,div_eq_mul_inv]
  unfold C
  exact ⟨hgrad.trans (by nlinarith only [hA]),(Complex.abs_im_le_norm _).trans
    (hval.trans (by nlinarith only [hA,mul_nonneg (mul_nonneg (sq_nonneg δ⁻¹) hD) hA]))⟩

set_option maxHeartbeats 850000 in
theorem materialRemainder_transverse_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ∃ C ≥ 0, ∃ R₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T),
      B.d = d → B.ε ≤ 1 → 1 ≤ |Real.log B.ε| → K*B.ε*|Real.log B.ε| ≤ 1 →
      B.ε^(3/4:ℝ) ≤ 1/2 → R₀ ≤ B.R →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        B.transverseEnergy t w (materialRemainder B a t) ≤ C*(B.c*|Real.log B.ε|)*B.coeffSq a := by
  obtain ⟨C₀,hC₀,hCore⟩ := core_remainder_reduced_jet hw K
  obtain ⟨C₁,hC₁,hExt⟩ := exterior_remainder_sum_jet hw K P d hd₀ hd₁
  obtain ⟨D,hD,hAnn⟩ := remainder_transition_jet hw
  obtain ⟨F,hF,R₁,hR₁,hDisc⟩ := splitEnergy_le_core_and_exterior hw K
  obtain ⟨R₂,hR₂,hI⟩ := Regional.splitEnergy_integrable hw
  let M := 2+|Real.log (4*d)|
  let C := F*((D*C₀)^2+M*C₁^2)
  refine ⟨C,by unfold C M; positivity,max R₁ R₂, hR₁.trans_le (le_max_left _ _),?_⟩
  intro B μ H t ht hd he hlog hsmall hm hR a ha hp
  have Ht := H t ht
  have hS := Ht.toIsRateBackground.toIsStaticBackground
  have hd' := hd.trans_le hd₁
  have hR₁' := (le_max_left _ _).trans hR
  have hR₂' := (le_max_right _ _).trans hR
  have hRpos := hR₁.trans_le hR₁'
  have hp₁ := Ht.scales.2.2.2.2.2.1
  have hpK := Ht.scales.2.2.2.2.2.2.1
  have hpR : 2*B.r₁ < B.R := by linarith only [hp₁,Ht.scales.2.2.2.2.2.2.2.1]
  have he₀ := Ht.scales.2.2.2.1
  let ell := |Real.log B.ε|
  have hRlog : 1+Real.log B.R ≤ M*ell^2 := by
    have helog := Real.log_nonpos he₀.le he
    have hlogB : Real.log B.R = Real.log (4*d) - Real.log B.ε := by
      change Real.log (4*B.d/B.ε) = _
      rw [hd,Real.log_div (by positivity) he₀.ne']
    have hEll : -Real.log B.ε = ell := (abs_of_nonpos helog).symm
    rw [hlogB,sub_eq_add_neg,hEll]
    have hc : 0 ≤ 1+|Real.log (4*d)| := by positivity
    have hs : 1 ≤ ell^2 := by nlinarith only [hlog,sq_nonneg (ell-1)]
    have he' : ell ≤ ell^2 := by nlinarith only [mul_nonneg (show 0 ≤ ell by positivity) (sub_nonneg.mpr hlog)]
    unfold M
    nlinarith only [he',mul_nonneg hc (sub_nonneg.mpr hs),le_abs_self (Real.log (4*d))]
  have hz := materialRemainder_sobolev Ht ha hp
  obtain ⟨Z,hZ,hZe⟩ := Regional.extend_reduced hS hw hm hz.1
  have hpoint (s : ℝ) :
      splitEnergy w B.R (B.reduced t w (materialRemainder B a t) s) ≤ C*(B.c*ell)*‖a s‖^2 := by
    let z := B.reduced t w (materialRemainder B a t) s
    let A := D*C₀*(B.ε*ell)*‖a s‖
    let G := C₁*B.ε*‖a s‖
    have hA : 0 ≤ A := by unfold A ell; positivity [zero_le_one.trans hD]
    have hG : 0 ≤ G := by unfold G; positivity
    have hz' : ContDiffOn ℝ ∞ z (ball (0:ℝ²) (2*B.R)) := by
      let S : ℝ² → ℝ × ℝ² := fun y ↦ (s,y)
      have hS' : ContDiff ℝ ∞ S := contDiff_const.prodMk contDiff_id
      have hmS : MapsTo S (ball (0:ℝ²) (2*B.R)) (Regional.U B) := fun y hy ↦
        ⟨mem_univ _,by simpa only [Regional.radius,LiftGeometry.radius_eq] using hy⟩
      change ContDiffOn ℝ ∞ ((fun p : ℝ × ℝ² ↦ B.reduced t w (materialRemainder B a t) p.1 p.2) ∘ S) _
      exact (Regional.reduced_smooth hS hw hm hz.1).comp hS'.contDiffOn hmS
    have hball : closedBall (0:ℝ²) B.R ⊆ ball 0 (2*B.R) := closedBall_subset_ball (by linarith)
    have hc (y : ℝ²) (hy : ‖y‖ ≤ 2*B.r₁) : EnergyJet z y (C₀*(B.ε*ell)*‖a s‖) (C₀*(B.ε*ell)*‖a s‖) :=
      hCore H ht hd' hm hlog hsmall ha hp s y hy
    have hAnn' (y : ℝ²) (_hy : y ∈ ball 0 B.R) (hr : B.r₁ ≤ ‖y‖) (hr' : ‖y‖ ≤ 2*B.r₁) :
        ‖fderiv ℝ (planarQuotient w z) y‖ ≤ A ∧ |(planarQuotient w z y).im| ≤ A := by
      simpa only [A,mul_assoc] using hAnn (by positivity : 0 ≤ C₀*(B.ε*ell)*‖a s‖) (hp₁.trans hr) (hc y hr')
    have hExt' (y : ℝ²) (hy : y ∈ ball 0 B.R) (hr : 2*B.r₁ < ‖y‖) :
        ‖fderiv ℝ (planarQuotient w z) y‖ ≤ G/‖y‖ ∧ |(planarQuotient w z y).im| ≤ G/‖y‖ := by
      have ⟨hJet,hRe⟩ := hExt H ht hd he ha s y (by linarith) hy
      have hEq : planarQuotient w z =ᶠ[𝓝 y] fun x ↦ -Complex.I*remainderFactor w B μ a t s x := by
        filter_upwards [isOpen_ball.mem_nhds hy,
          (isOpen_lt continuous_const continuous_norm).mem_nhds hr] with x hx hx'
        exact remainder_planarQuotient_eq hw Ht hd' ha hp s hx'.le hx
      have hN := ((hJet.normal.const_mul (-Complex.I)).congr hEq.symm).gradient
      simp only [norm_neg,Complex.norm_I,one_mul] at hN
      have hv : |(planarQuotient w z y).im| = |(remainderFactor w B μ a t s y).re| := by
        rw [hEq.eq_of_nhds]
        simp [Complex.mul_im]
      refine ⟨hN.trans_eq (by unfold G; ring),?_⟩
      rw [hv]
      exact hRe.trans_eq (by unfold G; ring)
    have hsmall' : C₀*(B.ε*ell)*‖a s‖ ≤ A := by
      have h := le_mul_of_one_le_left (show 0 ≤ C₀*(B.ε*ell)*‖a s‖ by positivity) hD
      exact h.trans_eq (by unfold A; ring)
    have hD' := hDisc hp₁ hpK hR₁' hpR isOpen_ball hball hz' hA hG
      (fun y _ hy ↦ ⟨(hc y hy).value.trans hsmall',(hc y hy).gradient.trans hsmall'⟩) hAnn' hExt'
    refine hD'.trans ?_
    have h := mul_le_mul_of_nonneg_right hRlog (sq_nonneg G)
    have hh := mul_le_mul_of_nonneg_left (add_le_add (le_refl (A^2)) h) hF
    refine hh.trans_eq ?_
    change F*(A^2+(M*ell^2)*G^2) = C*(B.ε^2*ell*ell)*‖a s‖^2
    unfold C A G
    ring
  have hint : IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w (materialRemainder B a t) s)) volume 0 B.L := by
    have hh := hI hR₂' hZ B.L Ht.scales.1.le
    have hg : (fun s ↦ splitEnergy w B.R (fun y ↦ Z (s,y))) =
        fun s ↦ splitEnergy w B.R (B.reduced t w (materialRemainder B a t) s) :=
      funext fun s ↦ DiscPhase.splitEnergy_agree hRpos (hZe s)
    rwa [hg] at hh
  rw [remainder_transverse_eq_disc H ht hp]
  unfold FilamentData.coeffSq
  calc
    _ ≤ B.ε⁻¹ * ∫ s in (0:ℝ)..B.L, C*(B.c*ell)*‖a s‖^2 :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on Ht.scales.1.le hint
        (((ha.continuous.norm.pow 2).const_mul _).intervalIntegrable 0 B.L) (fun s _ ↦ hpoint s))
        (inv_nonneg.mpr he₀.le)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

end GPFilament.LiftRate

end
