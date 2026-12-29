/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DerivativeJets
public import GPFilament.Linear.DerivativeTube

/-! # Control of the spatial quotient energy -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Derivative

open Regional Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def phaseCar (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) : ℝ :=
  aSpace B t x*(‖fderiv ℝ (ψ B t h) x‖^2+(ψ B t h x).im^2)

theorem phaseCar_nonneg (h : ℝ³ → ℂ) (x : ℝ³) : 0 ≤ phaseCar B t h x :=
  mul_nonneg (cut_mem B _).1 (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem phaseCar_continuous (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    Continuous (phaseCar B t h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : B.r₁ ≤ B.dist t x
  · have hc := quotient_contDiffAt H hh ha hV hx
    exact (aSpace_smooth H).continuous.continuousAt.mul
      ((((hc.fderiv_right (m := 0) (by simp)).continuousAt.norm).pow 2).add
        ((Complex.imCLM.continuous.continuousAt.comp hc.continuousAt).pow 2))
  · apply (show ContinuousAt (fun _ : ℝ³ ↦ (0:ℝ)) x from continuousAt_const).congr_of_eventuallyEq
    have hb := (isOpen_lt (continuous_axisDist (B.curve t)) continuous_const).mem_nhds (lt_of_not_ge hx)
    filter_upwards [hb] with y hy
    unfold phaseCar aSpace
    rw [cut_zero H (show 0 ≤ B.dist t y from infDist_nonneg) hy.le,zero_mul]

theorem phaseCar_integrable (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    Integrable (phaseCar B t h) := by
  let S := {x | B.r₁ ≤ B.dist t x}
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_axisDist (B.curve t))).measurableSet
  obtain ⟨hm,hg⟩ := quotientL2 H ha hV hh
  have hC := phaseCar_continuous H ha hV hh.1
  have hI : IntegrableOn (phaseCar B t h) S := by
    apply (hg.add hm).mono' hC.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (phaseCar_nonneg h x)]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (ψ B t h x)) 2
    rw [sq_abs] at hb
    exact (mul_le_of_le_one_left (show 0 ≤ ‖fderiv ℝ (ψ B t h) x‖^2+(ψ B t h x).im^2 by positivity)
      (cut_mem B _).2).trans (add_le_add le_rfl hb)
  apply ((integrable_indicator_iff hS).2 hI).congr
  exact .of_forall fun x ↦ by
    by_cases hx : x ∈ S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,phaseCar,aSpace,cut_zero H (show 0 ≤ B.dist t x from infDist_nonneg) (le_of_not_ge hx),zero_mul]

theorem phaseCar_eq (H : IsStaticBackground w K B t) {h : ℝ³ → ℂ} {x : ℝ³}
    (hx : 2*B.r₁ ≤ B.dist t x) :
    phaseCar B t h x = ‖fderiv ℝ (ψ B t h) x‖^2+(ψ B t h x).im^2 := by
  unfold phaseCar aSpace
  rw [cut_one H hx,one_mul]

set_option maxHeartbeats 1000000 in
theorem phase_control (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) → C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L →
      B.ε^(3/4:ℝ)*headDiscMass B t w h ≤ energy B t w h →
      (∫ x, phaseCar B t h x) ≤ C*energy B t w h := by
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  obtain ⟨D,hD,hJets⟩ := phase_jet_control hw K
  obtain ⟨T,hT,hTube⟩ := tube_control hw K
  let C := 16+T*(3*a⁻¹^2+6*D)+D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro B t H he hpow hsmall h hh hi hMass
  let δ := B.ε^(7/8:ℝ)
  let U := tubeSet B t
  let E := energy B t w h
  let M := headDiscMass B t w h
  let f := phaseCar B t h
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hδM : δ*M ≤ E := (mul_le_mul_of_nonneg_right hpow (headDiscMass_nonneg H h)).trans hMass
  have hV := hA H he
  have hC' : D ≤ C := le_add_of_nonneg_left (by positivity)
  have hsmall' : D*δ ≤ 1 := (mul_le_mul_of_nonneg_right hC' hδ).trans hsmall
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
  have hLoc : (∫ x in U, f x) ≤ T*((3*a⁻¹^2+3*D)*E+(3*D*δ)*M) := by
    have h := hTube H he hh hi (phaseCar_continuous H ha hV hh.1) (phaseCar_nonneg h)
      (p := 3*a⁻¹^2) (q := 0) (r := 3*D) (m := 3*D*δ) (by positivity) le_rfl (by positivity)
      (by positivity) ?_
    · simpa only [add_zero,zero_add] using h
    · intro s y hy
      let x := B.point t s y
      let z := B.reduced t w h s
      let b := B.cut ‖y‖
      let F := fderiv ℝ (ψ B t h) x
      let uIm := (ψ B t h x).im
      let Y := tangentialDensity B t h s y
      let P := phaseErrorDensity w z y
      let M₀ := headWeight B z y
      have hy' := hy.trans hRR
      have hdist : B.dist t x = ‖y‖ := dist_point H s hy'
      have hb₀ : 0 ≤ b := (cut_mem B _).1
      have hb₁ : b ≤ 1 := (cut_mem B _).2
      have hP : 0 ≤ P := indicator_nonneg (fun _ _ ↦ by unfold planarGradSq; positivity) _
      have hM : 0 ≤ M₀ := indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
      have hY : 0 ≤ Y := add_nonneg (mul_nonneg (sub_nonneg.mpr hb₁) (sq_nonneg _))
        (mul_nonneg hb₀ (by positivity))
      change aSpace B t x*(‖F‖^2+uIm^2) ≤ 3*a⁻¹^2*Y+0*coreErrorDensity B z y+3*D*P+3*D*δ*M₀
      rw [aSpace,hdist]
      change b*(‖F‖^2+uIm^2) ≤ _
      by_cases hyr : B.r₁ < ‖y‖
      · let J := planGrad B t h (s,y)
        let S := ‖F (B.tangent t s)‖^2
        have hframe : ‖F‖^2 ≤ 3*(S+J) := norm_sq_le_frame H s F
        have hphase := hJets H he hsmall' hh.1 s hyr hy'
        have hP' : P = planarGradSq (planarQuotient w z) y+(planarQuotient w z y).im^2 :=
          indicator_of_mem (fun hy₁ ↦ by linarith [mem_ball_zero_iff.mp hy₁,hyr,H.scales.2.2.2.2.2.1]) _
        change J+uIm^2 ≤ D*(planarGradSq (planarQuotient w z) y+(planarQuotient w z y).im^2)+D*δ*_
          at hphase
        rw [← hP'] at hphase
        have hM' : (closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y ≤ M₀ := by
          by_cases hmem : y ∈ closedBall (0:ℝ²) (2*B.r₁)
          · have hy₂ := mem_closedBall_zero_iff.mp hmem
            rw [indicator_of_mem hmem,show M₀ = ‖z y‖^2 from indicator_of_mem
              (mem_ball_zero_iff.mpr (by linarith [hy₂,(scales H).2.2.1])) _]
          · rw [indicator_of_notMem hmem]; exact hM
        have hPh : J+uIm^2 ≤ D*P+D*δ*M₀ := hphase.trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM' (by positivity)))
        have hA' : a ≤ ‖V B t x‖ := hV x (by rw [hdist]; exact hyr.le)
        have hLong : b*S ≤ a⁻¹^2*Y := by
          have hA₂ : a^2 ≤ ‖V B t x‖^2 := pow_le_pow_left₀ ha.le hA' 2
          have hY' : b*(‖V B t x‖^2*S) ≤ Y := le_add_of_nonneg_left
            (mul_nonneg (sub_nonneg.mpr hb₁) (sq_nonneg _))
          have hB := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA₂ (sq_nonneg ‖F (B.tangent t s)‖)) hb₀
          have hh := mul_le_mul_of_nonneg_left (hB.trans hY') (sq_nonneg a⁻¹)
          calc
            b*S = a⁻¹^2*(b*(a^2*S)) := by field_simp [ha.ne']
            _ ≤ _ := hh
        have hF := mul_le_mul_of_nonneg_left (show ‖F‖^2+uIm^2 ≤ 3*S+3*(J+uIm^2) by linarith only [hframe,sq_nonneg uIm]) hb₀
        have hP₀ : 0 ≤ D*P+D*δ*M₀ := by positivity
        have hP₁ := (mul_le_mul_of_nonneg_left hPh hb₀).trans (mul_le_of_le_one_left hP₀ hb₁)
        nlinarith only [hF,hP₁,hLong]
      · rw [show b = 0 from cut_zero H (norm_nonneg _) (le_of_not_gt hyr),zero_mul,zero_mul,add_zero]
        positivity
  have hGlob := phaseCar_integrable H ha hV hh
  have hU : MeasurableSet U := tubeSet_measurable
  have hOut : (∫ x in Uᶜ, f x) ≤ 16*outEnergy B t h := by
    have hI := (outside_energy H ha hV hh).1
    change (∫ x in Uᶜ, f x) ≤ 16*∫ x in {x | B.R ≤ B.dist t x}, outDensity B t h x
    have hEq : Uᶜ = {x | B.R ≤ B.dist t x} := by ext x; change (¬ B.dist t x < B.R) ↔ _; exact not_lt
    rw [hEq,← integral_const_mul]
    apply setIntegral_mono_on hGlob.integrableOn (hI.const_mul 16) (hEq ▸ hU.compl)
    intro x hx
    have hx : B.R ≤ B.dist t x := hx
    have hr : 2*B.r₁ ≤ B.dist t x := (by linarith [(scales H).2.2.1,(scales H).2.2.2.2.2] : 2*B.r₁ ≤ B.R).trans hx
    rw [phaseCar_eq H hr]
    have hv := (H.outside x hx).1.1
    have hv₂ : (1/4:ℝ) ≤ ‖V B t x‖^2 := (by norm_num : (1/4:ℝ) = (1/2)^2).le.trans
      (pow_le_pow_left₀ (by norm_num) hv 2)
    have hv₄ : (1/16:ℝ) ≤ ‖V B t x‖^2*‖V B t x‖^2 :=
      (by norm_num : (1/16:ℝ) = 1/4*(1/4)).le.trans (mul_le_mul hv₂ hv₂ (by norm_num) (sq_nonneg _))
    unfold outDensity
    nlinarith only [mul_le_mul_of_nonneg_right hv₂ (sq_nonneg ‖fderiv ℝ (ψ B t h) x‖),
      mul_le_mul_of_nonneg_right hv₄ (sq_nonneg (ψ B t h x).im),sq_nonneg ‖fderiv ℝ (ψ B t h) x‖]
  rw [← integral_add_compl hU hGlob]
  refine (add_le_add hLoc hOut).trans ?_
  have hE : 0 ≤ E := energy_nonneg H h
  have hOutE : outEnergy B t h ≤ E := by
    unfold E energy
    rw [transverseEnergy_eq]
    linarith only [inEnergy_nonneg H h,longForm_nonneg H h]
  have hM' := mul_le_mul_of_nonneg_left hδM (show 0 ≤ T*(3*D) by positivity)
  change _ ≤ C*E
  dsimp only [C]
  nlinarith only [hM',hOutE,mul_nonneg hD.le hE]

end GPFilament.Derivative

end
