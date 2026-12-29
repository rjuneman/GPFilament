/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalCoreEnergy

/-! # Phase masses on the shell adjoining the exterior -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior Moving PhaseForm DiscCoercivity DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem reCLM_norm_le : ‖Complex.reCLM‖ ≤ 1 :=
  Complex.reCLM.opNorm_le_bound (by norm_num) (fun z ↦ by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm z)

theorem imCLM_norm_le : ‖Complex.imCLM‖ ≤ 1 :=
  Complex.imCLM.opNorm_le_bound (by norm_num) (fun z ↦ by
    simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z)

theorem component_L2 (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h)
    (F : ℂ →L[ℝ] ℝ) (hF : ‖F‖ ≤ 1) :
    let S := {x | B.r₁ ≤ B.dist t x}
    let u := fun x ↦ F (ψ B t h x)
    ContDiffOn ℝ ∞ u S ∧ IntegrableOn (fun x ↦ u x^2) S ∧
      IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖^2) S ∧
      ∀ x ∈ S, ‖fderiv ℝ u x‖^2 ≤ ‖fderiv ℝ (ψ B t h) x‖^2 := by
  let S := {x | B.r₁ ≤ B.dist t x}
  let u := fun x ↦ F (ψ B t h x)
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_axisDist (B.curve t))).measurableSet
  have huc (x : ℝ³) (hx : x ∈ S) : ContDiffAt ℝ ∞ u x :=
    F.contDiff.comp_contDiffAt x (quotient_contDiffAt H hh.1 ha hV hx)
  obtain ⟨hm,hg⟩ := quotientL2 H ha hV hh
  have h₁ (x : ℝ³) : u x^2 ≤ ‖ψ B t h x‖^2 := by
    have H := (F.le_opNorm (ψ B t h x)).trans (mul_le_of_le_one_left (norm_nonneg _) hF)
    have H' := pow_le_pow_left₀ (norm_nonneg _) H 2
    simpa only [Real.norm_eq_abs,sq_abs] using H'
  have h₂ (x : ℝ³) (hx : x ∈ S) : ‖fderiv ℝ u x‖^2 ≤ ‖fderiv ℝ (ψ B t h) x‖^2 := by
    let A := fderiv ℝ (ψ B t h) x
    have hd := (quotient_contDiffAt H hh.1 ha hV hx).differentiableAt (by simp)
    rw [show fderiv ℝ u x = F.comp A from (F.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.opNorm_comp_le F A).trans
      (mul_le_of_le_one_left (norm_nonneg _) hF)) 2
  have hu : ContDiffOn ℝ ∞ u S := fun x hx ↦ (huc x hx).contDiffWithinAt
  have hd : ContinuousOn (fderiv ℝ u) S := fun x hx ↦
    (((huc x hx).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  exact ⟨hu,hm.mono' ((hu.continuousOn.pow 2).aestronglyMeasurable hS)
      (.of_forall fun x ↦ by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h₁ x),
    hg.mono' ((hd.norm.pow 2).aestronglyMeasurable hS) (by
      filter_upwards [ae_restrict_mem hS] with x hx
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using h₂ x hx),h₂⟩

theorem shell_mass (hw : IsVortexProfile w) (K : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t → B.d = d →
      B.ε ^ (3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L →
      IntervalIntegrable (fun s ↦ shellMass w B.R (B.reduced t w h s)) volume 0 B.L ∧
      B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, shellMass w B.R (B.reduced t w h s)) ≤
        C * (B.transverseEnergy t w h + B.farForm t h) := by
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  obtain ⟨Cg,hCg,hGrad⟩ := gradient_far hw K
  obtain ⟨Cs,hShell⟩ := exterior_shell K
  let C := (2 * |K|)*(max Cs 0)*((|K|^2/(4*d))^(2/3:ℝ))*Cg
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B t H hdB hε h hh hiDisc
  have hK := (scales H).1
  have he := (scales H).2.1
  have hR := (scales H).2.2.2.1
  have hRa := (scales H).2.2.2.2.2
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  let r := B.R/4
  have hr : 0 < r := div_pos hR (by norm_num)
  have hr₁ : B.r₁ ≤ r/2 := by dsimp [r]; linarith
  let u (x : ℝ³) := (ψ B t h x).re
  let A := {x | r < B.dist t x}
  let S := {x | B.R/2 < B.dist t x ∧ B.dist t x < B.R}
  let Q (s : ℝ) (y : ℝ²) := u (B.point t s y)^2
  let E := B.transverseEnergy t w h + B.farForm t h
  have hE : 0 ≤ E := add_nonneg (transverseEnergy_nonneg H h) (farForm_nonneg H h)
  have hV := hA H hε
  obtain ⟨hu,huI,hudI,hud⟩ := component_L2 H ha hV hh Complex.reCLM reCLM_norm_le
  have hsub : A ⊆ {x | B.r₁ ≤ B.dist t x} := fun x hx ↦ by
    exact hr₁.trans ((show r/2 ≤ r by linarith).trans (le_of_lt hx))
  obtain ⟨_,hgI⟩ := quotientL2 H ha hV hh
  have hdu : (∫ x in A, ‖fderiv ℝ u x‖^2) ≤ Cg*E := by
    have hAs : MeasurableSet A := (isOpen_lt continuous_const (continuous_axisDist (B.curve t))).measurableSet
    exact (setIntegral_mono_on (hudI.mono_set hsub) (hgI.mono_set hsub) hAs
      (fun x hx ↦ hud x (hsub hx))).trans (hGrad H hε hh hiDisc)
  have hV₁ : 0 ≤ B.L * lam B t * B.R^2 := by positivity [H.scales.1.le,H.tube.framed.pos.le]
  have hV₂ : B.L * lam B t / B.R ≤ |K|^2/(4*d) := by
    unfold lam FilamentData.R
    rw [hdB,← mul_div_assoc,div_div_div_cancel_right₀ he.ne',abs_of_pos hK]
    exact div_le_div_of_nonneg_right ((mul_le_mul H.scales.2.1 H.speed_mem.2
      (speed_pos H).le hK.le).trans_eq (by ring)) (by positivity)
  have hs : (∫ x in S, u x^2) ≤ max Cs 0 * (B.L*lam B t*B.R^2)^(2/3:ℝ) * (Cg*E) := by
    refine (hShell H.tube hr (by dsimp [r]; linarith) hRR
      ((hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).mono (fun x hx ↦ hr₁.trans (le_of_lt hx)))
      (huI.mono_set hsub) (hudI.mono_set hsub)).trans ?_
    have hnon : 0 ≤ ∫ x in A, ‖fderiv ℝ u x‖^2 := integral_nonneg fun _ ↦ sq_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hdu hnon (by positivity)
  have hcont : ContinuousOn (fun p : ℝ × ℝ² ↦ Q p.1 p.2)
      (Icc 0 B.L ×ˢ (closedBall 0 B.R \ ball 0 (B.R/2))) := by
    apply ContinuousOn.pow
    apply hu.continuousOn.comp (point_smooth H).continuous.continuousOn
    intro p hp
    have hpy := mem_closedBall_zero_iff.mp hp.2.1
    change B.r₁ ≤ B.dist t (B.point t p.1 p.2)
    rw [dist_point H _ (hpy.trans_lt hRR)]
    have hy : B.R/2 ≤ ‖p.2‖ := le_of_not_gt (fun hn ↦ hp.2.2 (mem_ball_zero_iff.mpr hn))
    linarith
  have hjC : Continuous (jac B t) := tubeJacobian_continuous H.tube.framed
  have hiJ := shell_integrableOn H.scales.1.le (hjC.continuousOn.mul hcont)
  have hiQ := shell_integrableOn H.scales.1.le hcont
  have hm : (1/(2*K))*B.ε⁻¹ * (∫ s in (0:ℝ)..B.L, ∫ y in annulus (B.R/2) B.R, Q s y) ≤ ∫ x in S, u x^2 := by
    change _ ≤ ∫ x in {x | B.R/2 < axisDist (B.curve t) x ∧ axisDist (B.curve t) x < B.R}, u x^2
    rw [integral_shell_nested (f := fun x ↦ u x^2) H.tube hR hRR.le (integrableOn_annularBlock (hjC.continuousOn.mul hcont)),
      integral_Ico_eq_interval H.scales.1.le,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on H.scales.1.le
      ((intervalIntegrable_nested (measurable_annulus _ _) hiQ).const_mul _)
      (intervalIntegrable_nested (measurable_annulus _ _) hiJ)
    intro s hss
    rw [← integral_const_mul]
    have hb {f : (ℝ × ℝ²) → ℝ}
        (hf : ContinuousOn f (Icc 0 B.L ×ˢ (closedBall 0 B.R \ ball 0 (B.R/2)))) :
        IntegrableOn (fun y ↦ f (s,y)) (annulus (B.R/2) B.R) := by
      have hfc : ContinuousOn (fun y ↦ f (s,y)) (closedBall 0 B.R \ ball 0 (B.R/2)) :=
        hf.comp (continuous_const.prodMk continuous_id).continuousOn
          (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) _ _ from fun _ hy ↦ ⟨hss,hy⟩)
      exact (hfc.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
        (fun y hy ↦ ⟨mem_closedBall_zero_iff.mpr hy.2.le,fun hn ↦ hy.1.not_ge (mem_ball_zero_iff.mp hn).le⟩)
    exact setIntegral_mono_on ((hb hcont).const_mul _) (hb (hjC.continuousOn.mul hcont))
      (measurable_annulus _ _) (fun y hy ↦ mul_le_mul_of_nonneg_right
        (jac_bounds H (s,y) (hy.2.le.trans hRR.le)).1 (sq_nonneg _))
  have hmass (s : ℝ) : shellMass w B.R (B.reduced t w h s) =
      B.R⁻¹^2 * ∫ y in annulus (B.R/2) B.R, Q s y := by
    unfold shellMass DiscPhase.shell
    congr 1
    rw [← integral_annulus_eq_diff (half_pos hR)]
    refine setIntegral_congr_fun (measurable_annulus _ _) fun y hy ↦ ?_
    rw [planarQuotient_eq H hw hε s (hy.2.trans hRR) (by linarith [hy.1])]
  refine ⟨?_,?_⟩
  · simp_rw [hmass]
    exact (intervalIntegrable_nested (measurable_annulus _ _) hiQ).const_mul _
  simp_rw [hmass]
  rw [intervalIntegral.integral_const_mul]
  have hsc : B.ε⁻¹ * ((B.R⁻¹)^2 * ∫ s in (0:ℝ)..B.L, ∫ y in annulus (B.R/2) B.R, Q s y)
      ≤ (2*K)*B.R⁻¹^2*(∫ x in S, u x^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
    apply le_of_eq
    have hi : (2*K)*(1/(2*K)) = 1 := by field_simp [hK.ne']
    calc
      _ = ((2*K)*(1/(2*K)))*(B.ε⁻¹ * (B.R⁻¹^2 * ∫ s in (0:ℝ)..B.L, ∫ y in annulus (B.R/2) B.R, Q s y)) := by
        rw [hi,one_mul]
      _ = _ := by ring
  refine hsc.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  have hRpow : B.R⁻¹^2*(B.L*lam B t*B.R^2)^(2/3:ℝ) = (B.L*lam B t/B.R)^(2/3:ℝ) := by
    have hLc : 0 ≤ B.L*lam B t := mul_nonneg H.scales.1.le H.tube.framed.pos.le
    rw [Real.mul_rpow hLc (sq_nonneg _),Real.div_rpow hLc hR.le]
    have H₁ : (B.R^2)^(2/3:ℝ) * B.R⁻¹^2 = (B.R^(2/3:ℝ))⁻¹ := by
      rw [← Real.rpow_natCast_mul hR.le,inv_pow,← Real.rpow_natCast,← Real.rpow_neg hR.le,
        ← Real.rpow_add hR,← Real.rpow_neg hR.le]
      congr 1
      norm_num
    calc
      _ = (B.L*lam B t)^(2/3:ℝ) * ((B.R^2)^(2/3:ℝ) * B.R⁻¹^2) := by ring
      _ = _ := by simpa only [div_eq_mul_inv] using congrArg (fun x : ℝ ↦ (B.L*lam B t)^(2/3:ℝ) * x) H₁
  calc
    _ = (2*K)*(max Cs 0)*(B.R⁻¹^2*(B.L*lam B t*B.R^2)^(2/3:ℝ))*(Cg*E) := by ring
    _ ≤ _ := by
      rw [hRpow,show C*E = (2*K)*(max Cs 0)*((|K|^2/(4*d))^(2/3:ℝ))*(Cg*E) from by
        dsimp only [C]; rw [abs_of_pos hK]; ring]
      have hv : 0 ≤ B.L * lam B t / B.R := by positivity [H.scales.1.le,H.tube.framed.pos.le]
      have hPow := Real.rpow_le_rpow hv hV₂ (show (0:ℝ) ≤ 2/3 by norm_num)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) (mul_nonneg hCg hE)

end GPFilament.Regional

end
