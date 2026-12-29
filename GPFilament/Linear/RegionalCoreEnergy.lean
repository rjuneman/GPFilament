/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalTubeEnergy
import GPFilament.Linear.RegionalDiscCutoff

/-! # Gradient control away from the core of the filament -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open Exterior Moving PhaseForm DiscCoercivity DiscPhase

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

abbrev jac (B : FilamentData) (t : ℝ) :=
  tubeJacobian (lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t)

theorem jac_bounds (H : IsStaticBackground w K B t) (p : ℝ × ℝ²) (hp : ‖p.2‖ ≤ radius B) :
    (1/(2*K))*B.ε⁻¹ ≤ jac B t p ∧ jac B t p ≤ (3*K/2)*B.ε⁻¹ := by
  have hb := tubeJacobian_bounds H.tube p hp
  have hε := (scales H).2.1
  constructor
  · refine le_trans ?_ hb.1
    calc
      _ = (K⁻¹ / B.ε) / 2 := by field_simp [(scales H).1.ne',hε.ne']
      _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right H.speed_mem.1 hε.le) (by norm_num)
  · exact hb.2.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right H.speed_mem.2 hε.le)
      (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring))

theorem integral_Ico_eq_interval {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) :
    (∫ s in Ico 0 L, f s) = ∫ s in (0:ℝ)..L, f s := by
  rw [intervalIntegral.integral_of_le hL,integral_Ico_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]

theorem integral_annulus_eq_diff {r R : ℝ} (hr : 0 < r) (f : ℝ² → ℝ) :
    (∫ y in annulus r R, f y) = ∫ y in ball 0 R \ ball 0 r, f y := by
  apply setIntegral_congr_set
  have hn : ∀ᵐ y : ℝ² ∂volume, y ∉ sphere (0 : ℝ²) r := by
    simpa [ae_iff, Metric.sphere] using Measure.addHaar_sphere_of_ne_zero (volume : Measure ℝ²) 0 hr.ne'
  filter_upwards [hn] with y hy
  change (r < ‖y‖ ∧ ‖y‖ < R) ↔ y ∈ ball (0:ℝ²) R \ ball 0 r
  simp only [mem_sphere,dist_zero_right] at hy
  simp only [Set.mem_sdiff,mem_ball_zero_iff,not_lt]
  exact ⟨fun h ↦ ⟨h.2,h.1.le⟩,fun h ↦ ⟨lt_of_le_of_ne h.2 (Ne.symm hy),h.1⟩⟩

theorem quotient_contDiffAt (H : IsStaticBackground w K B t) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h)
    {a : ℝ} (ha : 0 < a) (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖)
    {x : ℝ³} (hx : B.r₁ ≤ B.dist t x) : ContDiffAt ℝ ∞ (ψ B t h) x :=
  smoothAt_quotient (slice_smooth H) hh (norm_ne_zero_iff.mp (ha.trans_le (hV x hx)).ne')

theorem shell_integrableOn {r R : ℝ} {f : (ℝ × ℝ²) → ℝ}
    (hL : 0 ≤ B.L) (hf : ContinuousOn f (Icc 0 B.L ×ˢ (closedBall 0 R \ ball 0 r))) :
    IntegrableOn f (uIoc 0 B.L ×ˢ annulus r R) := by
  rw [uIoc_of_le hL]
  apply (hf.integrableOn_compact (isCompact_Icc.prod ((isCompact_closedBall _ _).diff isOpen_ball))).mono_set
  intro p hp
  exact ⟨Ioc_subset_Icc_self hp.1,mem_closedBall_zero_iff.mpr hp.2.2.le,
    fun h ↦ hp.2.1.not_ge (mem_ball_zero_iff.mp h).le⟩

theorem intervalIntegrable_nested {A : Set ℝ²} (_hA : MeasurableSet A) {L : ℝ}
    {f : ℝ × ℝ² → ℝ} (hi : IntegrableOn f (uIoc 0 L ×ˢ A)) :
    IntervalIntegrable (fun s ↦ ∫ y in A, f (s,y)) volume 0 L := by
  rw [intervalIntegrable_iff]
  unfold IntegrableOn at hi ⊢
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

def planGrad (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (p : ℝ × ℝ²) : ℝ :=
  ‖fderiv ℝ (ψ B t h) (B.point t p.1 p.2) (B.e₁ p.1 t)‖^2 +
  ‖fderiv ℝ (ψ B t h) (B.point t p.1 p.2) (B.e₂ p.1 t)‖^2

def longGrad (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (p : ℝ × ℝ²) : ℝ :=
  ‖fderiv ℝ (ψ B t h) (B.point t p.1 p.2) (B.tangent t p.1)‖^2

def weightedLong (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (p : ℝ × ℝ²) : ℝ :=
  jac B t p * (‖V B t (B.point t p.1 p.2)‖^2 * longGrad B t h p)

theorem measurable_annulus (r R : ℝ) : MeasurableSet (annulus r R) :=
  ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).measurableSet

theorem farForm_eq (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) :
    B.farForm t h = ∫ s in (0:ℝ)..B.L, ∫ y in annulus (B.R/4) B.R, weightedLong B t h (s,y) := by
  have hr : 0 < B.R/4 := div_pos (scales H).2.2.2.1 (by norm_num)
  unfold FilamentData.farForm FilamentData.longFormOn
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← integral_const_mul,integral_annulus_eq_diff hr]
  refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun y hy ↦ ?_
  have hr' : B.R/4 ≤ ‖y‖ := le_of_not_gt (fun h ↦ hy.2 (mem_ball_zero_iff.mpr h))
  have ha := cut_one H (by linarith [(scales H).2.2.2.2.2] : 2*B.r₁ ≤ ‖y‖)
  simp only [ha,sub_self,zero_mul,zero_add,one_mul,weightedLong,longGrad,tubeJacobian,lam,div_eq_mul_inv]
  ring

theorem farForm_nonneg (H : IsStaticBackground w K B t) (h : ℝ³ → ℂ) : 0 ≤ B.farForm t h := by
  rw [farForm_eq H]
  apply intervalIntegral.integral_nonneg H.scales.1.le
  intro s _
  refine setIntegral_nonneg (show MeasurableSet (annulus (B.R/4) B.R) from measurable_annulus _ _) ?_
  intro y hy
  have hj : 0 ≤ jac B t (s,y) := (div_nonneg H.tube.framed.pos.le (by norm_num)).trans
    (tubeJacobian_bounds H.tube (s,y) (by linarith [hy.2,(scales H).2.2.2.2.1,(scales H).2.2.2.1])).1
  unfold weightedLong longGrad
  positivity

theorem outside_energy (H : IsStaticBackground w K B t) {a : ℝ} (ha : 0 < a)
    (hV : ∀ x, B.r₁ ≤ B.dist t x → a ≤ ‖V B t x‖) {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
    IntegrableOn (outDensity B t h) {x | B.R ≤ B.dist t x} ∧
      (∫ x in {x | B.R ≤ B.dist t x}, ‖fderiv ℝ (ψ B t h) x‖^2) ≤ 4*outEnergy B t h := by
  let S := {x | B.R ≤ B.dist t x}
  have hS : MeasurableSet S := (isClosed_le continuous_const (continuous_axisDist (B.curve t))).measurableSet
  have hsub : S ⊆ {x | B.r₁ ≤ B.dist t x} := fun x hx ↦
    (by linarith [(scales H).2.2.2.2.2,(scales H).2.2.1] : B.r₁ ≤ B.R).trans hx
  obtain ⟨hm,hg⟩ := quotientL2 H ha hV hh
  have hψ := ψ_smooth_off_core H hh.1 ha hV
  have hc : ContinuousOn (outDensity B t h) S := by
    have hd : ContinuousOn (fderiv ℝ (ψ B t h)) S := fun x hx ↦
      ((quotient_contDiffAt H hh.1 ha hV (hsub hx)).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    have hV' := (slice_smooth H).continuous.continuousOn (s := S)
    unfold outDensity
    exact (hV'.norm.pow 2).mul ((hd.norm.pow 2).add ((hV'.norm.pow 2).mul
      ((Complex.imCLM.continuous.comp_continuousOn (hψ.continuousOn.mono hsub)).pow 2)))
  have hi : IntegrableOn (outDensity B t h) S := by
    refine ((hg.mono_set hsub).add ((hm.mono_set hsub).const_mul 4) |>.const_mul 4).mono'
      (hc.aestronglyMeasurable hS) ?_
    filter_upwards [ae_restrict_mem hS] with x hx
    have hv := (H.outside x hx).1.2
    have hV' : ‖V B t x‖^2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (by norm_num)
    have him := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (ψ B t h x)) 2
    rw [sq_abs] at him
    rw [Real.norm_of_nonneg (outDensity_nonneg B t h x)]
    apply mul_le_mul hV' _ (by positivity) (by norm_num)
    exact add_le_add le_rfl (mul_le_mul hV' him (sq_nonneg _) (by norm_num))
  refine ⟨hi,?_⟩
  unfold outEnergy
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hg.mono_set hsub) (hi.const_mul 4) hS ?_
  intro x hx
  have hv := (H.outside x hx).1.1
  have hV' : 1/4 ≤ ‖V B t x‖^2 := (by norm_num : (1/4:ℝ) = (1/2)^2).le.trans
    (pow_le_pow_left₀ (by norm_num) hv 2)
  unfold outDensity
  nlinarith only [mul_nonneg (sub_nonneg.mpr hV') (sq_nonneg ‖fderiv ℝ (ψ B t h) x‖),
    show 0 ≤ (‖V B t x‖^2)^2 * (ψ B t h x).im^2 by positivity]

set_option maxHeartbeats 1500000 in
private theorem normal_shell_bound (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε ^ (3/4:ℝ) ≤ 1/2) {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) (s : ℝ)
    {r CD : ℝ} (hra : 2*B.r₁ ≤ r)
    (hP : ContinuousOn (fun y ↦ planGrad B t h (s,y)) (closedBall 0 B.R \ ball 0 r))
    (hCD : ∀ R ≥ 1, ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U →
      ContDiffOn ℝ 1 z U → ∫ y in ball (0:ℝ²) R \ ball 0 1,
        (planarGradSq (planarQuotient w z) y + (planarQuotient w z y).im^2) ≤ CD*splitEnergy w R z) :
    (∫ y in annulus r B.R, planGrad B t h (s,y)) ≤ max CD 0*splitEnergy w B.R (B.reduced t w h s) := by
  let A := annulus r B.R
  have hR := (scales H).2.2.2.1
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  have hAi : MeasurableSet A := measurable_annulus _ _
  let z := B.reduced t w h s
  have hsmooth : ContDiffOn ℝ ∞ z (ball 0 (radius B)) := contDiff_slice_reduced H hw hε hh s
  have hdisc : closedBall (0:ℝ²) B.R ⊆ ball 0 (radius B) := fun y hy ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt hRR)
  have hR₁ : 1 ≤ B.R := by linarith [H.scales.2.2.2.2.2.1,(scales H).2.2.2.2.2]
  have hai : A ⊆ ball (0:ℝ²) B.R \ ball 0 1 := fun y hy ↦
    ⟨mem_ball_zero_iff.mpr hy.2,fun hb ↦ by linarith [hy.1,mem_ball_zero_iff.mp hb,
      hra,H.scales.2.2.2.2.2.1]⟩
  let g (y : ℝ²) := planarGradSq (planarQuotient w z) y + (planarQuotient w z y).im^2
  have hgC : ContinuousOn g (closedBall (0:ℝ²) B.R \ ball 0 1) := by
    have hq : ∀ y ∈ closedBall (0:ℝ²) B.R \ ball 0 1, ContDiffAt ℝ ∞ (planarQuotient w z) y := by
      intro y hy
      have hn : y ≠ 0 := fun h ↦ hy.2 (by simp [h])
      have hz := hsmooth.contDiffAt (isOpen_ball.mem_nhds (hdisc hy.1))
      change ContDiffAt ℝ ∞ (fun x ↦ z x / (Complex.I * GLSolvability.vortex w x)) y
      simp only [div_eq_mul_inv]
      exact hz.mul ((contDiffAt_const.mul hw.toGL.contDiff_vortex.contDiffAt).fun_inv
        (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hn)))
    have hd' : ContinuousOn (fderiv ℝ (planarQuotient w z)) (closedBall (0:ℝ²) B.R \ ball 0 1) :=
      fun y hy ↦ ((hq y hy).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
    exact (continuousOn_finsetSum _ (fun j _ ↦ (hd'.clm_apply continuousOn_const).norm.pow 2)).add
      ((Complex.imCLM.continuous.comp_continuousOn (fun y hy ↦ (hq y hy).continuousAt.continuousWithinAt)).pow 2)
  have hgI : IntegrableOn g (ball (0:ℝ²) B.R \ ball 0 1) :=
    (hgC.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
      (sdiff_subset_sdiff_left ball_subset_closedBall)
  have hp' : IntegrableOn (fun y ↦ planGrad B t h (s,y)) A :=
    (hP.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
      (fun y hy ↦ ⟨mem_closedBall_zero_iff.mpr hy.2.le,fun h ↦ hy.1.not_ge (mem_ball_zero_iff.mp h).le⟩)
  refine ((setIntegral_mono_on hp' (hgI.mono_set hai) hAi (fun y hy ↦ ?_)).trans
    (setIntegral_mono_set hgI (.of_forall fun _ ↦ by unfold g planarGradSq; positivity) hai.eventuallySubset)).trans
    ((hCD _ hR₁ isOpen_ball hdisc (hsmooth.of_le (by simp))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (splitEnergy_nonneg w z hR.le)))
  have hy' := hy.2.trans hRR
  dsimp only [planGrad,g,planarGradSq,z]
  rw [Fin.sum_univ_two,normal_grad_eq H hw hε hh s hy' (hra.trans_lt hy.1) 0,
    normal_grad_eq H hw hε hh s hy' (hra.trans_lt hy.1) 1]
  simpa using (sq_nonneg ((planarQuotient w (B.reduced t w h s) y).im))

set_option maxHeartbeats 1500000 in
theorem gradient_far (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε ^ (3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L →
      (∫ x in {x | B.R/4 < B.dist t x}, ‖fderiv ℝ (ψ B t h) x‖ ^ 2) ≤
        C * (B.transverseEnergy t w h + B.farForm t h) := by
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  obtain ⟨CD,hCD⟩ := disc_phaseEnergy hw
  let D := max CD 0
  let C := 4 + 3*a⁻¹^2 + (9/2) * |K| * D
  have hD₀ : 0 ≤ D := le_max_right _ _
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B t H hε h hh hiDisc
  let r := B.R/4
  let A := annulus r B.R
  let A' := closedBall (0:ℝ²) B.R \ ball 0 r
  let S := Icc 0 B.L ×ˢ A'
  let f (x : ℝ³) := ‖fderiv ℝ (ψ B t h) x‖^2
  let Q (p : ℝ × ℝ²) := B.point t p.1 p.2
  have hQ : Continuous Q := (point_smooth H).continuous
  have hL := H.scales.1.le
  have hR := (scales H).2.2.2.1
  have hr : 0 < r := div_pos hR (by norm_num)
  have hra : 2*B.r₁ ≤ r := by dsimp [r]; linarith [(scales H).2.2.2.2.2]
  have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith
  have hV := hA H hε
  have hrx (p : ℝ × ℝ²) (hp : p ∈ S) : B.r₁ ≤ B.dist t (Q p) := by
    have hpR := mem_closedBall_zero_iff.mp hp.2.1
    rw [show Q p = B.point t p.1 p.2 from rfl,dist_point H _ (hpR.trans_lt hRR)]
    have hp' : r ≤ ‖p.2‖ := le_of_not_gt (fun h ↦ hp.2.2 (mem_ball_zero_iff.mpr h))
    linarith [(scales H).2.2.1]
  have hd : ContinuousOn (fun p ↦ fderiv ℝ (ψ B t h) (Q p)) S := by
    intro p hp
    exact (((quotient_contDiffAt H hh.1 ha hV (hrx p hp)).fderiv_right (m := 0) (by simp)).continuousAt.comp
      hQ.continuousAt).continuousWithinAt
  have hJ : Continuous (jac B t) := tubeJacobian_continuous H.tube.framed
  have ht : Continuous (B.tangent t) := by
    change Continuous (fun s ↦ (lam B t)⁻¹ • deriv (B.curve t) s)
    exact ((H.tube.framed.smooth.deriv' (n := ∞)).continuous.const_smul (lam B t)⁻¹)
  have hP : ContinuousOn (planGrad B t h) S :=
    ((hd.clm_apply (H.tube.framed.smooth_fst.continuous.comp continuous_fst).continuousOn).norm.pow 2).add
      ((hd.clm_apply (H.tube.framed.smooth_snd.continuous.comp continuous_fst).continuousOn).norm.pow 2)
  have hT : ContinuousOn (weightedLong B t h) S :=
    hJ.continuousOn.mul ((((slice_smooth H).continuous.comp hQ).norm.pow 2).continuousOn.mul
      ((hd.clm_apply (ht.comp continuous_fst).continuousOn).norm.pow 2))
  have hF : ContinuousOn (fun p ↦ jac B t p * f (Q p)) S := hJ.continuousOn.mul (hd.norm.pow 2)
  have hAi : MeasurableSet A := measurable_annulus _ _
  have hfI : IntervalIntegrable (fun s ↦ ∫ y in A, jac B t (s,y) * f (Q (s,y))) volume 0 B.L :=
    intervalIntegrable_nested hAi (shell_integrableOn hL hF)
  have hpI : IntervalIntegrable (fun s ↦ ∫ y in A, planGrad B t h (s,y)) volume 0 B.L :=
    intervalIntegrable_nested hAi (shell_integrableOn hL hP)
  have htI : IntervalIntegrable (fun s ↦ ∫ y in A, weightedLong B t h (s,y)) volume 0 B.L :=
    intervalIntegrable_nested hAi (shell_integrableOn hL hT)
  let M := (9/2)*K*B.ε⁻¹
  let N := 3*a⁻¹^2
  have hslice (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) A' S := fun _ hy ↦ ⟨hs,hy⟩
  have hnormal (s : ℝ) (hs : s ∈ Icc 0 B.L) :
      (∫ y in A, planGrad B t h (s,y)) ≤ D*splitEnergy w B.R (B.reduced t w h s) :=
    normal_shell_bound H hw hε hh.1 s hra
      (hP.comp (continuous_const.prodMk continuous_id).continuousOn (hslice s hs)) hCD
  have hfs : (∫ x in {x | r < B.dist t x ∧ B.dist t x < B.R}, f x) ≤
      N*B.farForm t h+M*D*(∫ s in (0:ℝ)..B.L, splitEnergy w B.R (B.reduced t w h s)) := by
    change (∫ x in {x | r < axisDist (B.curve t) x ∧ axisDist (B.curve t) x < B.R}, f x) ≤ _
    rw [integral_shell_nested (f := f) H.tube hR hRR.le (integrableOn_annularBlock hF),integral_Ico_eq_interval hL,farForm_eq H h]
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (htI.const_mul _) (hiDisc.const_mul _)]
    apply intervalIntegral.integral_mono_on hL hfI ((htI.const_mul _).add (hiDisc.const_mul _))
    intro s hs
    rw [← integral_const_mul]
    have hsI {g : (ℝ × ℝ²) → ℝ} (hg : ContinuousOn g S) : IntegrableOn (fun y ↦ g (s,y)) A := by
      have hgc : ContinuousOn (fun y ↦ g (s,y)) A' :=
        hg.comp (continuous_const.prodMk continuous_id).continuousOn (hslice s hs)
      exact (hgc.integrableOn_compact ((isCompact_closedBall _ _).diff isOpen_ball)).mono_set
        (fun y hy ↦ ⟨mem_closedBall_zero_iff.mpr hy.2.le,fun h ↦ hy.1.not_ge (mem_ball_zero_iff.mp h).le⟩)
    refine (setIntegral_mono_on (hsI hF) ((hsI hT).const_mul N |>.add ((hsI hP).const_mul M)) hAi
      (fun y hy ↦ ?_)).trans ?_
    · have hJbound := jac_bounds H (s,y) (hy.2.le.trans hRR.le)
      have hJ₀ : 0 ≤ jac B t (s,y) := (by positivity [(scales H).1,(scales H).2.1] :
        0 ≤ (1/(2*K))*B.ε⁻¹).trans hJbound.1
      have hRho : a ≤ ‖V B t (Q (s,y))‖ := hV _ (hrx _ ⟨hs,mem_closedBall_zero_iff.mpr hy.2.le,
        fun h ↦ hy.1.not_ge (mem_ball_zero_iff.mp h).le⟩)
      have hLong : (3:ℝ) * (jac B t (s,y) * longGrad B t h (s,y)) ≤ N * weightedLong B t h (s,y) := by
        have hv₂ : a^2 ≤ ‖V B t (Q (s,y))‖^2 := pow_le_pow_left₀ ha.le hRho 2
        have hd := mul_le_mul_of_nonneg_left hv₂ (show 0 ≤ N*jac B t (s,y)*longGrad B t h (s,y) by
          unfold N longGrad; positivity)
        dsimp only [N,weightedLong] at hd ⊢
        have ha' : a⁻¹^2*a^2 = 1 := by rw [← mul_pow,inv_mul_cancel₀ ha.ne',one_pow]
        calc
          _ = 3*(a⁻¹^2*a^2)*(jac B t (s,y)*longGrad B t h (s,y)) := by rw [ha',mul_one]
          _ = 3*a⁻¹^2*jac B t (s,y)*longGrad B t h (s,y)*a^2 := by ring
          _ ≤ _ := hd
          _ = _ := by ring
      have hPlanar : 3*(jac B t (s,y)*planGrad B t h (s,y)) ≤ M*planGrad B t h (s,y) := by
        dsimp only [M]
        nlinarith only [mul_le_mul_of_nonneg_right hJbound.2
          (show 0 ≤ planGrad B t h (s,y) by unfold planGrad; positivity)]
      have hg := mul_le_mul_of_nonneg_left (norm_sq_le_frame H s (fderiv ℝ (ψ B t h) (Q (s,y)))) hJ₀
      change jac B t (s,y) * f (Q (s,y)) ≤ N * weightedLong B t h (s,y) + M * planGrad B t h (s,y)
      dsimp only [f,planGrad,longGrad,Q] at hg hPlanar hLong ⊢
      linarith
    · change (∫ y in A, N * weightedLong B t h (s,y) + M * planGrad B t h (s,y)) ≤ _
      rw [integral_add ((hsI hT).const_mul _) ((hsI hP).const_mul _),integral_const_mul,integral_const_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hnormal s hs) (by dsimp only [M]; positivity
        [(scales H).1.le,(scales H).2.1.le])).trans_eq (by ring))
  have hr' : B.r₁ ≤ r := by linarith [(scales H).2.2.1]
  let U₁ := {x | r < B.dist t x ∧ B.dist t x < B.R}
  let U₂ := {x | B.R ≤ B.dist t x}
  have hU₁ : MeasurableSet U₁ := ((isOpen_lt continuous_const (continuous_axisDist (B.curve t))).inter
    (isOpen_lt (continuous_axisDist (B.curve t)) continuous_const)).measurableSet
  have hU₂ : MeasurableSet U₂ := (isClosed_le continuous_const (continuous_axisDist (B.curve t))).measurableSet
  have hdis : Disjoint U₁ U₂ := Set.disjoint_left.mpr fun x hx hy ↦ hx.2.not_ge hy
  have he : U₁ ∪ U₂ = {x | r < B.dist t x} := by
    ext x
    change ((_ ∧ _) ∨ B.R ≤ B.dist t x) ↔ _
    constructor
    · rintro (h|h)
      · exact h.1
      · exact (by dsimp [r]; linarith : r < B.R).trans_le h
    · intro h
      exact (lt_or_ge (B.dist t x) B.R).imp (fun hs ↦ ⟨h,hs⟩) id
  obtain ⟨_,hfi⟩ := quotientL2 H ha hV hh
  change (∫ x in {x | r < B.dist t x}, f x) ≤ _
  rw [← he, setIntegral_union hdis hU₂ (hfi.mono_set (fun _ hx ↦ hr'.trans hx.1.le))
    (hfi.mono_set (fun _ hx ↦ (by linarith [(scales H).2.2.2.2.2,(scales H).2.2.1] : B.r₁ ≤ B.R).trans hx))]
  have Hout := (outside_energy H ha hV hh).2
  dsimp only [f] at hfs
  have hin := inEnergy_nonneg H h
  have hout := outEnergy_nonneg B t h
  have hfar := farForm_nonneg H h
  rw [transverseEnergy_eq]
  refine (add_le_add hfs Hout).trans ?_
  have hM : M*D*(∫ s in (0:ℝ)..B.L, splitEnergy w B.R (B.reduced t w h s)) = (9/2)*K*D*inEnergy B t w h := by
    dsimp only [M,inEnergy]
    ring
  rw [hM]
  dsimp only [C,N]
  rw [abs_of_pos (scales H).1]
  nlinarith only [mul_nonneg hin (sq_nonneg a⁻¹),mul_nonneg hout (sq_nonneg a⁻¹),
    mul_nonneg (mul_nonneg (scales H).1.le hD₀) hin,
    mul_nonneg (mul_nonneg (scales H).1.le hD₀) hout,
    mul_nonneg (mul_nonneg (scales H).1.le hD₀) hfar,hin,hout,hfar]

end GPFilament.Regional

end
