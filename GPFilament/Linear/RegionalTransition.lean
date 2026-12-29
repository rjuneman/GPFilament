/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalPerturbation
public import GPFilament.Linear.RegionalDiscCutoff

/-! # The change of field in the cutoff annulus -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open DiscPhase PhaseForm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

def rotateBack (B : FilamentData) (t : ℝ) (s : ℝ) (y : ℝ²) : ℂ :=
  Complex.exp (-Complex.I * B.Θ s y t)

theorem norm_rotateBack (s : ℝ) (y : ℝ²) : ‖rotateBack B t s y‖ = 1 := by
  unfold rotateBack
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

theorem rotateBack_mul_field (H : IsStaticBackground w K B t) (s : ℝ) {y : ℝ²}
    (hy : ‖y‖ < radius B) :
    rotateBack B t s y * V B t (B.point t s y) = B.v s y t := by
  change rotateBack B t s y * B.V (B.point t s y) t = _
  rw [H.field s y (mem_ball_zero_iff.mpr hy)]
  unfold rotateBack
  rw [← mul_assoc,← Complex.exp_add]
  simp

def coreMultiplier (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (s : ℝ) (y : ℝ²) : ℂ :=
  1 + (B.cut ‖y‖ : ℂ) * (GLSolvability.vortex w y / B.v s y t - 1)

def phaseMultiplier (B : FilamentData) (t : ℝ) (w : ℝ → ℝ) (s : ℝ) (y : ℝ²) : ℂ :=
  1 + (1 - (B.cut ‖y‖ : ℂ)) * (B.v s y t / GLSolvability.vortex w y - 1)

theorem reduced_eq_mul (w : ℝ → ℝ) (h : ℝ³ → ℂ) (s : ℝ) (y : ℝ²) :
    B.reduced t w h s y = coreMultiplier B t w s y * (rotateBack B t s y * h (B.point t s y)) := by
  unfold FilamentData.reduced coreMultiplier rotateBack
  push_cast
  ring

theorem planarQuotient_eq_mul (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) (hr : B.r₁ ≤ ‖y‖) :
    planarQuotient w (B.reduced t w h s) y =
      phaseMultiplier B t w s y * ψ B t h (B.point t s y) := by
  have hr₀ := (scales H).2.2.1.trans_le hr
  have hv : B.v s y t ≠ 0 :=
    norm_ne_zero_iff.mp ((half_pos (hw.pos hr₀)).trans_le (modulus_bounds H hw hε s hy hr).1).ne'
  have hwv := hw.toGL.vortex_ne_zero (norm_ne_zero_iff.mp hr₀.ne')
  have hf := rotateBack_mul_field H s hy
  have hVr : V B t (B.point t s y) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hf
    exact hv hf.symm
  rw [planarQuotient,reduced_eq_mul]
  change _ = phaseMultiplier B t w s y * (h (B.point t s y) / (Complex.I * V B t (B.point t s y)))
  unfold coreMultiplier phaseMultiplier
  have hrot : rotateBack B t s y ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_rotateBack]; norm_num)
  rw [← hf]
  field_simp [hwv,hVr,hrot,Complex.I_ne_zero]; ring

private theorem smoothTransition_deriv_bound :
    ∃ C ≥ 0, ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).exists_bound_of_continuousOn
    (Real.smoothTransition.contDiff.continuous_deriv_one.continuousOn)
  refine ⟨max C 0,le_max_right _ _,fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact (by simpa only [Real.norm_eq_abs] using hC x hx : |deriv Real.smoothTransition x| ≤ C).trans (le_max_left _ _)
  have he : deriv Real.smoothTransition x = 0 := by
    rcases not_and_or.mp hx with hn | hp
    · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge hn)] with z hz using Real.smoothTransition.zero_of_nonpos hz.le
      rw [h.deriv_eq,deriv_const]
    · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge hp)] with z hz using Real.smoothTransition.one_of_one_le hz.le
      rw [h.deriv_eq,deriv_const]
  rw [he,abs_zero]
  exact le_max_right _ _

theorem cut_normal_jet_bound :
    ∃ C ≥ 0, ∀ {w K B t}, IsStaticBackground w K B t → ∀ {y : ℝ²}, ‖y‖ ≤ 2*B.r₁ →
      ‖fderiv ℝ (fun z : ℝ² ↦ B.cut ‖z‖) y‖ ≤ C := by
  obtain ⟨C,hC,hDeriv⟩ := smoothTransition_deriv_bound
  refine ⟨(4/3)*C,by positivity,?_⟩
  intro w K B t H y hy
  let M (z : ℝ²) := ((‖z‖^2/B.r₁^2-1)/3 : ℝ)
  let A : ℝ² →L[ℝ] ℝ := ((2:ℝ)/(3*B.r₁^2)) • innerSL ℝ y
  have hsq : HasFDerivAt (fun z : ℝ² ↦ ‖z‖^2) ((2:ℝ) • innerSL ℝ y) y := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have hM : HasFDerivAt M A y := by
    have H := (((hsq.const_smul (B.r₁^2)⁻¹).sub_const 1).const_smul (3:ℝ)⁻¹)
    have he : (3:ℝ)⁻¹ • (fun x : ℝ² ↦ ((B.r₁^2)⁻¹ • fun z : ℝ² ↦ ‖z‖^2) x - 1) = M := by
      funext z
      change (3:ℝ)⁻¹*((B.r₁^2)⁻¹*‖z‖^2-1) = ((‖z‖^2/B.r₁^2-1)/3 : ℝ)
      ring
    rw [he] at H
    apply H.congr_fderiv
    have hc : (3:ℝ)⁻¹*((B.r₁^2)⁻¹*2) = 2/(3*B.r₁^2) := by ring
    rw [smul_smul (B.r₁^2)⁻¹ (2:ℝ),smul_smul, hc]
  have h := (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) (M y)).hasDerivAt.comp_hasFDerivAt y hM
  change HasFDerivAt (fun z : ℝ² ↦ B.cut ‖z‖) _ y at h
  rw [h.fderiv,norm_smul,Real.norm_eq_abs]
  have hr : 1 ≤ B.r₁ := H.scales.2.2.2.2.2.1
  have hr₀ := (scales H).2.2.1
  have hA : ‖A‖ ≤ 4/3 := by
    unfold A
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    have hi : ‖(innerSL ℝ) y‖ ≤ ‖y‖ := by
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by
        simp only [innerSL_apply_apply,Real.norm_eq_abs]
        exact abs_real_inner_le_norm y z
    refine (mul_le_mul_of_nonneg_left (hi.trans hy) (by positivity)).trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hr)]
  exact (mul_le_mul (hDeriv _) hA (norm_nonneg _) hC).trans_eq (mul_comm _ _)

theorem cut_radial_jet_bound :
    ∃ C ≥ 0, ∀ {w K B t}, IsStaticBackground w K B t → ∀ {r : ℝ}, 0 ≤ r →
      |deriv B.cut r| ≤ C := by
  obtain ⟨C,hC,hDeriv⟩ := smoothTransition_deriv_bound
  refine ⟨(4/3)*C,by positivity,?_⟩
  intro w K B t H r hr
  by_cases hh : 2*B.r₁ < r
  · rw [← deriv_discCut_eq H hr,deriv_discCut_one H hh,abs_zero]
    positivity
  have hr₁ := (scales H).2.2.1
  have H₁ : 1 ≤ B.r₁ := H.scales.2.2.2.2.2.1
  let m (x : ℝ) := (x^2/B.r₁^2-1)/3
  have hm := (((hasDerivAt_pow 2 r).div_const (B.r₁^2)).sub_const 1).div_const 3
  change HasDerivAt m _ r at hm
  have hd := (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp) (m r)).hasDerivAt.comp r hm
  change HasDerivAt B.cut _ r at hd
  rw [hd.deriv,abs_mul]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  change |deriv Real.smoothTransition (m r)| * |(2*r/B.r₁^2)/3| ≤ _
  rw [abs_of_nonneg (show 0 ≤ (2*r/B.r₁^2)/3 by positivity)]
  have he : (2*r/B.r₁^2)/3 ≤ 4/3 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
    apply (div_le_iff₀ (sq_pos_of_pos hr₁)).mpr
    nlinarith only [le_of_not_gt hh,mul_nonneg hr₁.le (sub_nonneg.mpr H₁)]
  exact (mul_le_mul (hDeriv _) (by simpa using he) (by positivity) hC).trans_eq (mul_comm _ _)

private theorem weighted_multiplier_error {a f : ℝ² → ℂ} {y : ℝ²} {δ A M : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hM : 0 ≤ M) (ha : DifferentiableAt ℝ a y)
    (hf : DifferentiableAt ℝ f y) (ha₀ : ‖a y‖ ≤ 1) (ha₁ : ‖fderiv ℝ a y‖ ≤ A)
    (hf₀ : ‖f y-1‖ ≤ M*δ) (hf₁ : ‖fderiv ℝ f y‖ ≤ M*δ) :
    ‖(1+a y*(f y-1))-1‖ ≤ M*δ ∧
      ‖fderiv ℝ (fun z ↦ 1+a z*(f z-1)) y‖ ≤ ((1+A)*M)*δ := by
  constructor
  · rw [add_sub_cancel_left,norm_mul]
    exact (mul_le_mul_of_nonneg_right ha₀ (norm_nonneg _)).trans (by simpa using hf₀)
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have hg : DifferentiableAt ℝ (fun z ↦ f z - 1) y := hf.sub_const 1
    have hd := (ha.hasFDerivAt.mul' hg.hasFDerivAt).const_add (1:ℂ)
    change HasFDerivAt (fun z ↦ 1+a z*(f z-1)) _ y at hd
    rw [hd.fderiv]
    change ‖a y*fderiv ℝ (fun z ↦ f z-1) y u + fderiv ℝ a y u*(f y-1)‖ ≤ _
    rw [fderiv_sub_const (1:ℂ)]
    have hdf := ((fderiv ℝ f y).le_opNorm u).trans (mul_le_mul_of_nonneg_right hf₁ (norm_nonneg _))
    have hda := ((fderiv ℝ a y).le_opNorm u).trans (mul_le_mul_of_nonneg_right ha₁ (norm_nonneg _))
    calc
      _ ≤ ‖a y*fderiv ℝ f y u‖+‖fderiv ℝ a y u*(f y-1)‖ := norm_add_le _ _
      _ ≤ 1*(M*δ*‖u‖)+(A*‖u‖)*(M*δ) := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul ha₀ hdf (norm_nonneg _) zero_le_one)
          (mul_le_mul hda hf₀ (norm_nonneg _) (by positivity))
      _ = _ := by ring

/-- Both multipliers have uniformly small first jets in the cutoff annulus. -/
theorem transition_jets (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ 1 →
      ∀ s {y : ℝ²}, B.r₁ ≤ ‖y‖ → ‖y‖ ≤ 2*B.r₁ →
        let δ := C * B.ε^(7/8:ℝ)
        ‖coreMultiplier B t w s y-1‖ ≤ δ ∧ ‖fderiv ℝ (coreMultiplier B t w s) y‖ ≤ δ ∧
          ‖phaseMultiplier B t w s y-1‖ ≤ δ ∧ ‖fderiv ℝ (phaseMultiplier B t w s) y‖ ≤ δ := by
  obtain ⟨a,ha,haW,_⟩ := profile_lower hw
  obtain ⟨D,hD,hCut⟩ := cut_normal_jet_bound
  obtain ⟨G,hG⟩ := (isCompact_closedBall (0:ℝ²) (2 * |K|)).exists_bound_of_continuousOn
    (hw.toGL.contDiff_vortex.continuous_fderiv (by simp : (∞:ℕ∞ω) ≠ 0)).continuousOn
  let G₀ := max G 0+1
  let M := (a/2)⁻¹ + G₀*(a/2)⁻¹^2
  let C := (1+D)*M
  have hM : 0 ≤ M := by dsimp [M,G₀]; positivity
  have hCG : M ≤ C := le_mul_of_one_le_left hM (by linarith)
  refine ⟨C,hM.trans hCG,?_⟩
  intro B t H hε hε₁ s y hy₁ hy₂
  let δ := B.ε^(7/8:ℝ)
  let W := GLSolvability.vortex w
  let v (z : ℝ²) := B.v s z t
  let α (z : ℝ²) : ℂ := B.cut ‖z‖
  let β (z : ℝ²) : ℂ := 1 - α z
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hradius : ‖y‖ < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.1,(scales H).2.2.2.2.2]
  have hy₀ : 1 ≤ ‖y‖ := H.scales.2.2.2.2.2.1.trans hy₁
  have hvS : ContDiffAt ℝ ∞ v y := by
    have hmem : (s,y) ∈ U B := ⟨mem_univ _,mem_ball_zero_iff.mpr hradius⟩
    have hAt := H.smooth.2.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hmem)
    exact hAt.comp y (show ContDiffAt ℝ ∞ (Prod.mk s : ℝ² → ℝ × ℝ²) y from
      (contDiff_prodMk_right s : ContDiff ℝ ∞ _).contDiffAt)
  have hv := hvS.differentiableAt (by simp)
  have hW : DifferentiableAt ℝ W y := hw.toGL.contDiff_vortex.differentiable (by simp) y
  have hCW : a/2 ≤ ‖W y‖ := by
    change a/2 ≤ ‖GLSolvability.vortex w y‖
    rw [hw.toGL.norm_vortex_eq (norm_ne_zero_iff.mp ((scales H).2.2.1.trans_le hy₁).ne')]
    exact (by linarith : a/2 ≤ a).trans (haW _ hy₀)
  have hCv : a/2 ≤ ‖v y‖ := (div_le_div_of_nonneg_right (haW _ hy₀) (by norm_num)).trans
    (modulus_bounds H hw hε s hradius hy₁).1
  obtain ⟨hd,hJ,_⟩ := H.core s y (mem_closedBall_zero_iff.mpr hy₂)
  have hGW : ‖fderiv ℝ W y‖ ≤ max G 0 := (hG y (mem_closedBall_zero_iff.mpr
    (hy₂.trans (by linarith [H.scales.2.2.2.2.2.2.1,le_abs_self K])))).trans (le_max_left _ _)
  have hDv : ‖fderiv ℝ v y‖ ≤ G₀ := by
    change ‖fderiv ℝ (fun z ↦ v z-W z) y‖ ≤ δ at hJ
    rw [fderiv_fun_sub hv hW] at hJ
    calc
      _ = ‖(fderiv ℝ v y - fderiv ℝ W y)+fderiv ℝ W y‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hJ.trans hε₁) hGW) |>.trans_eq (add_comm _ _)
  have hDW : ‖fderiv ℝ W y‖ ≤ G₀ := hGW.trans (le_add_of_nonneg_right zero_le_one)
  have hδA : (a/2)⁻¹*δ ≤ M*δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity [show 0 ≤ G₀ by positivity])) hδ
  have hRev : ‖fderiv ℝ (fun z ↦ W z-v z) y‖ ≤ δ := by
    have he : (fun z ↦ W z-v z) = -(fun z ↦ v z-W z) := by ext z; simp
    rw [he,fderiv_neg,norm_neg]
    exact hJ
  obtain ⟨hqa,hqb⟩ := scalar_quotient_error hδ (half_pos ha) (by dsimp [G₀]; positivity)
    hv hW hd hJ hCW hDW
  obtain ⟨hqc,hqd⟩ := scalar_quotient_error hδ (half_pos ha) (by dsimp [G₀]; positivity)
    hW hv (by simpa only [norm_sub_rev] using hd) hRev hCv hDv
  have hα : DifferentiableAt ℝ α y := (Complex.ofRealCLM.contDiff.comp
    (cut_norm_smooth B)).differentiable (by simp) y
  have hβ : DifferentiableAt ℝ β y := (differentiableAt_const _).sub hα
  have hα₀ : ‖α y‖ ≤ 1 := by
    simp only [α,Complex.norm_real,Real.norm_of_nonneg (cut_mem B _).1]
    exact (cut_mem B _).2
  have hβ₀ : ‖β y‖ ≤ 1 := by
    rw [show β y = ((1-B.cut ‖y‖ : ℝ) : ℂ) from by simp [β,α],Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (cut_mem B _).2)]
    linarith [(cut_mem B ‖y‖).1]
  have hα₁ : ‖fderiv ℝ α y‖ ≤ D := by
    have hC := (cut_norm_smooth B).differentiable (by simp) y
    have he := (Complex.ofRealCLM.hasFDerivAt.comp y hC.hasFDerivAt).fderiv
    rw [show fderiv ℝ α y = _ from he]
    have hn : ‖Complex.ofRealCLM‖ ≤ 1 :=
      Complex.ofRealCLM.opNorm_le_bound (by norm_num) (fun z ↦ by simp)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (hCut H hy₂))
  have hβ₁ : ‖fderiv ℝ β y‖ ≤ D := by simpa only [β,fderiv_const_sub (1:ℂ),norm_neg] using hα₁
  have hdiffv := (smooth_divAt hvS hw.toGL.contDiff_vortex.contDiffAt
    (norm_ne_zero_iff.mp ((half_pos ha).trans_le hCW).ne')).differentiableAt (by simp)
  have hdiffW := (smooth_divAt hw.toGL.contDiff_vortex.contDiffAt hvS
    (norm_ne_zero_iff.mp ((half_pos ha).trans_le hCv).ne')).differentiableAt (by simp)
  obtain ⟨hA,hDA⟩ := weighted_multiplier_error hδ hD hM hα hdiffW hα₀ hα₁ (hqc.trans hδA) hqd
  obtain ⟨hB,hDB⟩ := weighted_multiplier_error hδ hD hM hβ hdiffv hβ₀ hβ₁ (hqa.trans hδA) hqb
  exact ⟨hA.trans (mul_le_mul_of_nonneg_right hCG hδ),hDA,
    hB.trans (mul_le_mul_of_nonneg_right hCG hδ),hDB⟩

theorem tube_metric_error (H : IsStaticBackground w K B t) (s : ℝ) (y : ℝ²) :
    |tubeFactor (lam B t) (B.curve t) (B.e₁ · t) (B.e₂ · t) s y - 1| ≤ K*B.ε*‖y‖ := by
  unfold tubeFactor
  rw [sub_sub_cancel_left,abs_neg]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (H.curvature s) (norm_nonneg _))

end GPFilament.Regional

end
