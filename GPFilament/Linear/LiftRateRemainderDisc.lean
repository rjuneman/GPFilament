/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyDisc
import GPFilament.Linear.DiscPhase
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftEnergyTransverse
import GPFilament.Linear.PhaseFormJets
import GPFilament.Linear.RegionalGeometry
import GPFilament.Phase.ResidualRadial
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Estimating the disc energy in the core and in the exterior quotient -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Filter Function
open scoped ContDiff InnerProductSpace Interval Topology

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem planar_grad_bound {f : ℝ² → ℂ} {y : ℝ²} {A : ℝ} (h : ‖fderiv ℝ f y‖ ≤ A) :
    planarGradSq f y ≤ 2*A^2 := by
  have hl (i : Fin 2) : ‖fderiv ℝ f y (EuclideanSpace.single i 1)‖ ≤ A :=
    ((fderiv ℝ f y).le_opNorm _).trans (by
      rw [show ‖(EuclideanSpace.single i 1 : ℝ²)‖ = 1 by simp,mul_one]
      exact h)
  unfold planarGradSq
  rw [Fin.sum_univ_two]
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hl 0) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hl 1) 2)).trans_eq (by ring)

private theorem planar_phase_upper {w : ℝ → ℝ} (hw : IsVortexProfile w) {ψ : ℝ² → ℂ} {y : ℝ²}
    (hy : 1 ≤ ‖y‖) {A : ℝ} (hA : 0 ≤ A) (hG : ‖fderiv ℝ ψ y‖ ≤ A) (hI : |(ψ y).im| ≤ A) :
    planarPhaseDensity w ψ y ≤ 8*A^2 := by
  let r := ‖y‖
  let z : ℝ² := !₂[-y 1,y 0]
  have hr := zero_lt_one.trans_le hy
  have hz : ‖z‖ = r := by
    have h := residual_norm_rot y
    change ‖z‖^2 = r^2 at h
    nlinarith only [h,norm_nonneg z,norm_nonneg y]
  have hw₀ := (hw.pos hr).le
  have hw₁ := (hw.lt_one hr).le
  have hW : w r^2 ≤ 1 := pow_le_one₀ hw₀ hw₁
  have hJ : |((fderiv ℝ ψ y z).re / r^2)| ≤ A := by
    rw [abs_div,abs_of_nonneg (sq_nonneg r)]
    have huse := (Complex.abs_re_le_norm _).trans ((fderiv ℝ ψ y).le_opNorm z)
    rw [hz] at huse
    have hR : r ≤ r^2 := by nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr hy)]
    exact (div_le_div_of_nonneg_right (huse.trans (mul_le_mul_of_nonneg_right hG hr.le)) (sq_nonneg r)).trans
      ((div_le_iff₀ (sq_pos_of_pos hr)).mpr (mul_le_mul_of_nonneg_left hR hA))
  have hG' := planar_grad_bound hG
  have hI' := pow_le_pow_left₀ (abs_nonneg _) hI 2
  rw [sq_abs] at hI'
  have hProd : -4*((fderiv ℝ ψ y z).re/r^2)*(ψ y).im ≤ 4*A^2 := by
    have h : |((fderiv ℝ ψ y z).re/r^2)*(ψ y).im| ≤ A^2 := by
      rw [abs_mul]
      exact (mul_le_mul hJ hI (abs_nonneg _) hA).trans_eq (by ring)
    have h' := (neg_le_abs _).trans h
    nlinarith only [h']
  have hmass : 2*w r^2*(ψ y).im^2 ≤ 2*A^2 := by
    have h := mul_le_mul hW hI' (sq_nonneg _) zero_le_one
    nlinarith only [h]
  change w r^2*(planarGradSq ψ y-4*((fderiv ℝ ψ y z).re/r^2)*(ψ y).im+2*w r^2*(ψ y).im^2) ≤ _
  have h := mul_le_mul_of_nonneg_left (show planarGradSq ψ y-4*((fderiv ℝ ψ y z).re/r^2)*(ψ y).im+
    2*w r^2*(ψ y).im^2 ≤ 8*A^2 by linarith only [hG',hProd,hmass]) (sq_nonneg (w r))
  exact h.trans (mul_le_of_le_one_left (by positivity) hW)

private theorem cutoff_deriv_nonneg {p r : ℝ} (hp : 0 < p) (hr : 0 ≤ r) :
    0 ≤ deriv (fun v ↦ Real.smoothTransition ((v^2/p^2-1)/3)) r := by
  let f (v : ℝ) := (v^2/p^2-1)/3
  have h : HasDerivAt f (2*r/p^2/3) r := by
    have h' := ((((hasDerivAt_id r).pow 2).div_const (p^2)).sub_const 1).div_const 3
    simpa only [id_eq,id,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,mul_one,f] using h'
  have hS := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (f r)).hasDerivAt
  have hD := hS.comp r h
  change _ ≤ deriv (Real.smoothTransition ∘ f) r
  rw [hD.deriv]
  exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg (by positivity)

set_option maxHeartbeats 850000 in
theorem splitEnergy_le_core_and_exterior {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∃ R₀ > 0, ∀ {p R : ℝ}, 1 ≤ p → p ≤ K → R₀ ≤ R → 2*p < R →
      ∀ {U : Set ℝ²} {z : ℝ² → ℂ}, IsOpen U → closedBall 0 R ⊆ U → ContDiffOn ℝ ∞ z U →
        ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
          (∀ y ∈ ball 0 R, ‖y‖ ≤ 2*p → ‖z y‖ ≤ A ∧ ‖fderiv ℝ z y‖ ≤ A) →
          (∀ y ∈ ball 0 R, p ≤ ‖y‖ → ‖y‖ ≤ 2*p →
            ‖fderiv ℝ (planarQuotient w z) y‖ ≤ A ∧ |(planarQuotient w z y).im| ≤ A) →
          (∀ y ∈ ball 0 R, 2*p < ‖y‖ →
            ‖fderiv ℝ (planarQuotient w z) y‖ ≤ B/‖y‖ ∧ |(planarQuotient w z y).im| ≤ B/‖y‖) →
          splitEnergy w R z ≤ C*(A^2+(1+Real.log R)*B^2) := by
  let χ (r : ℝ) := max 0 (1-r)
  have hχ : Continuous χ := continuous_const.max (continuous_const.sub continuous_id)
  obtain ⟨κ,hκ,D,R₀,hR₀,hCo⟩ := disc_coercivity hw hχ (fun _ ↦ le_max_left _ _)
    (by norm_num [χ]) (ϱ := 1) (fun r hr ↦ max_eq_left (sub_nonpos.mpr hr))
  obtain ⟨M,hM,hMom⟩ := LiftSize.lift_core_moment_integral hw
  let lam := min (2*Real.pi) κ
  let C := (48*Real.pi*(max 0 K)^2+16*Real.pi+2*(max 0 D)*M^2)/lam
  have hlam : 0 < lam := lt_min (by positivity [Real.pi_pos]) hκ
  refine ⟨C,by unfold C; positivity [Real.pi_pos],R₀,hR₀,?_⟩
  intro p R hp hpK hR₀' hpR U z hU hball hz A B hA hB hCore hAnn hExt
  have hp₀ := zero_lt_one.trans_le hp
  have hR : 0 < R := hR₀.trans_le hR₀'
  have hR₁ : 1 ≤ R := by linarith
  have hp2 : 0 ≤ 2*p := by positivity
  let a (r : ℝ) := Real.smoothTransition ((r^2/p^2-1)/3)
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).div_const (p^2)).sub contDiff_const |>.div_const _)
  have ha₀ (r : ℝ) (hr : r ≤ p) (hr₀ : 0 ≤ r) : a r = 0 := by
    unfold a
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    exact sub_nonpos.mpr ((div_le_iff₀ (sq_pos_of_pos hp₀)).mpr (by
      simpa only [one_mul] using pow_le_pow_left₀ hr₀ hr 2))
  -- The phase identity takes a cutoff that vanishes on the whole left half-line.
  let aPos (r : ℝ) := a (max 0 r)
  have haPos : ContDiff ℝ ∞ aPos := by
    apply contDiff_iff_contDiffAt.mpr
    intro r
    by_cases hr : 0 < r
    · apply ha.contDiffAt.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hr] with v hv
      simp only [aPos,max_eq_right (le_of_lt hv)]
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (show r < p by linarith only [le_of_not_gt hr,hp₀])] with v hv
      exact ha₀ _ (max_le hp₀.le hv.le) (le_max_left _ _)
  have haPos₀ (r : ℝ) (hr : r ≤ p) : aPos r = 0 :=
    ha₀ _ (max_le hp₀.le hr) (le_max_left _ _)
  have haPos₁ (r : ℝ) (hr : 2*p ≤ r) : aPos r = 1 := by
    dsimp only [aPos]
    rw [max_eq_right (hp2.trans hr)]
    unfold a
    apply Real.smoothTransition.one_of_one_le
    have h := pow_le_pow_left₀ hp2 hr 2
    have h' : (4:ℝ) ≤ r^2/p^2 := (le_div_iff₀ (sq_pos_of_pos hp₀)).mpr (by nlinarith only [h])
    linarith only [h']
  have haPosD (r : ℝ) (hr : 0 ≤ r) : 0 ≤ deriv aPos r := by
    by_cases hr₀ : 0 < r
    · have h : aPos =ᶠ[𝓝 r] a := by
        filter_upwards [Ioi_mem_nhds hr₀] with v hv
        simp only [aPos,max_eq_right (le_of_lt hv)]
      rw [h.deriv_eq]
      exact cutoff_deriv_nonneg hp₀ hr
    · have h : aPos =ᶠ[𝓝 r] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds (show r < p by linarith only [le_of_not_gt hr₀,hp₀])] with v hv
        exact haPos₀ v hv.le
      rw [h.deriv_eq,deriv_const]
  have haMem (r : ℝ) : aPos r ∈ Icc 0 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let ψ := planarQuotient w z
  let F (y : ℝ²) := (1-aPos ‖y‖)*planarFormDensity w z y
  let G (y : ℝ²) := aPos ‖y‖*planarPhaseDensity w ψ y
  have hdisc := discForm_phase hw hp₀ (by linarith only [hp₀] : p < 2*p) hpR haPos haPos₀ haPos₁
    hU hball (hz.of_le (by simp))
  have hcor : 0 ≤ ∫ y in ball (0:ℝ²) R, deriv aPos ‖y‖*(logDeriv w ‖y‖*‖z y‖^2) := by
    apply setIntegral_nonneg measurableSet_ball
    intro y _
    have hlog : 0 ≤ logDeriv w ‖y‖ := by
      by_cases hy : y = 0
      · rw [hy,norm_zero,logDeriv_apply,hw.apply_zero,div_zero]
      · rw [logDeriv_apply]
        exact div_nonneg (hw.toGL.deriv_pos (norm_pos_iff.mpr hy)).le (hw.pos (norm_pos_iff.mpr hy)).le
    exact mul_nonneg (haPosD _ (norm_nonneg _)) (mul_nonneg hlog (sq_nonneg _))
  have hF (y : ℝ²) (hy : y ∈ ball 0 R) : F y ≤ (closedBall (0:ℝ²) (2*p)).indicator (fun _ ↦ 4*A^2) y := by
    by_cases h : ‖y‖ ≤ 2*p
    · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h)]
      obtain ⟨hv,hg⟩ := hCore y hy h
      have hW : w ‖y‖ ≤ 1 := by
        by_cases hy₀ : y = 0
        · simp [hy₀,hw.apply_zero]
        · exact (hw.lt_one (norm_pos_iff.mpr hy₀)).le
      have hW₀ : 0 ≤ w ‖y‖ := hw.norm_vortex y ▸ norm_nonneg _
      have hI : |⟪vortex w y,z y⟫_ℝ| ≤ A :=
        (abs_real_inner_le_norm ..).trans (by
          rw [hw.norm_vortex]
          exact (mul_le_mul hW hv (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      have hI' := pow_le_pow_left₀ (abs_nonneg _) hI 2
      rw [sq_abs] at hI'
      have hneg : 0 ≤ (1-w ‖y‖^2)*‖z y‖^2 := mul_nonneg
        (sub_nonneg.mpr (pow_le_one₀ hW₀ hW)) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left (show planarFormDensity w z y ≤ 4*A^2 by
        unfold planarFormDensity
        linarith only [planar_grad_bound hg,hI',hneg]) (sub_nonneg.mpr (haMem ‖y‖).2)).trans ?_
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (haMem ‖y‖).1)
    · rw [indicator_of_notMem (fun hy₀ ↦ h (mem_closedBall_zero_iff.mp hy₀))]
      simp only [F,haPos₁ _ (le_of_not_ge h),sub_self,zero_mul,le_refl]
  let I (y : ℝ²) := (closedBall (0:ℝ²) (2*p)).indicator (fun _ ↦ 8*A^2) y
  let J (y : ℝ²) := 8*B^2*(max 1 ‖y‖)⁻¹^2
  have hI₀ (y : ℝ²) : 0 ≤ I y := Set.indicator_nonneg (fun _ _ ↦ by positivity) y
  have hJ₀ (y : ℝ²) : 0 ≤ J y := by unfold J; positivity
  have hG (y : ℝ²) (hy : y ∈ ball 0 R) : G y ≤ I y+J y := by
    by_cases h : p ≤ ‖y‖
    · have hy₁ := hp.trans h
      by_cases hy₂ : ‖y‖ ≤ 2*p
      · obtain ⟨hgrad,hphase⟩ := hAnn y hy h hy₂
        have h := planar_phase_upper hw hy₁ hA hgrad hphase
        refine (mul_le_mul_of_nonneg_left h (haMem ‖y‖).1).trans ?_
        refine (mul_le_of_le_one_left (by positivity) (haMem ‖y‖).2).trans ?_
        unfold I
        rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hy₂)]
        exact le_add_of_nonneg_right (hJ₀ y)
      · obtain ⟨hgrad,hphase⟩ := hExt y hy (lt_of_not_ge hy₂)
        have h := planar_phase_upper hw hy₁ (show 0 ≤ B/‖y‖ by positivity) hgrad hphase
        refine (mul_le_mul_of_nonneg_left h (haMem ‖y‖).1).trans ?_
        refine (mul_le_of_le_one_left (by positivity) (haMem ‖y‖).2).trans ?_
        have h' : 8*(B/‖y‖)^2 = J y := by unfold J; rw [max_eq_right hy₁,div_eq_mul_inv]; ring
        rw [h']
        exact le_add_of_nonneg_left (hI₀ y)
    · simp only [G,haPos₀ _ (le_of_not_ge h),zero_mul]
      exact add_nonneg (hI₀ y) (hJ₀ y)
  have hz' : ∀ y ∈ U, ContDiffAt ℝ ∞ z y := fun y hy ↦ (hz y hy).contDiffAt (hU.mem_nhds hy)
  have hWc : Continuous (fun y : ℝ² ↦ w ‖y‖) := by
    simpa only [hw.norm_vortex] using hw.contDiff_vortex.continuous.norm
  have hFc : ContinuousOn F (closedBall 0 R) := by
    have hGrad : ContinuousOn (planarGradSq z) U := by
      unfold planarGradSq
      exact continuousOn_finsetSum _ fun i _ ↦
        (((hz.fderiv_of_isOpen hU (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousOn.clm_apply continuousOn_const).norm.pow 2)
    refine ((continuous_const.sub (haPos.continuous.comp continuous_norm)).continuousOn.mul ?_).mono hball
    unfold planarFormDensity
    exact (hGrad.sub ((continuousOn_const.sub (hWc.pow 2).continuousOn).mul (hz.continuousOn.norm.pow 2))).add
      ((hw.contDiff_vortex.continuous.continuousOn.inner hz.continuousOn).pow 2 |>.const_mul 2)
  have hGc : ContinuousOn G (closedBall 0 R) := by
    intro y hy
    by_cases hy₀ : y = 0
    · subst y
      have hh : G =ᶠ[𝓝 (0:ℝ²)] fun _ ↦ 0 := by
        filter_upwards [ball_mem_nhds (0:ℝ²) hp₀] with v hv
        unfold G
        rw [haPos₀ _ (mem_ball_zero_iff.mp hv).le,zero_mul]
      exact (continuousAt_const.congr hh.symm).continuousWithinAt
    · have hz₀ : ContDiffAt ℝ ∞ ψ y := by
        have hW : ContDiffAt ℝ ∞ (fun x ↦ Complex.I * GLSolvability.vortex w x) y :=
          contDiffAt_const.mul hw.toGL.contDiff_vortex.contDiffAt
        change ContDiffAt ℝ ∞ (fun x ↦ z x / (Complex.I * GLSolvability.vortex w x)) y
        exact PhaseForm.smooth_divAt (hz' y (hball hy)) hW
          (mul_ne_zero Complex.I_ne_zero (hw.toGL.vortex_ne_zero hy₀))
      have hψ := (hz₀.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousAt
      have hf : ContinuousAt (planarGradSq ψ) y := by
        unfold planarGradSq
        simp only [Fin.sum_univ_two]
        exact ((hψ.clm_apply (continuousAt_const (y := EuclideanSpace.single (0:Fin 2) 1))).norm.pow 2).add
          ((hψ.clm_apply (continuousAt_const (y := EuclideanSpace.single (1:Fin 2) 1))).norm.pow 2)
      have hi := Complex.continuous_im.continuousAt.comp hz₀.continuousAt
      have hrot : ContinuousAt (fun z : ℝ² ↦ (!₂[-z 1,z 0] : ℝ²)) y := by fun_prop
      have hq := (Complex.continuous_re.continuousAt.comp (hψ.clm_apply hrot)).div
        (continuous_norm.continuousAt.pow 2) (pow_ne_zero _ (norm_ne_zero_iff.mpr hy₀))
      unfold G planarPhaseDensity
      exact ((haPos.continuous.comp continuous_norm).continuousAt.mul
        ((hWc.continuousAt.pow 2).mul ((hf.sub ((hq.const_mul 4).mul hi)).add
          (((hWc.continuousAt.pow 2).const_mul 2).mul (hi.pow 2))))).continuousWithinAt
  have hFint : IntegrableOn F (ball 0 R) :=
    (hFc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hGint : IntegrableOn G (ball 0 R) :=
    (hGc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hFb : (∫ y in ball (0:ℝ²) R, F y) ≤ 16*Real.pi*(max 0 K)^2*A^2 := by
    have hfc : IntegrableOn (fun _ : ℝ² ↦ 4*A^2) (closedBall 0 (2*p)) :=
      (continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
    have hfc' := hfc.integrable_indicator measurableSet_closedBall
    refine (setIntegral_mono_on hFint hfc'.integrableOn measurableSet_ball hF).trans ?_
    rw [setIntegral_indicator measurableSet_closedBall,inter_eq_right.mpr (closedBall_subset_ball hpR),
      setIntegral_const,measureReal_def,EuclideanSpace.volume_closedBall_fin_two,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hp2,ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [smul_eq_mul]
    have h := pow_le_pow_left₀ hp₀.le (hpK.trans (le_max_right 0 K)) 2
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ Real.pi*A^2 by positivity)]
  have hGb : (∫ y in ball (0:ℝ²) R, G y) ≤
      32*Real.pi*(max 0 K)^2*A^2+16*Real.pi*(1+Real.log R)*B^2 := by
    have henv : Continuous (fun y : ℝ² ↦ 8*B^2*(max 1 ‖y‖)⁻¹^2) :=
      (((continuous_const.max continuous_norm).inv₀ (fun _ ↦
        (zero_lt_one.trans_le (le_max_left 1 _)).ne')).pow 2).const_mul _
    have hji : IntegrableOn J (ball 0 R) :=
      (henv.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hii : IntegrableOn I (ball 0 R) := by
      have hci : IntegrableOn (fun _ : ℝ² ↦ 8*A^2) (closedBall 0 (2*p)) :=
        continuous_const.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
      exact (hci.integrable_indicator measurableSet_closedBall).integrableOn
    refine (setIntegral_mono_on hGint (hii.add hji) measurableSet_ball hG).trans ?_
    change (∫ x in ball (0:ℝ²) R, I x+J x) ≤ _
    rw [integral_add hii hji]
    have h₀ : (∫ y in ball (0:ℝ²) R, I y) ≤ 32*Real.pi*(max 0 K)^2*A^2 := by
      unfold I
      rw [setIntegral_indicator measurableSet_closedBall,inter_eq_right.mpr (closedBall_subset_ball hpR),
        setIntegral_const,measureReal_def,EuclideanSpace.volume_closedBall_fin_two,
        ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hp2,ENNReal.toReal_ofReal Real.pi_pos.le,
        smul_eq_mul]
      have h := pow_le_pow_left₀ hp₀.le (hpK.trans (le_max_right 0 K)) 2
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ Real.pi*A^2 by positivity)]
    have h₁ : (∫ y in ball (0:ℝ²) R, J y) ≤ 16*Real.pi*(1+Real.log R)*B^2 := by
      unfold J
      rw [integral_const_mul,LiftSize.inverse_radius_mass hR₁]
      nlinarith only [show 0 ≤ Real.pi*B^2 by positivity]
    exact add_le_add h₀ h₁
  let z₀ := (ball (0:ℝ²) 1).indicator z
  have hZ₀ (y : ℝ²) (hy : y ∈ ball 0 R) : ‖z₀ y‖ ≤ A*LiftSize.energyRadiusWeight y := by
    by_cases h : y ∈ ball (0:ℝ²) 1
    · have h' := (mem_ball_zero_iff.mp h).le
      dsimp only [z₀]
      rw [indicator_of_mem h,LiftSize.energyRadiusWeight,max_eq_left h',inv_one,mul_one]
      exact (hCore y hy (by linarith only [h',hp])).1
    · dsimp only [z₀]
      rw [indicator_of_notMem h,norm_zero]
      exact mul_nonneg hA (LiftSize.energy_weight_nonneg y)
  have hMom' (j : Fin 2) : |cutoffMoment w χ R z j| ≤ M*A := by
    have heq : cutoffMoment w χ R z j = cutoffMoment w χ R z₀ j := by
      unfold cutoffMoment
      apply setIntegral_congr_fun measurableSet_ball
      intro y _
      by_cases h : y ∈ ball (0:ℝ²) 1
      · dsimp only [z₀]
        rw [indicator_of_mem h]
      · have h' : 1 ≤ ‖y‖ := le_of_not_gt (fun hl ↦ h (mem_ball_zero_iff.mpr hl))
        simp only [χ,max_eq_left (sub_nonpos.mpr h'),zero_mul]
    rw [heq]
    exact hMom hR₁ hA hZ₀ j
  have hS : (∑ j, cutoffMoment w χ R z j^2) ≤ 2*M^2*A^2 := by
    rw [Fin.sum_univ_two,← sq_abs (cutoffMoment _ _ _ _ 0),← sq_abs (cutoffMoment _ _ _ _ 1)]
    exact (add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hMom' 0) 2)
      (pow_le_pow_left₀ (abs_nonneg _) (hMom' 1) 2)).trans_eq (by ring)
  have hc := hCo R hR₀' hU hball (hz.of_le (by simp))
  have hSplit₀ : 0 ≤ ∫ r in (0:ℝ)..R, (w r * deriv (zeroPhase w z) r)^2*r :=
    intervalIntegral.integral_nonneg hR.le (fun r hr ↦ mul_nonneg (sq_nonneg _) hr.1)
  have hSplit₁ : 0 ≤ ∫ y in ball (0:ℝ²) R, planarEnergyDensity w (withoutZeroPhase w z) y := by
    apply integral_nonneg
    intro v
    unfold planarEnergyDensity planarGradSq
    positivity
  have hD' := mul_le_mul_of_nonneg_right (le_max_right 0 D)
    (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 2))) fun j _ ↦ sq_nonneg (cutoffMoment w χ R z j))
  have hD'' := mul_le_mul_of_nonneg_left hS (le_max_left 0 D)
  have hCo' : lam*splitEnergy w R z ≤ discForm w R z + (max 0 D)*(2*M^2*A^2) := by
    unfold splitEnergy
    rw [mul_add]
    refine (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hSplit₀)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hSplit₁)).trans (hc.trans ?_)
    exact add_le_add_right (hD'.trans hD'') _
  have hDisc : discForm w R z ≤ 48*Real.pi*(max 0 K)^2*A^2+16*Real.pi*(1+Real.log R)*B^2 := by
    rw [hdisc]
    exact ((sub_le_self _ hcor).trans (add_le_add hFb hGb)).trans_eq (by ring)
  unfold C
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hlam).mpr
  rw [mul_comm _ lam]
  refine hCo'.trans ((add_le_add hDisc le_rfl).trans ?_)
  have hLog : 0 ≤ 1+Real.log R := by linarith only [Real.log_nonneg hR₁]
  nlinarith only [show 0 ≤ Real.pi*A^2 by positivity,
    show 0 ≤ Real.pi*(max 0 K)^2*((1+Real.log R)*B^2) by positivity,
    show 0 ≤ max 0 D*M^2*((1+Real.log R)*B^2) by positivity]

end GPFilament.LiftRate

end
