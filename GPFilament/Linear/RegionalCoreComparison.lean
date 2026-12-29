/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalRawCore

/-! # Comparison of the raw transverse density in the core -/

@[expose] public noncomputable section

open Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem coreMultiplier_differentiable (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (hε : B.ε^(3/4:ℝ) ≤ 1/2) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) :
    DifferentiableAt ℝ (coreMultiplier B t w s) y := by
  by_cases hr : ‖y‖ < B.r₁
  · have he : coreMultiplier B t w s =ᶠ[𝓝 y] fun _ ↦ 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hr] with q hq
      simp only [coreMultiplier,cut_zero H (norm_nonneg q) hq.le,Complex.ofReal_zero,zero_mul,add_zero]
    exact (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq he
  have hn := (modulus_bounds H hw hε s hy (le_of_not_gt hr)).1
  have hv : B.v s y t ≠ 0 :=
    norm_ne_zero_iff.mp ((half_pos (hw.pos ((scales H).2.2.1.trans_le (le_of_not_gt hr)))).trans_le hn).ne'
  have hm : (s,y) ∈ U B := ⟨mem_univ _,mem_ball_zero_iff.mpr hy⟩
  have hs : ContDiff ℝ ∞ (Prod.mk s : ℝ² → ℝ × ℝ²) := contDiff_prodMk_right s
  have hvc : ContDiffAt ℝ ∞ (fun z ↦ B.v s z t) y :=
    (H.smooth.2.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hm)).comp y hs.contDiffAt
  have hq := (PhaseForm.smooth_divAt hw.toGL.contDiff_vortex.contDiffAt hvc hv).differentiableAt (by simp)
  have ha := ((Complex.ofRealCLM.contDiff.comp (cut_norm_smooth B)).differentiable (by simp) y)
  exact (differentiableAt_const _).add (ha.mul (hq.sub_const 1))

theorem coreMultiplier_jet_bound (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ 1 → ∀ s {y : ℝ²}, ‖y‖ ≤ 2*B.r₁ →
        ‖coreMultiplier B t w s y-1‖ ≤ C*B.ε^(7/8:ℝ) ∧
          ‖fderiv ℝ (coreMultiplier B t w s) y‖ ≤ C*B.ε^(7/8:ℝ) := by
  obtain ⟨C,hC,hJ⟩ := transition_jets hw K
  refine ⟨C,hC,?_⟩
  intro B t H hε hε' s y hy
  by_cases hr : B.r₁ ≤ ‖y‖
  · exact ⟨(hJ H hε hε' s hr hy).1,(hJ H hε hε' s hr hy).2.1⟩
  · have he : coreMultiplier B t w s =ᶠ[𝓝 y] fun _ ↦ 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (lt_of_not_ge hr)] with q hq
      simp only [coreMultiplier,cut_zero H (norm_nonneg q) hq.le,Complex.ofReal_zero,zero_mul,add_zero]
    rw [he.eq_of_nhds,he.fderiv_eq,fderiv_fun_const,sub_self,norm_zero,norm_zero]
    exact ⟨by positivity [(scales H).2.1.le],by positivity [(scales H).2.1.le]⟩

theorem raw_core_comparison (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h → ∀ s {y : ℝ²}, ‖y‖ ≤ 2*B.r₁ →
        let x := B.point t s y
        let z := B.reduced t w h s
        let S := ‖fderiv ℝ h x (B.tangent t s)‖^2
        |raw B t h x-S-planarFormDensity w z y| ≤
          C*B.ε^(7/8:ℝ)*(S+planarGradSq z y+‖z y‖^2) := by
  obtain ⟨M,hM,hJ⟩ := coreMultiplier_jet_bound hw K
  let C := 500*(1+M)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B t H hε hsmall h hh s y hy
  let x := B.point t s y
  let u (q : ℝ²) := rotateBack B t s q*h (B.point t s q)
  let m := coreMultiplier B t w s
  let z := B.reduced t w h s
  let F := fderiv ℝ h x
  let S := ‖F (B.tangent t s)‖^2
  let N := ‖F (B.e₁ s t)‖^2+‖F (B.e₂ s t)‖^2
  let G := planarGradSq z y
  let δ := B.ε^(7/8:ℝ)
  let D := (4*M+2)*δ
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hδ₁ : δ ≤ 1 := by
    have H := mul_le_mul_of_nonneg_right (show 1 ≤ C by dsimp [C]; linarith) hδ
    simpa only [one_mul] using H.trans hsmall
  have hD₁ : D ≤ 1 := by
    have H := mul_le_mul_of_nonneg_right (show 4*M+2 ≤ C by dsimp [C]; linarith) hδ
    exact H.trans hsmall
  have hD₀ : 0 ≤ D := by dsimp [D]; positivity
  have hsmall' : M*δ ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_right (show 2*M ≤ C by dsimp [C]; linarith) hδ
    linarith only [h,hsmall]
  have hy' : ‖y‖ < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.1,(scales H).2.2.2.2.2]
  have hu : DifferentiableAt ℝ u y := (rotateBack_jet H s hy').differentiableAt.mul
    ((hh.differentiable (by simp) x).comp y ((H.tube.framed.hasFDerivAt_tubePoint s y).comp
      y (hasFDerivAt_prodMk_right s y)).differentiableAt)
  have hm := coreMultiplier_differentiable H hw hε s hy'
  obtain ⟨hUm,hDm⟩ := hJ H hε hδ₁ s hy
  have hz : z = fun q ↦ m q*u q := funext (reduced_eq_mul w h s)
  have hμ : ‖u y‖ ≤ 2*‖z y‖ := by
    have H₀ := (recover_multiplier_jet (v := 0) hu hm hsmall' hUm
      (by rw [map_zero,norm_zero]; positivity)).1
    rw [hz]
    exact H₀
  have hn : ‖u y‖ = ‖h x‖ := by unfold u; rw [norm_mul,norm_rotateBack,one_mul]
  have hMass := hμ
  rw [hn] at hMass
  let A (j : Fin 2) := F (normalDirection B t s j)
  let J (j : Fin 2) := fderiv ℝ z y (EuclideanSpace.single j 1)
  have hJet (j : Fin 2) :
      ‖rotateBack B t s y*A j-J j‖ ≤ D*(‖J j‖+‖z y‖) := by
    let e := EuclideanSpace.single j (1:ℝ)
    have hNorm : ‖(e:ℝ²)‖ = 1 := by
      simpa only [e,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one j
    have hMe : ‖fderiv ℝ m y e‖ ≤ M*δ :=
      ((fderiv ℝ m y).le_opNorm e).trans (by rw [hNorm,mul_one]; exact hDm)
    have hJ' := (recover_multiplier_jet hu hm hsmall' hUm hMe).2
    rw [← hz] at hJ'
    have hz' : coreMultiplier B t w s y * u y = z y := congrFun hz y |>.symm
    rw [hz'] at hJ'
    have hU' := rotateBack_direction_error H s hh hy' hy j
    change ‖fderiv ℝ u y e-rotateBack B t s y*A j‖ ≤ δ*‖h x‖ at hU'
    change ‖J j-fderiv ℝ u y e‖ ≤ _ at hJ'
    have hh := (norm_sub_le_norm_sub_add_norm_sub (rotateBack B t s y*A j) (fderiv ℝ u y e) (J j))
    rw [norm_sub_rev (rotateBack B t s y*A j) (fderiv ℝ u y e),
      norm_sub_rev (fderiv ℝ u y e) (J j)] at hh
    refine hh.trans ((add_le_add (hU'.trans (mul_le_mul_of_nonneg_left hMass hδ)) hJ').trans ?_)
    dsimp only [D,J,e] at *
    nlinarith only [mul_nonneg hδ (norm_nonneg (fderiv ℝ z y (EuclideanSpace.single j 1)))]
  have hG : |N-G| ≤ 12*D*(G+‖z y‖^2) := by
    have h (j : Fin 2) : |‖A j‖^2-‖J j‖^2| ≤ 6*D*(‖J j‖^2+‖z y‖^2) := by
      have ht := perturbed_norm_sq hD₀ hD₁ (by positivity : 0 ≤ ‖J j‖+‖z y‖)
        (le_add_of_nonneg_right (norm_nonneg _)) (hJet j)
      rw [norm_mul,norm_rotateBack,one_mul] at ht
      exact ht.trans (by nlinarith only [mul_nonneg hD₀ (sq_nonneg (‖J j‖-‖z y‖))])
    have hG' : G = ‖J 0‖^2+‖J 1‖^2 := by unfold G planarGradSq J; simp [Fin.sum_univ_two]
    have hN' : N = ‖A 0‖^2+‖A 1‖^2 := by simp [N,A,normalDirection]
    rw [hN',hG']
    rw [show (‖A 0‖^2+‖A 1‖^2)-(‖J 0‖^2+‖J 1‖^2) =
      (‖A 0‖^2-‖J 0‖^2)+(‖A 1‖^2-‖J 1‖^2) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (h 0) (h 1)).trans
      (by nlinarith only [mul_nonneg hD₀ (sq_nonneg ‖J 0‖),mul_nonneg hD₀ (sq_nonneg ‖J 1‖)]))
  have hG₀ : 0 ≤ G := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT := transport_core_bound H h s hy' hy
  change _ ≤ 2*δ*(S+N+‖h x‖^2) at hT
  have hN : N ≤ 13*G+12*‖z y‖^2 := by
    have h := (abs_le.mp hG).2
    nlinarith only [h,mul_le_mul_of_nonneg_right hD₁ (by positivity : 0 ≤ G+‖z y‖^2)]
  have hT' := hT.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl hN) (pow_le_pow_left₀ (norm_nonneg _) hMass 2))
      (show 0 ≤ 2*δ by positivity))
  let W := GLSolvability.vortex w y
  have hW : ‖W‖ ≤ 1 := by
    rw [show ‖W‖ = w ‖y‖ from hw.norm_vortex y]
    by_cases h : y = 0
    · simpa only [h,norm_zero,hw.apply_zero] using (zero_le_one : (0:ℝ) ≤ 1)
    · exact (hw.lt_one (norm_pos_iff.mpr h)).le
  have hvw := (H.core s y (mem_closedBall_zero_iff.mpr hy)).1
  have hv : ‖B.v s y t‖ ≤ 2 := by
    have H := norm_add_le (B.v s y t - W) W
    rw [sub_add_cancel] at H
    exact H.trans (by linarith only [hvw,hW,hδ₁])
  have hUZ : ‖u y-z y‖ ≤ 2*M*δ*‖z y‖ := by
    rw [hz,norm_sub_rev,show m y*u y-u y = (m y-1)*u y by ring,norm_mul]
    exact (mul_le_mul hUm hμ (norm_nonneg _) (by positivity)).trans_eq (by rw [← hz]; ring)
  have hPot := abs_potential_change (a := B.v s y t) (b := W) (u := u y) (z := z y)
    (δ := (2*M+1)*δ) (by positivity)
    (by have H := mul_le_mul_of_nonneg_right (show 2*M+1 ≤ C by dsimp [C]; linarith) hδ
        exact H.trans hsmall)
    hv (hW.trans (by norm_num)) (hvw.trans (by nlinarith only [mul_nonneg hM hδ]))
    (hUZ.trans (by nlinarith only [mul_nonneg hδ (norm_nonneg (z y))]))
  have hRaw := raw_sub_long_eq H h s hy'
  change |raw B t h x-S-planarFormDensity w z y| ≤ C*δ*(S+G+‖z y‖^2)
  change raw B t h x-S = N + planarPotential (B.v s y t) (u y) -
    B.c*⟪Complex.I*h x,F (B.Y x t)⟫_ℝ + B.c*B.θ x t*‖h x‖^2 at hRaw
  rw [hRaw]
  have hplan : planarFormDensity w z y = G+planarPotential W (z y) := by
    unfold planarFormDensity planarPotential G
    rw [vortex_eq]
    dsimp only [W]
    rw [show ‖GLSolvability.vortex w y‖ = w ‖y‖ from hw.norm_vortex y]
    ring
  rw [hplan,show N+planarPotential (B.v s y t) (u y)-B.c*⟪Complex.I*h x,F (B.Y x t)⟫_ℝ +
    B.c*B.θ x t*‖h x‖^2-(G+planarPotential W (z y)) =
    ((N-G)+(planarPotential (B.v s y t) (u y)-planarPotential W (z y)))+
      (-(B.c*⟪Complex.I*h x,F (B.Y x t)⟫_ℝ)+B.c*B.θ x t*‖h x‖^2) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  dsimp only [C,D]
  nlinarith only [hG,hPot,hT',mul_nonneg hδ hG₀,mul_nonneg hδ (sq_nonneg ‖z y‖),
    mul_nonneg hδ (sq_nonneg ‖F (B.tangent t s)‖),
    mul_nonneg (mul_nonneg hM hδ) hG₀,mul_nonneg (mul_nonneg hM hδ) (sq_nonneg ‖z y‖),
    mul_nonneg (mul_nonneg hM hδ) (sq_nonneg ‖F (B.tangent t s)‖)]

end GPFilament.Regional

end
