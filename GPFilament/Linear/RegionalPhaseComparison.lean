/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalTubePhase

/-! # Comparison of the phase density across the transition annulus -/

@[expose] public noncomputable section

open Set Metric Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.Regional

open DiscPhase PhaseForm

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

theorem phaseMultiplier_differentiable (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ < radius B) (hy₀ : 0 < ‖y‖) :
    DifferentiableAt ℝ (phaseMultiplier B t w s) y := by
  have hm : (s,y) ∈ U B := ⟨mem_univ _,mem_ball_zero_iff.mpr hy⟩
  have hs : ContDiff ℝ ∞ (Prod.mk s : ℝ² → ℝ × ℝ²) := contDiff_prodMk_right s
  have hvc : ContDiffAt ℝ ∞ (fun z ↦ B.v s z t) y :=
    (H.smooth.2.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hm)).comp y hs.contDiffAt
  have hq := (smooth_divAt hvc hw.toGL.contDiff_vortex.contDiffAt
    (hw.toGL.vortex_ne_zero (norm_ne_zero_iff.mp hy₀.ne'))).differentiableAt (by simp)
  have ha := ((Complex.ofRealCLM.contDiff.comp (cut_norm_smooth B)).differentiable (by simp) y)
  exact (differentiableAt_const _).add (((differentiableAt_const _).sub ha).mul (hq.sub_const 1))

theorem phase_reference_jet (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(7/8:ℝ) ≤ B.ε^(3/4:ℝ) → C*B.ε^(7/8:ℝ) ≤ 1 →
      ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h → ∀ s {y : ℝ²}, B.r₁ < ‖y‖ → ‖y‖ < radius B →
        let x := B.point t s y
        let z := B.reduced t w h s
        let q := planarQuotient w z
        let u := ψ B t h x
        let E := planarGradSq q y + (q y).im^2
        let M := (Metric.closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y
        ‖u‖ ≤ 2*‖q y‖ ∧
          u.im^2 ≤ 2*(q y).im^2 + C*B.ε^(7/8:ℝ)*M ∧
          |normalPhase ‖V B t x‖ (tubeDrift B t s y) (normalJet B t h s y) u -
            planarPhaseDensity w q y| ≤ C*B.ε^(3/4:ℝ)*E + C*B.ε^(7/8:ℝ)*M := by
  obtain ⟨D,hD,hJ⟩ := transition_jets hw K
  obtain ⟨a,ha,haW,_⟩ := profile_lower hw
  let C := 64+3600*D*(1+a⁻¹^2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₁ : 4*D ≤ C := by
    dsimp only [C]
    nlinarith only [hD,mul_nonneg hD (sq_nonneg a⁻¹)]
  refine ⟨C,hC,?_⟩
  intro B t H hε hpow hsmall h hh s y hr hy
  let x := B.point t s y
  let z := B.reduced t w h s
  let q := planarQuotient w z
  let u := ψ B t h x
  let ρ := ‖V B t x‖
  let A := normalJet B t h s y
  let F (j : Fin 2) := fderiv ℝ q y (EuclideanSpace.single j 1)
  let E := planarGradSq q y+(q y).im^2
  let M := (closedBall (0:ℝ²) (2*B.r₁)).indicator (fun y ↦ ‖z y‖^2) y
  let δ := B.ε^(7/8:ℝ)
  let ε' := B.ε^(3/4:ℝ)
  have hδ : 0 ≤ δ := Real.rpow_nonneg (scales H).2.1.le _
  have hε₀ : 0 ≤ ε' := Real.rpow_nonneg (scales H).2.1.le _
  have hr₀ := (scales H).2.2.1.trans hr
  have hr₁ := H.scales.2.2.2.2.2.1.trans hr.le
  have ⟨hρ,hρw⟩ := point_modulus_error H hw hε s hy hr.le
  have hcoef := abs_normalPhase_coeff (ρ := ρ) (v := w ‖y‖) (δ := ε') (norm_nonneg _) hρ
    (hw.pos hr₀).le (hw.lt_one hr₀).le hε₀ hρw (angularCoefficient_bound hr₁)
    (tubeDrift_error H s hy hr.le) F (q y)
  have hEe : normalPhaseEnergy F (q y) = E := by unfold normalPhaseEnergy E planarGradSq F; simp [Fin.sum_univ_two]
  rw [hEe] at hcoef
  have hNorm : 0 ≤ E := by rw [← hEe]; exact normalPhaseEnergy_nonneg _ _
  have hEq : planarPhaseDensity w q y = normalPhase (w ‖y‖) (angularCoefficient y) F (q y) :=
    planarPhaseDensity_normal w q y
  change ‖u‖ ≤ 2*‖q y‖ ∧ u.im^2 ≤ 2*(q y).im^2+C*δ*M ∧
    |normalPhase ρ (tubeDrift B t s y) A u - planarPhaseDensity w q y| ≤ C*ε'*E+C*δ*M
  by_cases hrr : 2*B.r₁ < ‖y‖
  · have hu' : q y = u := planarQuotient_eq H hw hε s hy hrr.le
    have hF : F = A := funext (normal_grad_eq H hw hε hh s hy hrr)
    have hM : M = 0 := indicator_of_notMem (fun hy ↦ hrr.not_ge (mem_closedBall_zero_iff.mp hy)) _
    rw [hM,hEq,hu',hF]
    simp only [mul_zero,add_zero]
    rw [hu',hF] at hcoef
    have hc : 64 ≤ C := by dsimp [C]; linarith [mul_nonneg hD (show 0 ≤ 1+a⁻¹^2 by positivity)]
    exact ⟨by linarith [norm_nonneg u],by linarith [sq_nonneg u.im],
      hcoef.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hε₀) hNorm)⟩
  have hy₂ := le_of_not_gt hrr
  have hM : M = ‖z y‖^2 := indicator_of_mem (mem_closedBall_zero_iff.mpr hy₂) _
  have hδ₁ : δ ≤ 1 := hpow.trans (hε.trans (by norm_num))
  obtain ⟨_,_,hm,hm'⟩ := hJ H hε hδ₁ s hr.le hy₂
  let m := phaseMultiplier B t w s
  let U := ψ B t h ∘ B.point t s
  have huS : DifferentiableAt ℝ (ψ B t h) x := by
    have hmin := (modulus_bounds H hw hε s hy hr.le).1
    rw [← norm_V_point H s hy] at hmin
    exact (smoothAt_quotient (slice_smooth H) hh (norm_ne_zero_iff.mp ((half_pos (hw.pos hr₀)).trans_le hmin).ne')).differentiableAt (by simp)
  have huD : DifferentiableAt ℝ U y := huS.comp y
    (((H.tube.framed.hasFDerivAt_tubePoint s y).comp y (hasFDerivAt_prodMk_right s y)).differentiableAt)
  have hmD := phaseMultiplier_differentiable H hw s hy hr₀
  have hq : q =ᶠ[𝓝 y] fun x ↦ m x*U x := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hr,
      (isOpen_lt continuous_norm continuous_const).mem_nhds hy] with y hy hy'
    exact planarQuotient_eq_mul H hw hε h s hy' hy.le
  have hq₀ : q y = m y*U y := hq.eq_of_nhds
  have hD₁ : D*δ ≤ 1/2 := by
    have H := mul_le_mul_of_nonneg_right hC₁ hδ
    linarith only [H,hsmall,mul_nonneg hD hδ]
  have hU₀ : ‖u‖ ≤ 2*‖q y‖ := by
    rw [hq₀]
    exact (recover_multiplier_jet (v := 0) huD hmD hD₁ hm (by rw [map_zero,norm_zero]; positivity)).1
  have hqU : ‖u-q y‖ ≤ 2*D*δ*‖q y‖ := by
    rw [hq₀,show u = U y from rfl,norm_sub_rev,show m y*U y-U y = (m y-1)*U y by ring,norm_mul]
    have hu₂ : ‖U y‖ ≤ 2*‖m y*U y‖ := by rw [← hq₀]; exact hU₀
    exact (mul_le_mul hm hu₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hqd (j : Fin 2) : ‖A j-F j‖ ≤ 4*D*δ*(‖F j‖+‖q y‖) := by
    let e := EuclideanSpace.single j (1:ℝ)
    have he : ‖(e:ℝ²)‖ = 1 := by
      simpa only [e,EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one j
    have hMe : ‖fderiv ℝ m y e‖ ≤ D*δ :=
      ((fderiv ℝ m y).le_opNorm e).trans (by rw [he,mul_one]; exact hm')
    have H' := (recover_multiplier_jet huD hmD hD₁ hm hMe).2
    rw [← hq.fderiv_eq,← hq₀] at H'
    change ‖F j - fderiv ℝ U y e‖ ≤ _ at H'
    rw [normal_direction_derivative (f := ψ B t h) H s y huS j] at H'
    have heq : ‖F j - A j‖ ≤ 4*(D*δ)*(‖F j‖+‖q y‖) := H'
    exact (by simpa only [norm_sub_rev (F j) (A j)] using heq : ‖A j-F j‖ ≤ _).trans_eq (by ring)
  have hW : a ≤ ‖GLSolvability.vortex w y‖ := by rw [hw.toGL.norm_vortex_eq (norm_ne_zero_iff.mp hr₀.ne')]; exact haW _ hr₁
  have hQ : ‖q y‖ ≤ a⁻¹*‖z y‖ := by
    unfold q planarQuotient
    rw [norm_div,norm_mul,Complex.norm_I,one_mul,div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (inv_anti₀ ha hW) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hQ₂ : ‖q y‖^2 ≤ a⁻¹^2*‖z y‖^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) hQ 2).trans_eq (by ring)
  have hD₀ : 0 ≤ 4*D*δ := by positivity
  have hD' : 4*D*δ ≤ 1 := (mul_le_mul_of_nonneg_right hC₁ hδ).trans hsmall
  have hAmp : u.im^2 ≤ 2*(q y).im^2 + C*δ*M := by
    have hdiff : |u.im-(q y).im| ≤ 2*D*δ*‖q y‖ :=
      (by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (u-q y) :
        |u.im-(q y).im| ≤ ‖u-q y‖).trans hqU
    have hU : (u.im-(q y).im)^2 ≤ (2*D*δ)*(a⁻¹^2*‖z y‖^2) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [sq_abs,mul_pow] at h
      have hδ₂ : (2*D*δ)^2 ≤ 2*D*δ := by
        nlinarith only [mul_le_mul_of_nonneg_right (show 2*D*δ ≤ 1 by linarith) (show 0 ≤ 2*D*δ by positivity)]
      exact h.trans (mul_le_mul hδ₂ hQ₂ (sq_nonneg _) (by positivity))
    rw [hM]
    dsimp only [C]
    nlinarith only [hU,sq_nonneg (u.im-2*(q y).im),
      mul_nonneg (mul_nonneg hD hδ) (mul_nonneg (sq_nonneg a⁻¹) (sq_nonneg ‖z y‖)),
      mul_nonneg (mul_nonneg hD hδ) (sq_nonneg ‖z y‖),mul_nonneg hδ (sq_nonneg ‖z y‖)]
  let L := ‖F 0‖+‖F 1‖+‖q y‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLF (j : Fin 2) : ‖F j‖+‖q y‖ ≤ L := by
    fin_cases j
    · change ‖F 0‖+‖q y‖ ≤ L
      dsimp only [L]
      linarith [norm_nonneg (F 1)]
    · change ‖F 1‖+‖q y‖ ≤ L
      dsimp only [L]
      linarith [norm_nonneg (F 0)]
  have hDmax (j : Fin 2) : |tubeDrift B t s y j| ≤ 3 := by
    have H := (abs_sub_abs_le_abs_sub (tubeDrift B t s y j) (angularCoefficient y j)).trans
      (tubeDrift_error H s hy hr.le j)
    linarith only [H,angularCoefficient_bound hr₁ j,hε]
  have hLU : ‖q y‖ ≤ L := by dsimp only [L]; linarith [norm_nonneg (F 0),norm_nonneg (F 1)]
  have hLU' : 2*D*δ*‖q y‖ ≤ 4*D*δ*L := by
    exact mul_le_mul (by nlinarith only [mul_nonneg hD hδ] : 2*D*δ ≤ 4*D*δ) hLU (norm_nonneg _) hD₀
  have hchange := abs_normalPhase_jet (ρ := ρ) (δ := 4*D*δ) (L := L) (norm_nonneg _) hρ hD₀ hD' hL hDmax
    (fun j ↦ (le_add_of_nonneg_right (norm_nonneg (q y))).trans (hLF j))
    hLU (fun j ↦ (hqd j).trans (mul_le_mul_of_nonneg_left (hLF j) hD₀)) (hqU.trans hLU')
  have hL₂ : L^2 ≤ 3*(E+a⁻¹^2*‖z y‖^2) := by
    have hG : E = ‖F 0‖^2+‖F 1‖^2+(q y).im^2 := hEe.symm
    rw [hG]
    dsimp only [L]
    nlinarith only [hQ₂,sq_nonneg (‖F 0‖-‖F 1‖),sq_nonneg (‖F 0‖-‖q y‖),sq_nonneg (‖F 1‖-‖q y‖),sq_nonneg (q y).im]
  refine ⟨hU₀,hAmp,?_⟩
  rw [hM,hEq,show normalPhase ρ (tubeDrift B t s y) A u - normalPhase (w ‖y‖) (angularCoefficient y) F (q y) =
    (normalPhase ρ (tubeDrift B t s y) A u-normalPhase ρ (tubeDrift B t s y) F (q y)) +
      (normalPhase ρ (tubeDrift B t s y) F (q y)-normalPhase (w ‖y‖) (angularCoefficient y) F (q y)) by ring]
  refine ((abs_add_le _ _).trans (add_le_add hchange hcoef)).trans ?_
  have hB := mul_le_mul_of_nonneg_left hL₂ (show 0 ≤ 300*(4*D*δ) by positivity)
  have hN := mul_le_mul_of_nonneg_right hpow (mul_nonneg hD hNorm)
  unfold C
  nlinarith only [hB,hN,mul_nonneg hε₀ (mul_nonneg (mul_nonneg hD (sq_nonneg a⁻¹)) hNorm),
    mul_nonneg hδ (sq_nonneg ‖z y‖),mul_nonneg hD (mul_nonneg hδ (sq_nonneg ‖z y‖))]

end GPFilament.Regional

end
