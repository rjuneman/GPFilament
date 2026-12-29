/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ProjectionsTransport
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalTransition
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.RegionalCoreEnergy
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.LiftEnergyExteriorJets
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.PhaseFormJets
import GPFilament.Linear.ProjectionsRadialPhase

/-! # The reduced axial derivative modulo the radial phase -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Projections
open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem reduced_phase_eq_raw {w K B t} (H : IsStaticBackground w K B t)
    (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < Regional.radius B) :
    Complex.I * GLSolvability.vortex w y * quotient (B.V · t) h (B.point t s y) =
      (GLSolvability.vortex w y / B.v s y t) * (Regional.rotateBack B t s y * h (B.point t s y)) := by
  have hv := Regional.rotateBack_mul_field H s hy
  unfold quotient
  dsimp only
  rw [← hv,div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_inv,Complex.inv_I]
  have hrot : Regional.rotateBack B t s y ≠ 0 := Complex.exp_ne_zero _
  have hi : Complex.I * (-Complex.I) = 1 := by rw [mul_neg,Complex.I_mul_I,neg_neg]
  calc
    _ = (Complex.I * (-Complex.I)) * GLSolvability.vortex w y * h (B.point t s y) *
        (B.V (B.point t s y) t)⁻¹ := by ring
    _ = _ := by
      rw [hi,one_mul]
      have hr := inv_mul_cancel₀ hrot
      calc
        _ = GLSolvability.vortex w y * h (B.point t s y) *
            (B.V (B.point t s y) t)⁻¹ * (Regional.rotateBack B t s y)⁻¹ *
              Regional.rotateBack B t s y := by rw [mul_assoc _ (Regional.rotateBack B t s y)⁻¹,hr,mul_one]
        _ = _ := by ring


theorem reduced_blend {w K B t} (H : IsStaticBackground w K B t)
    (h : ℝ³ → ℂ) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < Regional.radius B) :
    B.reduced t w h s y = ((1 - B.cut ‖y‖ : ℝ) : ℂ) *
      (Regional.rotateBack B t s y * h (B.point t s y)) + (B.cut ‖y‖ : ℂ) *
      (Complex.I * GLSolvability.vortex w y * quotient (B.V · t) h (B.point t s y)) := by
  rw [reduced_phase_eq_raw H h s hy]
  unfold FilamentData.reduced Regional.rotateBack
  ring

/-- The nonradial error coefficient is supported where the raw field enters the reduced field. -/
def reducedRateError (B : FilamentData) (K : ℝ) (y : ℝ²) : ℝ :=
  if ‖y‖ ≤ 2 * B.r₁ then B.ε ^ (7 / 8 : ℝ) + K * B.ε * |Real.log B.ε| else 0

set_option maxHeartbeats 1500000 in
theorem reduced_axial_rate {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∃ D ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → B.ε ≤ 1 → D * B.ε ^ (7 / 8 : ℝ) ≤ 1 / 2 →
      ∀ {h : ℝ³ → ℂ}, ContDiff ℝ ∞ h → ∀ s {y : ℝ²}, y ∈ ball 0 B.R → y ≠ 0 →
      ‖axialSection (frameConnection (B.e₁ · t) (B.e₂ · t) s) (B.reduced t w h) s y +
          Complex.I * (radialPhaseRate B t s ‖y‖ : ℂ) * B.reduced t w h s y‖ ≤
        C * (Real.sqrt (B.ε⁻¹ * Regional.longDensity B t h (s,y)) +
          reducedRateError B K y * ‖B.reduced t w h s y‖) := by
  obtain ⟨D,hD,hD'⟩ := Regional.transition_jets hw K
  let C₀ := 12 * (1 + max K 0) ^ 2
  let C := 2 * C₀ + 8 * max K 0 / w 1
  have hw₁ := hw.pos one_pos
  refine ⟨C,by dsimp only [C,C₀]; positivity,D,hD,?_⟩
  intro P B μ t H hmod he hsmall h hh s y hy hy₀
  let r := ‖y‖
  let α := B.cut r
  let a := frameConnection (B.e₁ · t) (B.e₂ · t) s
  let X (u : ℝ) (z : ℝ²) := B.point t u z
  let P₀ (u : ℝ) (z : ℝ²) := Regional.rotateBack B t u z * h (X u z)
  let q := quotient (B.V · t) h
  let P₁ (u : ℝ) (z : ℝ²) := Complex.I * GLSolvability.vortex w z * q (X u z)
  let z := B.reduced t w h s y
  let J := Regional.jac B t (s,y)
  let L := Regional.longDensity B t h (s,y)
  let V := B.V (X s y) t
  let τ := B.tangent t s
  let v₀ := fderiv ℝ h (X s y) τ
  let v₁ := fderiv ℝ q (X s y) τ
  let W := GLSolvability.vortex w y
  let g := axialSection a (fun u z ↦ B.Θ u z t) s y
  let g₀ := deriv (fun u ↦ B.Θ u 0 t) s
  let γ := radialPhaseRate B t s r
  let ρ := reducedRateError B K y
  have hstat := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hK := Regional.scales hstat |>.1
  have hε := H.scales.2.2.2.1
  have hr₁ := H.scales.2.2.2.2.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hrB := mem_ball_zero_iff.mp hy
  have hlarge : y ∈ ball (0 : ℝ²) (Regional.radius B) := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr (hrB.trans (by linarith))
  have hlarge' := mem_ball_zero_iff.mp hlarge
  have hα := Regional.cut_mem B r
  have hΘb : |g₀| ≤ K := (H.corePhase s 0 (mem_closedBall_self (by linarith))).2
  have ha := H.connection s
  have hW := lift_vortex_norm_le hw y
  have hJp : 0 ≤ J := by
    exact (by positivity : 0 ≤ (1 / (2 * K)) * B.ε⁻¹).trans (Regional.jac_bounds hstat (s,y) hlarge'.le).1
  have hJ : J ≤ (3 / 2 * K) * B.ε⁻¹ :=
    (Regional.jac_bounds hstat (s,y) hlarge'.le).2.trans_eq (by ring)
  have hL : 0 ≤ L := Regional.longDensity_nonneg hstat h (s,y) hlarge'.le
  have hL_eq : L = J * ((1 - α) * ‖v₀‖ ^ 2 + α * (‖V‖ ^ 2 * ‖v₁‖ ^ 2)) := rfl
  have hC : 0 ≤ C := by dsimp only [C,C₀]; positivity
  have hρ : 0 ≤ ρ := by
    unfold ρ reducedRateError
    split <;> positivity
  have hΘy : ContDiffAt ℝ ∞ (fun v ↦ B.Θ s v t) y :=
    tube_slice_contDiffAt ht s isOpen_ball hlarge H.tubeSmooth.1
  have hΘs : ContDiff ℝ ∞ (fun u ↦ B.Θ u y t) := by
    let A (u : ℝ) : (ℝ × ℝ²) × ℝ := ((u,y),t)
    have hA : ContDiff ℝ ∞ A := (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
    exact contDiffOn_univ.mp (H.tubeSmooth.1.comp hA.contDiffOn
      (show MapsTo A univ _ from fun _ _ ↦ ⟨⟨mem_univ _,hlarge⟩,ht⟩))
  have hXs : ContDiff ℝ ∞ (fun u ↦ X u y) := (Regional.point_smooth hstat).comp
    (contDiff_id.prodMk contDiff_const)
  have hXy : ContDiff ℝ ∞ (X s) := (Regional.point_smooth hstat).comp
    (contDiff_const.prodMk contDiff_id)
  have hxexp : Differentiable ℝ Complex.exp :=
    (show Differentiable ℂ Complex.exp from Complex.differentiable_exp).restrictScalars ℝ
  have hrs : DifferentiableAt ℝ (fun u ↦ Regional.rotateBack B t u y) s := by
    let A : ℝ →L[ℝ] ℂ := -Complex.I • Complex.ofRealCLM
    have hc : DifferentiableAt ℝ (fun u ↦ A (B.Θ u y t)) s :=
      A.differentiableAt.comp s (hΘs.differentiable (by simp) s)
    exact (hxexp _).comp s hc
  have hry : DifferentiableAt ℝ (Regional.rotateBack B t s) y := by
    let A : ℝ →L[ℝ] ℂ := -Complex.I • Complex.ofRealCLM
    have hc : DifferentiableAt ℝ (fun u ↦ A (B.Θ s u t)) y :=
      A.differentiableAt.comp y (hΘy.differentiableAt (by simp))
    exact (hxexp _).comp y hc
  have hP₀ : axialSection a P₀ s y = J • (Regional.rotateBack B t s y * v₀) -
      Complex.I * (g : ℂ) * P₀ s y := by
    rw [show P₀ = (fun u v ↦ Regional.rotateBack B t u v * h (X u v)) from rfl,
      axialSection_mul a hrs hry ((hh.comp hXs).differentiable (by simp) s)
        ((hh.comp hXy).differentiable (by simp) y),
      axialSection_pullback H s y (hh.differentiable (by simp) _),
      axialSection_rotateBack H a s hlarge]
    simp only [Complex.real_smul,g,v₀,J,τ,X]
    ring
  have hz : z = ((1 - α : ℝ) : ℂ) * P₀ s y + (α : ℂ) * P₁ s y := reduced_blend hstat h s hlarge'
  have main (v : ℂ) (hv : ‖v‖ ≤ 2 * ((1 - α) * ‖v₀‖ + α * (‖V‖ * ‖v₁‖))) :
      ‖J • v‖ ≤ C₀ * Real.sqrt (B.ε⁻¹ * L) := by
    let b := (1 - α) * ‖v₀‖
    let c := α * (‖V‖ * ‖v₁‖)
    have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr hα.2) (norm_nonneg _)
    have hc : 0 ≤ c := mul_nonneg hα.1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hb' : b ^ 2 ≤ (1 - α) * ‖v₀‖ ^ 2 := by
      rw [show b ^ 2 = (1 - α) ^ 2 * ‖v₀‖ ^ 2 by dsimp [b]; ring]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg (sub_nonneg.mpr hα.2) hα.1]) (sq_nonneg _)
    have hc' : c ^ 2 ≤ α * (‖V‖ ^ 2 * ‖v₁‖ ^ 2) := by
      rw [show c ^ 2 = α ^ 2 * (‖V‖ ^ 2 * ‖v₁‖ ^ 2) by dsimp [c]; ring]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [mul_nonneg hα.1 (sub_nonneg.mpr hα.2)]) (by positivity)
    have hsq : (J * (2 * (b + c))) ^ 2 ≤ 8 * J * L := by
      have hh := mul_le_mul_of_nonneg_left (add_le_add hb' hc') (sq_nonneg J)
      rw [show 8 * J * L = 8 * (J ^ 2 * ((1 - α) * ‖v₀‖ ^ 2 + α * (‖V‖ ^ 2 * ‖v₁‖ ^ 2))) by rw [hL_eq]; ring]
      nlinarith only [hh,mul_nonneg (sq_nonneg J) (sq_nonneg (b - c))]
    have hCB : 8 * ((3 / 2) * K) ≤ C₀ ^ 2 := by
      have hh : 1 + K ≤ (1 + K) ^ 2 := by nlinarith only [hK.le,sq_nonneg K]
      have h₁ : 12 * K ≤ C₀ := by
        simp only [C₀,max_eq_left hK.le]
        linarith only [hh]
      have h₂ : 1 ≤ C₀ := by
        simp only [C₀,max_eq_left hK.le]
        linarith only [hh,hK.le]
      have h₃ : C₀ ≤ C₀ ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_left (zero_le_one.trans h₂) h₂
      exact (le_of_eq (by ring : 8 * (3 / 2 * K) = 12 * K)).trans (h₁.trans h₃)
    rw [norm_smul,Real.norm_of_nonneg hJp]
    refine (mul_le_mul_of_nonneg_left hv hJp).trans ?_
    apply (sq_le_sq₀ (by positivity : 0 ≤ J * (2 * (b + c))) (by positivity : 0 ≤ C₀ * Real.sqrt (B.ε⁻¹ * L))).mp
    rw [mul_pow (C₀) (Real.sqrt (B.ε⁻¹ * L)),Real.sq_sqrt (by positivity)]
    calc
      _ ≤ 8 * J * L := hsq
      _ = J * (8 * L) := by ring
      _ ≤ ((3 / 2 * K) * B.ε⁻¹) * (8 * L) := mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = 8 * (3 / 2 * K) * (B.ε⁻¹ * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCB (by positivity)

  have hγ : γ = (1 - α) * g₀ + α * a := rfl
  have hC₀ : C₀ ≤ C := by
    dsimp only [C]
    linarith only [show 0 ≤ C₀ by positivity, show 0 ≤ 8 * max K 0 / w 1 by positivity]
  have hrerr (hr : r ≤ 2 * B.r₁) : |g - g₀| ≤ C₀ * ρ := by
    have hrK : r ≤ 2 * K := hr.trans (mul_le_mul_of_nonneg_left H.scales.2.2.2.2.2.2.1 (by norm_num))
    have hrho : ρ = B.ε ^ (7 / 8 : ℝ) + K * B.ε * |Real.log B.ε| := ite_eq_left hr
    have hh := axial_phase_rate_core H s hr
    change |g - g₀| ≤ _ at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left hrK (by positivity)).trans ?_)
    rw [hrho]
    have hC₁ : (2 * K) * max 1 K ≤ C₀ := by
      simp only [C₀,max_eq_left hK.le,max_eq_right (gram_background_K H)]
      nlinarith only [sq_nonneg K,hK.le]
    have hρ' : 0 ≤ B.ε ^ (7 / 8 : ℝ) + K * B.ε * |Real.log B.ε| := by positivity
    have hh' : K * B.ε * |Real.log B.ε| + K * B.ε ^ (7 / 8 : ℝ) ≤
        max 1 K * (B.ε ^ (7 / 8 : ℝ) + K * B.ε * |Real.log B.ε|) := by
      rw [mul_add]
      exact (add_comm _ _).le.trans (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity))
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
    exact ((mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ 2 * K)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hC₁ hρ')

  by_cases hr : r < B.r₁
  · have hα₀ : α = 0 := Regional.cut_zero hstat (norm_nonneg _) hr.le
    have hEqY : (B.reduced t w h s) =ᶠ[𝓝 y] P₀ s := by
      filter_upwards [isOpen_ball.mem_nhds hlarge, (isOpen_lt continuous_norm continuous_const).mem_nhds hr]
        with v hv hv'
      rw [reduced_blend hstat h s (mem_ball_zero_iff.mp hv),
        Regional.cut_zero hstat (norm_nonneg _) hv'.le]
      simp [P₀,X]
    have hEqS : (fun u ↦ B.reduced t w h u y) = fun u ↦ P₀ u y := by
      funext u
      rw [reduced_blend hstat h u hlarge',show B.cut ‖y‖ = 0 from hα₀]
      simp [P₀,X]
    have hAx : axialSection a (B.reduced t w h) s y = axialSection a P₀ s y := by
      unfold axialSection angularSection
      rw [hEqY.fderiv_eq,hEqS]
    have hz' : z = P₀ s y := by rw [hz,hα₀]; simp
    have hγ' : γ = g₀ := by rw [hγ,hα₀]; ring
    change ‖axialSection a (B.reduced t w h) s y + Complex.I * (γ : ℂ) * z‖ ≤ _
    rw [hAx,hP₀,← hz',hγ',
      show J • (Regional.rotateBack B t s y * v₀) - Complex.I * (g : ℂ) * z +
        Complex.I * (g₀ : ℂ) * z =
          J • (Regional.rotateBack B t s y * v₀) - Complex.I * ((g - g₀ : ℝ) : ℂ) * z by push_cast; ring]
    have hm : ‖J • (Regional.rotateBack B t s y * v₀)‖ ≤ C₀ * √(B.ε⁻¹ * L) := by
      apply main
      simp only [hα₀,sub_zero,one_mul,zero_mul,add_zero,norm_mul,Regional.norm_rotateBack]
      nlinarith only [norm_nonneg v₀]
    have hn : ‖Complex.I * ((g - g₀ : ℝ) : ℂ) * z‖ ≤ C₀ * ρ * ‖z‖ := by
      simp only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hrerr (by linarith)) (norm_nonneg _)
    change _ ≤ C * (√(B.ε⁻¹ * L) + ρ * ‖z‖)
    exact ((norm_sub_le _ _).trans (add_le_add hm hn)).trans
      ((le_of_eq (by ring : C₀ * √(B.ε⁻¹ * L) + C₀ * ρ * ‖z‖ =
        C₀ * (√(B.ε⁻¹ * L) + ρ * ‖z‖))).trans
        (mul_le_mul_of_nonneg_right hC₀ (by positivity)))
  · have hr' := le_of_not_gt hr
    have hr₀ := zero_lt_one.trans_le (hr₁.trans hr')
    have hmodV := Regional.modulus_bounds hstat hw hmod s hlarge' hr'
    have hVnorm : ‖V‖ = ‖B.v s y t‖ := Regional.norm_V_point hstat s hlarge'
    have hWnorm : ‖W‖ = w r := by simpa only [W,← vortex_eq] using hw.norm_vortex y
    have hV₀ : V ≠ 0 := norm_ne_zero_iff.mp
      ((half_pos (hw.pos hr₀)).trans_le (hmodV.1.trans_eq hVnorm.symm)).ne'
    have hq : DifferentiableAt ℝ q (X s y) := (PhaseForm.smoothAt_quotient (Regional.slice_smooth hstat) hh hV₀).differentiableAt (by simp)
    have hqs : DifferentiableAt ℝ (fun u ↦ q (X u y)) s :=
      DifferentiableAt.comp (f := fun u ↦ X u y) (g := q) s hq (hXs.differentiable (by simp) s)
    have hqy : DifferentiableAt ℝ (fun v ↦ q (X s v)) y :=
      DifferentiableAt.comp (f := X s) (g := q) y hq (hXy.differentiable (by simp) y)
    have hP₁ : axialSection a P₁ s y = J • (Complex.I * W * v₁) - Complex.I * (a : ℂ) * P₁ s y := by
      let F (z : ℝ²) := Complex.I * GLSolvability.vortex w z
      have hF : DifferentiableAt ℝ F y := (contDiff_const.mul hw.toGL.contDiff_vortex).differentiable (by simp) y
      have hFx : axialSection a (fun _ z ↦ F z) s y = -Complex.I * (a : ℂ) * F y := by
        unfold axialSection angularSection F
        rw [deriv_const, ((hw.toGL.contDiff_vortex.differentiable (by simp) y).hasFDerivAt.const_mul Complex.I).fderiv]
        simp [smul_eq_mul,Complex.real_smul,vortex_angular_deriv hw hy₀]
        ring
      have hqAx : axialSection a (fun u v ↦ q (X u v)) s y = J • v₁ :=
        axialSection_pullback H s y hq
      rw [show P₁ = (fun u v ↦ F v * q (X u v)) from rfl,
        axialSection_mul a (differentiableAt_const (F y)) hF hqs hqy,hFx,hqAx]
      simp only [F,W,J,v₁,τ,X,Complex.real_smul]
      ring
    have hFW : DifferentiableAt ℝ (fun z : ℝ² ↦ Complex.I * GLSolvability.vortex w z) y :=
      (contDiff_const.mul hw.toGL.contDiff_vortex).differentiable (by simp) y
    let C₁ (u : ℝ) (v : ℝ²) := ((1 - B.cut ‖v‖ : ℝ) : ℂ)
    let C₂ (u : ℝ) (v : ℝ²) := (B.cut ‖v‖ : ℂ)
    have hC₁ : DifferentiableAt ℝ (C₁ s) y :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (Regional.cut_norm_smooth B))).differentiable (by simp) y
    have hC₂ : DifferentiableAt ℝ (C₂ s) y :=
      (Complex.ofRealCLM.contDiff.comp (Regional.cut_norm_smooth B)).differentiable (by simp) y
    have hC₁r : DifferentiableAt ℝ (fun r : ℝ ↦ ((1 - B.cut r : ℝ) : ℂ)) r :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (Regional.cut_smooth B))).differentiable (by simp) r
    have hC₂r : DifferentiableAt ℝ (fun r : ℝ ↦ (B.cut r : ℂ)) r :=
      (Complex.ofRealCLM.contDiff.comp (Regional.cut_smooth B)).differentiable (by simp) r
    have hA₁ : axialSection a C₁ s y = 0 := axialSection_radial a hy₀ hC₁r
    have hA₂ : axialSection a C₂ s y = 0 := axialSection_radial a hy₀ hC₂r
    have hEqY : B.reduced t w h s =ᶠ[𝓝 y] fun v ↦ C₁ s v * P₀ s v + C₂ s v * P₁ s v := by
      filter_upwards [isOpen_ball.mem_nhds hlarge] with v hv
      exact reduced_blend hstat h s (mem_ball_zero_iff.mp hv)
    have hEqS : (fun u ↦ B.reduced t w h u y) = fun u ↦ C₁ u y * P₀ u y + C₂ u y * P₁ u y :=
      funext fun u ↦ reduced_blend hstat h u hlarge'
    have hAx : axialSection a (B.reduced t w h) s y =
        C₁ s y * axialSection a P₀ s y + C₂ s y * axialSection a P₁ s y := by
      have h₀s : DifferentiableAt ℝ (fun u ↦ P₀ u y) s := hrs.mul ((hh.comp hXs).differentiable (by simp) s)
      have h₀y : DifferentiableAt ℝ (P₀ s) y := hry.mul ((hh.comp hXy).differentiable (by simp) y)
      have h₁s : DifferentiableAt ℝ (fun u ↦ P₁ u y) s := by
        exact (differentiableAt_const _).mul hqs
      have h₁y : DifferentiableAt ℝ (P₁ s) y :=
        hFW.mul hqy
      calc
        _ = axialSection a (fun u v ↦ C₁ u v * P₀ u v + C₂ u v * P₁ u v) s y := by
          unfold axialSection angularSection
          rw [hEqY.fderiv_eq,hEqS]
        _ = _ := by
          rw [axialSection_add a ((differentiableAt_const _).mul h₀s) (hC₁.mul h₀y)
            ((differentiableAt_const _).mul h₁s) (hC₂.mul h₁y),
            axialSection_mul a (differentiableAt_const _) hC₁ h₀s h₀y,
            axialSection_mul a (differentiableAt_const _) hC₂ h₁s h₁y,hA₁,hA₂,zero_mul,zero_mul,zero_add,zero_add]
    let E₁ := ((1 - α : ℝ) : ℂ) * (Regional.rotateBack B t s y * v₀) +
      (α : ℂ) * (Complex.I * W * v₁)
    let E₂ := ((1 - α : ℝ) : ℂ) * ((g - g₀ : ℝ) : ℂ) * P₀ s y +
      (((1 - α) * α * (g₀ - a) : ℝ) : ℂ) * (P₀ s y - P₁ s y)
    have hE₁ : ‖J • E₁‖ ≤ C₀ * Real.sqrt (B.ε⁻¹ * L) := by
      apply main
      unfold E₁
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul,Complex.norm_real,Regional.norm_rotateBack,one_mul,Complex.norm_I]
      rw [Real.norm_of_nonneg (show 0 ≤ α from hα.1),Real.norm_of_nonneg (show 0 ≤ 1 - α from sub_nonneg.mpr hα.2)]
      have hwv : ‖W‖ ≤ 2 * ‖V‖ := by rw [hWnorm,hVnorm]; linarith [hmodV.1]
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwv hα.1)
        (norm_nonneg v₁),mul_nonneg (sub_nonneg.mpr hα.2) (norm_nonneg v₀)]
    have heq : axialSection a (B.reduced t w h) s y + Complex.I * (γ : ℂ) * z = J • E₁ - Complex.I * E₂ := by
      rw [hAx,hP₀,hP₁,hz,hγ]
      unfold C₁ C₂ E₁ E₂ α r
      push_cast
      simp only [Complex.real_smul]
      ring
    have hE₂ : ‖Complex.I * E₂‖ ≤ C * ρ * ‖z‖ := by
      rw [norm_mul,Complex.norm_I,one_mul]
      by_cases hcore : r ≤ 2 * B.r₁
      · have hM := (hD' hstat hmod
          (Real.rpow_le_one hε.le he (by norm_num)) s hr' hcore).1.trans hsmall
        have hnormP : ‖P₀ s y‖ ≤ 2 * ‖z‖ := by
          have hnormM := norm_sub_norm_le (1 : ℂ) (Regional.coreMultiplier B t w s y)
          rw [norm_one,norm_sub_rev] at hnormM
          have hzM : z = Regional.coreMultiplier B t w s y * P₀ s y :=
            Regional.reduced_eq_mul w h s y
          have hlow : 1 / 2 ≤ ‖Regional.coreMultiplier B t w s y‖ :=
            by linarith only [hnormM,hM]
          calc
            ‖P₀ s y‖ = 2 * ((1/2 : ℝ) * ‖P₀ s y‖) := by ring
            _ ≤ 2 * (‖Regional.coreMultiplier B t w s y‖ * ‖P₀ s y‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlow (norm_nonneg _))
                (by norm_num)
            _ = 2 * ‖z‖ := congrArg (fun x : ℝ ↦ 2 * x)
              ((congrArg (fun x : ℂ ↦ ‖x‖) hzM).trans (norm_mul _ _)).symm
        have hpqp : ‖P₀ s y - P₁ s y‖ ≤ (4 / w 1) * ρ * ‖z‖ := by
          have hv : B.v s y t ≠ 0 := norm_ne_zero_iff.mp ((half_pos (hw.pos hr₀)).trans_le hmodV.1).ne'
          have hx : P₁ s y = (W / B.v s y t) * P₀ s y := reduced_phase_eq_raw hstat h s hlarge'
          rw [hx,← one_sub_mul,norm_mul,show 1 - W / B.v s y t = (B.v s y t - W) / B.v s y t by field_simp,
            norm_div]
          have hwlow : w 1 ≤ ‖W‖ := lift_vortex_lower hw (hr₁.trans hr')
          rw [hWnorm] at hwlow
          have hvlow : w 1 / 2 ≤ ‖B.v s y t‖ :=
            (div_le_div_of_nonneg_right hwlow (by norm_num)).trans hmodV.1
          have hδ := (H.core s y (mem_closedBall_zero_iff.mpr hcore)).1
          have hδ' : B.ε ^ (7 / 8 : ℝ) ≤ ρ := by
            unfold ρ reducedRateError
            rw [ite_eq_left hcore]
            exact le_add_of_nonneg_right (by positivity)
          exact (mul_le_mul ((div_le_div_of_nonneg_right (hδ.trans hδ') (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left hρ (by positivity) hvlow)) hnormP (norm_nonneg _) (by positivity)).trans_eq (by ring)
        unfold E₂
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        rw [abs_of_nonneg (show 0 ≤ 1 - α from sub_nonneg.mpr hα.2),
          abs_of_nonneg (show 0 ≤ α from hα.1)]
        have hγ₁ : |g₀ - a| ≤ 2 * K := (abs_sub _ _).trans (by linarith [hΘb,ha])
        have hA : |g - g₀| * ‖P₀ s y‖ ≤ (2 * C₀) * (ρ * ‖z‖) :=
          (mul_le_mul (hrerr hcore) hnormP (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hB : |g₀ - a| * ‖P₀ s y - P₁ s y‖ ≤ (8 * K / w 1) * (ρ * ‖z‖) :=
          (mul_le_mul hγ₁ hpqp (norm_nonneg _) (by positivity)).trans_eq (by ring)
        have hp : (1 - α) * α ≤ 1 := (mul_le_of_le_one_left hα.1 (by linarith [hα.1])).trans hα.2
        calc
          _ ≤ |g - g₀| * ‖P₀ s y‖ + |g₀ - a| * ‖P₀ s y - P₁ s y‖ := by
            rw [mul_assoc (1 - α),mul_assoc ((1 - α) * α)]
            exact add_le_add (mul_le_of_le_one_left (by positivity) (by linarith [hα.1]))
              (mul_le_of_le_one_left (by positivity) hp)
          _ ≤ (2 * C₀) * (ρ * ‖z‖) + (8 * K / w 1) * (ρ * ‖z‖) := add_le_add hA hB
          _ = C * ρ * ‖z‖ := by dsimp only [C]; rw [max_eq_left hK.le]; ring
      · have hα' : α = 1 := Regional.cut_one hstat (le_of_not_ge hcore)
        unfold E₂
        rw [hα']
        simp only [sub_self,Complex.ofReal_zero,zero_mul,add_zero,norm_zero]
        positivity
    change ‖axialSection a (B.reduced t w h) s y + Complex.I * (γ : ℂ) * z‖ ≤
      C * (√(B.ε⁻¹ * L) + ρ * ‖z‖)
    rw [heq]
    calc
      _ ≤ C₀ * √(B.ε⁻¹ * L) + C * ρ * ‖z‖ := (norm_sub_le _ _).trans (add_le_add hE₁ hE₂)
      _ ≤ _ := by
        rw [mul_add, ← mul_assoc C ρ ‖z‖]
        exact add_le_add (mul_le_mul_of_nonneg_right hC₀ (Real.sqrt_nonneg _)) le_rfl


end GPFilament.Projections

end
