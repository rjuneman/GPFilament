/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticMaterial
public import GPFilament.Linear.PhaseFormData
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.LiftEnergyVortex
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalLongitudinal

/-! # The tangential drift across the core and its transition -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The drift after the Cartesian and quotient longitudinal squares have been subtracted. -/
def blendedDrift (B : FilamentData) (t s : ℝ) (y : ℝ²) : ℝ :=
  let x := B.point t s y
  let v := B.tangent t s
  2 * B.cut ‖y‖ * phaseSlope (B.V · t) x v - B.c * ⟪B.Y x t,v⟫_ℝ

theorem core_cut_phaseSlope_le {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      B.ε ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → ∀ s y,
      B.r₁ ≤ ‖y‖ → ‖y‖ ≤ 2 * B.r₁ →
      |phaseSlope (B.V · t) (B.point t s y) (B.tangent t s)| ≤ C * B.ε := by
  obtain ⟨G,hG,hGw⟩ := lift_vortex_fderiv_le hw
  obtain ⟨m,hm,hV⟩ := Regional.lower_V_off_core hw
  let C := (2 * K * (3 * K + K * (2 * K) * (G + 3))) / m
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro P B μ t H hε₁ hmod s y hr hy
  let Q : Set (ℝ × ℝ²) := univ ×ˢ ball 0 (Regional.radius B)
  let x := B.point t s y
  let v := B.tangent t s
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he := H.scales.2.2.2.1
  have hcores := H.core s y (mem_closedBall_zero_iff.mpr hy)
  have hΘs := H.corePhase s y (mem_closedBall_zero_iff.mpr hy)
  have hCoreR : 2 * B.r₁ < B.R := by
    linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hR : 0 < B.R := LiftGeometry.radius_pos H.toIsMovingTube
  have hyR : ‖y‖ < B.R := hy.trans_lt hCoreR
  have hyS : ‖y‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
  have hdist : B.r₁ ≤ B.dist t x := by rw [Regional.dist_point Hs _ hyS]; exact hr
  have hv : ‖B.v s y t‖ ≤ 2 := by
    have hW : ‖GLSolvability.vortex w y‖ ≤ 1 := by rw [← vortex_eq,hw.norm_vortex]; exact (hw.lt_one (by linarith [H.scales.2.2.2.2.2.1])).le
    have hsmall : B.ε ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one he.le hε₁ (by norm_num)
    exact (norm_le_norm_sub_add _ _).trans (by linarith [hcores.1])
  have hsmall : B.ε ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one he.le hε₁ (by norm_num)
  have hf : ContDiff ℝ ∞ (B.V · t) := Regional.slice_smooth Hs
  have hfield_s : (fun u ↦ B.V (B.point t u y) t) =
      fun u ↦ Complex.exp (Complex.I * B.Θ u y t) * B.v u y t :=
    funext fun u ↦ H.field u y (mem_ball_zero_iff.mpr hyS)
  have hfield_y : (fun z ↦ B.V (B.point t s z) t) =ᶠ[𝓝 y]
      fun z ↦ Complex.exp (Complex.I * B.Θ s z t) * B.v s z t := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyS)] with z hz
    exact H.field s z hz
  have hD (g : ℝ → ℝ² → ℂ) (hc : ContDiffOn ℝ ∞ (uncurry g) Q) :
      DifferentiableAt ℝ (fun u ↦ g u y) s ∧ DifferentiableAt ℝ (g s) y := by
    refine ⟨?_,?_⟩
    · have hmap : MapsTo (fun u : ℝ ↦ (u,y)) univ Q :=
        fun u hu ↦ ⟨hu,mem_ball_zero_iff.mpr hyS⟩
      exact (contDiffOn_univ.mp (hc.comp (contDiff_id.prodMk contDiff_const).contDiffOn hmap)).differentiable (by simp) s
    · have hmap : MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) (ball 0 (Regional.radius B)) Q :=
        fun z hz ↦ ⟨mem_univ _,hz⟩
      exact ((hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn hmap).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyS))).differentiableAt (by simp)
  have hΘc : ContDiffOn ℝ ∞ (uncurry (fun u z ↦ (B.Θ u z t : ℂ))) Q :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn Hs.smooth.1
  have hΘD := hD _ hΘc
  have hvD := hD (fun u z ↦ B.v u z t) Hs.smooth.2
  have hphase_s : HasDerivAt (fun u ↦ Complex.exp (Complex.I * B.Θ u y t))
      (Complex.exp (Complex.I * B.Θ s y t) * (Complex.I * deriv (fun u ↦ (B.Θ u y t : ℂ)) s)) s :=
    (hΘD.1.hasDerivAt.const_mul Complex.I).cexp
  have hphase_y := (hΘD.2.hasFDerivAt.const_mul Complex.I).cexp
  have hnormExp : ‖Complex.exp (Complex.I * B.Θ s y t)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  have hΘs' : ‖deriv (fun u ↦ (B.Θ u y t : ℂ)) s‖ ≤ K := by
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      ((Hs.smooth.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (show MapsTo (fun u : ℝ ↦ (u,y)) univ Q from fun u hu ↦ ⟨hu,mem_ball_zero_iff.mpr hyS⟩)
        |> contDiffOn_univ.mp).differentiable (by simp) s).hasDerivAt).deriv
    change deriv (fun u ↦ (B.Θ u y t : ℂ)) s = _ at hd
    rw [hd,Complex.ofRealCLM_apply,Complex.norm_real]
    exact hΘs.2
  have hS : ‖deriv (fun u ↦ B.V (B.point t u y) t) s‖ ≤ 3 * K := by
    have H : deriv (fun u ↦ Complex.exp (Complex.I * B.Θ u y t) * B.v u y t) s = _ :=
      (hphase_s.mul hvD.1.hasDerivAt).deriv
    rw [hfield_s,H]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,hnormExp,Complex.norm_I,one_mul]
    exact (add_le_add (mul_le_mul hΘs' hv (norm_nonneg _) hK.le) hcores.2.2).trans_eq (by ring)
  have hΘy' : ‖fderiv ℝ (fun z ↦ (B.Θ s z t : ℂ)) y‖ ≤ 1 := by
    have hΘ : DifferentiableAt ℝ (fun z ↦ B.Θ s z t) y :=
      ((Hs.smooth.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (show MapsTo (Prod.mk s : ℝ² → ℝ × ℝ²) (ball 0 (Regional.radius B)) Q from
          fun z hz ↦ ⟨mem_univ _,hz⟩)).contDiffAt
          (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hyS))).differentiableAt (by simp)
    change ‖fderiv ℝ (Complex.ofRealCLM ∘ fun z ↦ B.Θ s z t) y‖ ≤ 1
    rw [fderiv_comp y Complex.ofRealCLM.differentiableAt hΘ,ContinuousLinearMap.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    change ‖((fderiv ℝ (fun z ↦ B.Θ s z t) y) z : ℂ)‖ ≤ 1 * ‖z‖
    rw [Complex.norm_real]
    exact ((fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right (hΘs.1.trans hsmall) (norm_nonneg _))
  have hvY : ‖fderiv ℝ (fun z ↦ B.v s z t) y‖ ≤ G + 1 := by
    have heq : fderiv ℝ (fun z ↦ B.v s z t - GLSolvability.vortex w z) y =
        fderiv ℝ (fun z ↦ B.v s z t) y - fderiv ℝ (GLSolvability.vortex w) y :=
      fderiv_fun_sub hvD.2 (hw.toGL.contDiff_vortex.differentiable (by simp) y)
    rw [heq] at hcores
    have hW := (hGw y).trans (mul_le_of_le_one_right hG
      ((inv_le_one₀ (zero_lt_one.trans_le (le_max_left (1 : ℝ) ‖y‖))).2 (le_max_left _ _)))
    exact (norm_le_norm_sub_add _ _).trans (by linarith [hcores.2.1])
  have hY : ‖fderiv ℝ (fun z ↦ B.V (B.point t s z) t) y‖ ≤ G + 3 := by
    have H : fderiv ℝ (fun z ↦ Complex.exp (Complex.I * B.Θ s z t) * B.v s z t) y = _ :=
      (hphase_y.mul hvD.2.hasFDerivAt).fderiv
    rw [hfield_y.fderiv_eq,H]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
    have hA := (fderiv ℝ (fun z ↦ (B.Θ s z t : ℂ)) y).le_opNorm z
    have hB := (fderiv ℝ (fun z ↦ B.v s z t) y).le_opNorm z
    have ht₁ := hA.trans (mul_le_mul_of_nonneg_right hΘy' (norm_nonneg z))
    have ht₂ := hB.trans (mul_le_mul_of_nonneg_right hvY (norm_nonneg z))
    simp only [FunLike.coe_add,Pi.add_apply,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,hnormExp,Complex.norm_I,one_mul]
    exact (add_le_add ht₂ (mul_le_mul hv (ht₁.trans_eq (one_mul _))
      (norm_nonneg _) (by norm_num))).trans_eq (by ring)
  have hTL := lift_tangent_le H s hyR.le (hf.differentiable (by simp) x) hS hY
  have htang : ‖fderiv ℝ (B.V · t) x v‖ ≤ 2 * K * (3 * K + K * (2 * K) * (G + 3)) * B.ε := by
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hy.trans (mul_le_mul_of_nonneg_left H.scales.2.2.2.2.2.2.1 (by norm_num)))
        (show 0 ≤ K * (G + 3) by positivity)) (show 0 ≤ 2 * K * B.ε by positivity)
    exact hTL.trans (by nlinarith only [h])
  have hlow := hV Hs hmod x hdist
  have hV₀ := hm.trans_le hlow
  unfold phaseSlope
  rw [abs_div,abs_of_nonneg (sq_nonneg ‖B.V x t‖)]
  have heq : ‖B.V x t‖ * ‖fderiv ℝ (B.V · t) x v‖ / ‖B.V x t‖ ^ 2 =
      ‖fderiv ℝ (B.V · t) x v‖ / ‖B.V x t‖ := by field_simp [hV₀.ne']
  change |⟪Complex.I * B.V x t,fderiv ℝ (B.V · t) x v⟫_ℝ| / ‖B.V x t‖ ^ 2 ≤ _
  calc
    _ ≤ ‖B.V x t‖ * ‖fderiv ℝ (B.V · t) x v‖ / ‖B.V x t‖ ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      simpa only [norm_mul,Complex.norm_I,one_mul] using
        abs_real_inner_le_norm (Complex.I * B.V x t) (fderiv ℝ (B.V · t) x v)
    _ = _ := heq
    _ ≤ (2 * K * (3 * K + K * (2 * K) * (G + 3)) * B.ε) / m :=
      (div_le_div_of_nonneg_left (norm_nonneg _) hm hlow).trans (div_le_div_of_nonneg_right htang hm.le)
    _ = C * B.ε := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) he.le

theorem blendedDrift_bounds {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) :
    ∃ C ≥ 0, ∀ {P B μ t}, IsLiftBackground w K P B μ t →
      B.ε ≤ 1 → B.c ≤ B.ε → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      (∀ s y, ‖y‖ ≤ 2 * B.r₁ → |blendedDrift B t s y| ≤ C * B.ε) ∧
        ∀ s y, 2 * B.r₁ ≤ ‖y‖ → ‖y‖ < B.R →
          |blendedDrift B t s y| ≤ K * (B.ε + B.c * ‖y‖) := by
  obtain ⟨A,hA,hp⟩ := core_cut_phaseSlope_le hw K
  let C := 4 * A + max K 0 + 7 * (max K 0) ^ 2
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro P B μ t H hε₁ hcε hmod
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he := H.scales.2.2.2.1
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hr₁ := H.scales.2.2.2.2.2.1
  have hrK := H.scales.2.2.2.2.2.2.1
  have hR : 2 * B.r₁ < B.R := by
    linarith [H.scales.2.2.2.2.2.2.2.1]
  constructor
  · intro s y hy
    let y₀ : ℝ² := B.r₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hy₀ : ‖y₀‖ = B.r₁ := by
      unfold y₀
      rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans hr₁)]
      simp [EuclideanSpace.single,PiLp.norm_single]
    have hy₀R : ‖y₀‖ < B.R := by rw [hy₀]; linarith
    have hy₀Core : ‖y₀‖ ≤ 2 * B.r₁ := by linarith
    have hpos : B.r₁ ≤ ‖y₀‖ := hy₀.ge
    let T := B.tangent t s
    let U (z : ℝ²) := B.Y (B.point t s z) t
    let Y (z : ℝ²) := B.c * ⟪U z,T⟫_ℝ
    let g (z : ℝ²) := phaseSlope (B.V · t) (B.point t s z) T
    have haxis : |Y y₀| ≤ (2 * A + K + K ^ 2) * B.ε := by
      have h := H.alongDrift s y₀ hpos hy₀R
      change |2 * g y₀ - Y y₀| ≤ K * (B.ε + B.c * ‖y₀‖) at h
      rw [hy₀] at h
      have hh := hp H hε₁ hmod s y₀ hpos hy₀Core
      change |g y₀| ≤ A * B.ε at hh
      calc
        |Y y₀| = |2 * g y₀ - (2 * g y₀ - Y y₀)| := by ring_nf
        _ ≤ |2 * g y₀| + |2 * g y₀ - Y y₀| := abs_sub _ _
        _ ≤ (2 * A + K + K ^ 2) * B.ε := by
          rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hp' := mul_le_mul hcε hrK (zero_le_one.trans hr₁) he.le
          nlinarith only [hh,h,mul_le_mul_of_nonneg_left hp' hK.le]
    have hdev : |Y y - Y y₀| ≤ 6 * K ^ 2 * B.ε := by
      have h := material_velocity_difference H s (mem_ball_zero_iff.mpr (hy.trans_lt hR))
        (mem_ball_zero_iff.mpr hy₀R)
      have hd : ‖y - y₀‖ ≤ 3 * K := by
        have hh := norm_sub_le y y₀
        linarith only [hh,hy,hy₀,hrK]
      have hT : ‖T‖ = 1 := H.tube.framed.norm_tangent _
      unfold Y
      rw [← mul_sub,← inner_sub_left,abs_mul,abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (U y - U y₀) T) hc).trans ?_
      rw [hT,mul_one]
      have hh := h.trans (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * K))
      exact (mul_le_mul hcε hh (norm_nonneg _) he.le).trans_eq (by ring)
    have hY : |Y y| ≤ (2 * A + K + 7 * K ^ 2) * B.ε := by
      calc
        _ = |(Y y - Y y₀) + Y y₀| := by ring_nf
        _ ≤ |Y y - Y y₀| + |Y y₀| := abs_add_le _ _
        _ ≤ _ := (add_le_add hdev haxis).trans_eq (by ring)
    have hcut : |2 * B.cut ‖y‖ * g y| ≤ 2 * A * B.ε := by
      by_cases hyr : B.r₁ ≤ ‖y‖
      · have hb := hp H hε₁ hmod s y hyr hy
        change |g y| ≤ A * B.ε at hb
        rw [abs_mul,abs_of_nonneg (mul_nonneg two_pos.le (Regional.cut_mem B ‖y‖).1)]
        exact (mul_le_mul (mul_le_of_le_one_right two_pos.le (Regional.cut_mem B ‖y‖).2)
          hb (abs_nonneg _) two_pos.le).trans_eq (by ring)
      · rw [Regional.cut_zero Hs (norm_nonneg _) (le_of_not_ge hyr),mul_zero,zero_mul,abs_zero]
        positivity
    change |2 * B.cut ‖y‖ * g y - Y y| ≤ C * B.ε
    refine (abs_sub _ _).trans ((add_le_add hcut hY).trans_eq ?_)
    unfold C
    rw [max_eq_left hK.le]
    ring
  · intro s y hr hy
    unfold blendedDrift
    rw [Regional.cut_one Hs hr,mul_one]
    exact H.alongDrift s y (by linarith) hy

end GPFilament.LiftStatic

end
