/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Lift
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.LiftEnergyRadial
import GPFilament.Linear.LiftEnergyPointwise
import GPFilament.Linear.ExteriorIntegral

/-! # The mass and exterior support of translation lifts -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function Metric
open scoped Topology ContDiff

namespace GPFilament

open Exterior

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The quotient of a lift by the background vanishes locally on the exterior. -/
theorem lift_quotient_eventually_zero {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²}
    (ha : Periodic a B.L) {x : ℝ³} (hx : B.R ≤ B.dist t x) :
    quotient (B.V · t) (B.lift t a) =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hR := LiftGeometry.radius_pos H
  have hdist : Continuous (B.dist t) := Metric.continuous_infDist_pt _
  have hn : ∀ᶠ z in 𝓝 x, 15 / 64 * B.R < B.dist t z :=
    hdist.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hn] with z hz
  simp [quotient, ((lift_tube H ht ha).2 z hz.le).2]

/-- The exterior term in the transverse energy vanishes for a lift. -/
theorem lift_transverseEnergy_eq_disc {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²}
    (ha : Periodic a B.L) (w : ℝ → ℝ) :
    B.transverseEnergy t w (B.lift t a) =
      B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, splitEnergy w B.R (B.reduced t w (B.lift t a) s) := by
  unfold FilamentData.transverseEnergy
  have hE : MeasurableSet {x | B.R ≤ B.dist t x} :=
    measurableSet_le measurable_const (Metric.continuous_infDist_pt _).measurable
  apply Eq.trans _ (add_zero _)
  congr 1
  calc
    _ = ∫ _ in {x : ℝ³ | B.R ≤ B.dist t x}, (0 : ℝ) := by
      apply setIntegral_congr_fun hE
      intro x hx
      have he := lift_quotient_eventually_zero H ht ha hx
      dsimp only
      rw [he.eq_of_nhds, he.fderiv_eq]
      simp
    _ = 0 := integral_zero _ _

/-- The squared mass of a lift as a weighted normal-disc integral. -/
theorem lift_mass_eq_disc {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²}
    (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    (∫ x, ‖B.lift t a x‖ ^ 2) =
      B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R,
        B.area t s y * ‖∑ j, (a s j : ℂ) * B.translation t j s y‖ ^ 2 := by
  let f (x : ℝ³) := ‖B.lift t a x‖ ^ 2
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hS := (lift_smooth H ha' (fun _ _ ↦ hp)).2.1.1
  have hcont : Continuous f :=
    (hS.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun x ↦ ⟨mem_univ x, ht⟩)).norm.pow 2
  have hρ := LiftGeometry.large_tube H ht
  have hR := LiftGeometry.radius_pos H
  have hLift := lift_tube H ht hp
  have hzero (x : ℝ³) (hx : x ∉ {x | Exterior.axisDist (B.curve t) x < B.R}) : f x = 0 := by
    have hx' : B.R ≤ B.dist t x := le_of_not_gt hx
    simp [f, (hLift.2 x (by linarith)).2]
  let jac := tubeJacobian (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t)
  have hi : IntegrableOn (fun p ↦ jac p * f (B.point t p.1 p.2)) (Ico 0 B.L ×ˢ ball 0 B.R) :=
    (((tubeJacobian_continuous hρ.framed).mul
      (hcont.comp (tubePoint_smooth hρ.framed).continuous)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Ico_subset_Icc_self ball_subset_closedBall)
  calc
    _ = ∫ x in {x | Exterior.axisDist (B.curve t) x < B.R}, f x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ = ∫ s in Ico 0 B.L, ∫ y in ball 0 B.R, jac (s,y) * f (B.point t s y) :=
      Exterior.integral_tube_nested hρ hR (by linarith) hi
    _ = _ := by
      rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le H.positive.1.le,
        ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_ball
      intro y hy
      have hj : jac (s,y) = B.ε⁻¹ * B.area t s y := by
        unfold jac tubeJacobian FilamentData.area
        ring
      dsimp only
      rw [hj, mul_assoc]
      simp only [f, (hLift.1 s y hy).2]

/-- The area density in a controlled tube is bounded by the parameter speed. -/
theorem lift_area_bounds {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ B.R) :
    speed B.γ t / 2 ≤ B.area t s y ∧ B.area t s y ≤ 3 / 2 * speed B.γ t := by
  have hR := LiftGeometry.radius_pos H
  have h := Exterior.tubeFactor_bounds (LiftGeometry.large_tube H ht) s
    (hy.trans (by linarith : B.R ≤ 2 * B.R))
  have hs : 0 ≤ speed B.γ t := norm_nonneg _
  exact ⟨by simpa [FilamentData.area, div_eq_mul_inv, mul_comm, one_div] using
      mul_le_mul_of_nonneg_left h.1 hs,
    by simpa [FilamentData.area, mul_comm] using mul_le_mul_of_nonneg_left h.2 hs⟩

/-- A common translation envelope bounds the square of a lift at each point of the tube. -/
theorem lift_norm_sq_le_of_translation_le {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²}
    (ha : Periodic a B.L) (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R)
    {M : ℝ} (h : ∀ j, ‖B.translation t j s y‖ ≤ M) :
    ‖B.lift t a (B.point t s y)‖ ^ 2 ≤ 4 * ‖a s‖ ^ 2 * M ^ 2 := by
  rw [((lift_tube H ht ha).1 s y hy).2, Fin.sum_univ_two]
  have hb (j : Fin 2) : ‖(a s j : ℂ) * B.translation t j s y‖ ≤ ‖a s‖ * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (h j) (norm_nonneg _) (norm_nonneg _)
  have hn := (norm_add_le _ _).trans (add_le_add (hb 0) (hb 1))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  convert hsq using 1; ring

set_option maxHeartbeats 850000 in
/-- A uniform inverse-radius bound on the translations gives the logarithmic mass bound. -/
theorem lift_mass_le_of_translation_le {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) {a : ℝ → ℝ²}
    (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) (hR : 1 ≤ B.R)
    {M : ℝ} (h : ∀ s j, ∀ y ∈ ball (0 : ℝ²) B.R,
      ‖B.translation t j s y‖ ≤ M * (max 1 ‖y‖)⁻¹) :
    (∫ x, ‖B.lift t a x‖ ^ 2) ≤
      (6 * speed B.γ t * M ^ 2 * (2 * Real.pi * (1 / 2 + Real.log B.R))) * B.coeffSq a := by
  let f (s : ℝ) (y : ℝ²) :=
    B.area t s y * ‖∑ j, (a s j : ℂ) * B.translation t j s y‖ ^ 2
  let c := 6 * speed B.γ t * M ^ 2
  have hw : Continuous (fun y : ℝ² ↦ (max 1 ‖y‖)⁻¹ ^ 2) :=
    ((continuous_const.max continuous_norm).inv₀ (fun y ↦
      (zero_lt_one.trans_le (le_max_left 1 ‖y‖)).ne')).pow 2
  have hs : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦ f p.1.1 p.2)
      ((univ ×ˢ Icc 0 B.T) ×ˢ closedBall 0 B.R) := by
    let A (p : (ℝ × ℝ) × ℝ²) := ((p.1.1,p.2),t)
    have hA : ContDiff ℝ ∞ A := (contDiff_fst.fst.prodMk contDiff_snd).prodMk contDiff_const
    have hm : MapsTo A ((univ ×ˢ Icc 0 B.T) ×ˢ closedBall 0 B.R) (univ ×ˢ Icc 0 B.T) :=
      fun _ _ ↦ ⟨mem_univ _, ht⟩
    have harea := (LiftGeometry.area_smooth H).comp hA.contDiffOn hm
    have htr (j : Fin 2) := (LiftGeometry.translation_smooth H j).comp hA.contDiffOn hm
    have hcoef (j : Fin 2) : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ² ↦ (a p.1.1 j : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp
        ((EuclideanSpace.proj j).contDiff.comp (ha.comp contDiff_fst.fst))
    unfold f
    simp only [Fin.sum_univ_two]
    exact harea.mul ((contDiff_norm_sq ℝ).comp_contDiffOn
      (((hcoef 0).contDiffOn.mul (htr 0)).add ((hcoef 1).contDiffOn.mul (htr 1))))
  have hdisc (s : ℝ) : ∫ y in ball 0 B.R, f s y ≤
      c * (2 * Real.pi * (1 / 2 + Real.log B.R)) * ‖a s‖ ^ 2 := by
    let E (y : ℝ²) : (ℝ × ℝ) × ℝ² := ((s,t),y)
    have hE : Continuous E := continuous_const.prodMk continuous_id
    have hm : MapsTo E (closedBall 0 B.R) ((univ ×ˢ Icc 0 B.T) ×ˢ closedBall 0 B.R) :=
      fun y hy ↦ ⟨⟨mem_univ s,ht⟩,hy⟩
    have hf : ContinuousOn (f s) (closedBall 0 B.R) := by
      change ContinuousOn ((fun p : (ℝ × ℝ) × ℝ² ↦ f p.1.1 p.2) ∘ E) (closedBall 0 B.R)
      exact hs.continuousOn.comp hE.continuousOn hm
    have hG : ContinuousOn (fun y : ℝ² ↦ (c * ‖a s‖ ^ 2) * (max 1 ‖y‖)⁻¹ ^ 2)
        (closedBall 0 B.R) := (hw.const_mul _).continuousOn
    calc
      _ ≤ ∫ y in ball (0 : ℝ²) B.R, (c * ‖a s‖ ^ 2) * (max 1 ‖y‖)⁻¹ ^ 2 := by
        apply setIntegral_mono_on
          ((hf.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
          ((hG.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall)
          measurableSet_ball
        intro y hy
        have harea := lift_area_bounds H ht s (mem_ball_zero_iff.mp hy).le
        have hnorm := lift_norm_sq_le_of_translation_le H ht hp s hy (fun j ↦ h s j y hy)
        rw [((lift_tube H ht hp).1 s y hy).2] at hnorm
        unfold f c
        calc
          _ ≤ (3 / 2 * speed B.γ t) *
              (4 * ‖a s‖ ^ 2 * (M * (max 1 ‖y‖)⁻¹) ^ 2) :=
            mul_le_mul harea.2 hnorm (sq_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
          _ = _ := by ring
      _ = _ := by
        rw [integral_const_mul, LiftSize.inverse_radius_mass hR]
        ring
  have hcont : Continuous fun s : ℝ ↦ ∫ y in ball 0 B.R, f s y := by
    have hD := LiftGeometry.integrate_disc H.positive.2.1 (LiftGeometry.radius_pos H)
      (f := fun p y ↦ f p.1 y) hs
    let E (s : ℝ) : ℝ × ℝ := (s,t)
    change Continuous ((fun p : ℝ × ℝ ↦ ∫ y in ball 0 B.R, f p.1 y) ∘ E)
    exact hD.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun s ↦ ⟨mem_univ s, ht⟩)
  rw [lift_mass_eq_disc H ht ha hp]
  change B.ε⁻¹ * (∫ s in (0 : ℝ)..B.L, ∫ y in ball 0 B.R, f s y) ≤ _
  calc
    _ ≤ B.ε⁻¹ * ∫ s in (0 : ℝ)..B.L,
        (c * (2 * Real.pi * (1 / 2 + Real.log B.R))) * ‖a s‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on H.positive.1.le
          (hcont.intervalIntegrable _ _)
          ((ha.continuous.norm.pow 2).const_mul _ |>.intervalIntegrable _ _)
          (fun s _ ↦ hdisc s))
        (inv_nonneg.mpr H.positive.2.2.1.le)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; unfold FilamentData.coeffSq c; ring

/-- The mass component of the lift size estimate. -/
theorem lift_mass {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C, ∀ d ∈ Ioc (0 : ℝ) 1, ∃ ε₀ > 0, ∀ {B : FilamentData}
      {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ →
      ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L →
        ∫ x, ‖B.lift t a x‖ ^ 2 ≤ C * |Real.log B.ε| * B.coeffSq a := by
  obtain ⟨M, _, htr⟩ := LiftSize.lift_translation_le hw K P
  refine ⟨6 * max K 0 * M ^ 2 * (2 * Real.pi) * 3, ?_⟩
  intro d hd
  refine ⟨min (1 / 4) (Real.exp (-1)), lt_min (by norm_num) (Real.exp_pos _), ?_⟩
  intro B μ t H hBd hε₀ a ha hp
  obtain ⟨_,_,_,hε,hd₀,hr₁,_,hcore,ht⟩ := H.scales
  have hR : 1 ≤ B.R := by linarith
  have hε₁ : B.ε ≤ 1 := (hε₀.trans (min_le_left _ _)).trans (by norm_num)
  have hlog : Real.log B.ε ≤ -1 := by
    exact (Real.log_le_log hε (hε₀.trans (min_le_right _ _))).trans_eq (Real.log_exp _)
  have hl₄ : Real.log 4 ≤ |Real.log B.ε| := by
    have H₄ := Real.log_le_log hε (hε₀.trans (min_le_left _ _))
    rw [show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv] at H₄
    rw [abs_of_nonpos (by linarith : Real.log B.ε ≤ 0)]
    linarith
  have hlogR : Real.log B.R ≤ 2 * |Real.log B.ε| := by
    unfold FilamentData.R
    rw [Real.log_div (by positivity) hε.ne']
    have hh := Real.log_le_log (show 0 < 4 * B.d by positivity)
      (show 4 * B.d ≤ 4 by rw [hBd]; linarith [hd.2])
    rw [abs_of_nonpos (by linarith : Real.log B.ε ≤ 0)] at hl₄ ⊢
    linarith
  have hcoeff : 0 ≤ B.coeffSq a := by
    unfold FilamentData.coeffSq
    exact mul_nonneg (inv_nonneg.mpr hε.le)
      (intervalIntegral.integral_nonneg H.toIsMovingTube.positive.1.le fun _ _ ↦ sq_nonneg _)
  have hspeed : speed B.γ t ≤ max K 0 := H.speed_mem.2.trans (le_max_left _ _)
  have hlogs : 1 / 2 + Real.log B.R ≤ 3 * |Real.log B.ε| := by
    linarith [neg_le_abs (Real.log B.ε)]
  refine (lift_mass_le_of_translation_le H.toIsMovingTube ht ha hp hR
    (htr H (by simpa only [hBd] using hd.2) hε₁)).trans ?_
  have hR₀ := Real.log_nonneg hR
  calc
    _ ≤ (6 * max K 0 * M ^ 2 * (2 * Real.pi * (3 * |Real.log B.ε|))) * B.coeffSq a := by
      gcongr
    _ = _ := by ring

end GPFilament

end
