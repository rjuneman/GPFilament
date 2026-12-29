/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftEnergyExteriorJets
public import GPFilament.Linear.LiftEnergyTangent
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry

/-! # The lift, its quotient, and its reduced field in the tube -/

@[expose] public noncomputable section

open Set Metric Filter Function
open scoped ContDiff Topology

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The normal jet of the amplitude in the exterior factors out the modulus correction. -/
theorem lift_v_normal_eq_annulus {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) {τ : ℝ} (ht : τ ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) B.R) (hr : B.r₁ / 2 < ‖y‖) (u : ℝ²) :
    fderiv ℝ (fun z ↦ B.v s z τ) y u = Complex.exp (μ s y τ) *
      (fderiv ℝ (GLSolvability.vortex w) y u + GLSolvability.vortex w y *
        fderiv ℝ (fun z ↦ μ s z τ) y u) := by
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hyD : y ∈ D := by
    change B.r₁ / 2 < ‖y‖ ∧ ‖y‖ < 8 * B.d / B.ε
    rw [LiftGeometry.radius_eq]
    exact ⟨hr, (mem_ball_zero_iff.mp hy).trans (by
      linarith [LiftGeometry.radius_pos H.toIsMovingTube])⟩
  let F (z : ℝ²) := ((s,z),τ)
  have hF : ContDiff ℝ ∞ F := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hm : MapsTo F D ((univ ×ˢ D) ×ˢ Icc 0 B.T) := fun z hz ↦ ⟨⟨mem_univ s,hz⟩,ht⟩
  have hμ : DifferentiableAt ℝ (fun z ↦ μ s z τ) y :=
    ((H.tubeSmooth.2.2.comp hF.contDiffOn hm).contDiffAt (hD.mem_nhds hyD)).differentiableAt (by simp)
  have hW := hw.toGL.contDiff_vortex.differentiable (by simp) y
  have hexp := ((Complex.hasDerivAt_exp (μ s y τ)).hasFDerivAt.restrictScalars ℝ).comp y hμ.hasFDerivAt
  have hp := hW.hasFDerivAt.mul hexp
  change HasFDerivAt (fun z ↦ GLSolvability.vortex w z * Complex.exp (μ s z τ)) _ y at hp
  have hEq : (fun z ↦ B.v s z τ) =ᶠ[𝓝 y] fun z ↦ GLSolvability.vortex w z * Complex.exp (μ s z τ) := by
    filter_upwards [hD.mem_nhds hyD] with z hz
    exact (H.tubeField τ ht s z (mem_ball_zero_iff.mpr hz.2)).2 hz.1
  rw [hEq.fderiv_eq, hp.fderiv]
  simp [smul_eq_mul]
  ring


/-- The tube formula for the lift in the region where the raw transverse derivatives are used. -/
theorem lift_eq_raw_sum {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : Periodic a B.L) (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) :
    B.lift t a (B.point t s y) = Complex.exp (Complex.I * B.Θ s y t) *
      ∑ j : Fin 2, (a s j : ℂ) * translationCore B t s j y := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  rw [((lift_tube H.toIsMovingTube ht ha).1 s y hy).2,Fin.sum_univ_two,Fin.sum_univ_two,
    translation_eq_core H s 0 hy,translation_eq_core H s 1 hy]
  ring

/-- In the inner region the dephasing in the reduced lift cancels the phase of the raw lift. -/
theorem lift_reduced_eq_core {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : Periodic a B.L) (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R)
    (hr : ‖y‖ ≤ B.r₁) :
    B.reduced t w (B.lift t a) s y = ∑ j : Fin 2, (a s j : ℂ) * translationCore B t s j y := by
  rw [FilamentData.reduced,Regional.cut_zero H.toIsRateBackground.toIsStaticBackground (norm_nonneg _) hr,
    lift_eq_raw_sum H ha s hy]
  simp only [sub_zero,Complex.ofReal_one,Complex.ofReal_zero,zero_mul,add_zero,one_mul,
    neg_mul,Complex.exp_neg,← mul_assoc,inv_mul_cancel₀ (Complex.exp_ne_zero _)]

/-- The matching cutoff times the quotient of one exterior translation. -/
def liftExteriorQuotient (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (t : ℝ) (j : Fin 2) (s : ℝ) (y : ℝ²) : ℂ :=
  -Complex.I * ((matchingCutoff (B.R / 4) y : ℂ) * liftExteriorFactor w B μ t j s y)

/-- One exterior reduced translation including the transition back to the raw field. -/
def liftExteriorReduced (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (t : ℝ) (j : Fin 2) (s : ℝ) (y : ℝ²) : ℂ :=
  (((1 - B.cut ‖y‖ : ℝ) : ℂ) * Complex.exp (μ s y t) + (B.cut ‖y‖ : ℂ)) *
    ((matchingCutoff (B.R / 4) y : ℂ) * GLSolvability.vortex w y * liftExteriorFactor w B μ t j s y)

theorem lift_raw_annulus {w K P B μ t} (hw : IsVortexProfile w) (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (j : Fin 2) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) (hr : B.r₁ / 2 < ‖y‖) :
    translationCore B t s j y = (matchingCutoff (B.R / 4) y : ℂ) *
      (B.v s y t * liftExteriorFactor w B μ t j s y) := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by
      linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
  have hv := (H.tubeField t ht s y hyS).2 hr
  have hp := H.scales.2.2.2.2.2.1
  have hW : GLSolvability.vortex w y ≠ 0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp (by linarith))
  unfold translationCore liftExteriorFactor liftVortexLog
  dsimp only
  rw [lift_v_normal_eq_annulus hw H ht s hy hr, hv]
  field_simp [hW]

theorem lift_quotient_eq_sum {w K P B μ t} (hw : IsVortexProfile w) (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : Periodic a B.L) (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R)
    (hr : B.r₁ / 2 < ‖y‖) :
    quotient (B.V · t) (B.lift t a) (B.point t s y) =
      ∑ j : Fin 2, (a s j : ℂ) * liftExteriorQuotient w B μ t j s y := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by
      linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
  have hv := (H.tubeField t ht s y hyS).2 hr
  have hp := H.scales.2.2.2.2.2.1
  have hW : GLSolvability.vortex w y ≠ 0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp (by linarith))
  have hv₀ : B.v s y t ≠ 0 := by rw [hv]; exact mul_ne_zero hW (Complex.exp_ne_zero _)
  unfold quotient
  dsimp only
  rw [H.field s y hyS,lift_eq_raw_sum H ha s hy,Fin.sum_univ_two,Fin.sum_univ_two,
    lift_raw_annulus hw H s 0 hy hr,lift_raw_annulus hw H s 1 hy hr]
  unfold liftExteriorQuotient
  rw [div_eq_mul_inv, mul_inv, Complex.inv_I]
  field_simp [Complex.exp_ne_zero _,hv₀]
  ring

theorem lift_reduced_eq_exterior_sum {w K P B μ t} (hw : IsVortexProfile w) (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : Periodic a B.L) (s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R)
    (hr : B.r₁ / 2 < ‖y‖) :
    B.reduced t w (B.lift t a) s y =
      ∑ j : Fin 2, (a s j : ℂ) * liftExteriorReduced w B μ t j s y := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hyS : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by
      linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
  have hv := (H.tubeField t ht s y hyS).2 hr
  have hp := H.scales.2.2.2.2.2.1
  have hW : GLSolvability.vortex w y ≠ 0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp (by linarith))
  have hm := Complex.exp_ne_zero (μ s y t)
  unfold FilamentData.reduced liftExteriorReduced
  rw [lift_eq_raw_sum H ha s hy, neg_mul,Complex.exp_neg,Fin.sum_univ_two,Fin.sum_univ_two,
    lift_raw_annulus hw H s 0 hy hr,lift_raw_annulus hw H s 1 hy hr,hv]
  field_simp [Complex.exp_ne_zero _,hW,hm]

end GPFilament.LiftSize

end
