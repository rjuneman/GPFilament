/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramAlgebra
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalTubePhase

/-! # The translation Gram density in normal coordinates -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The translation field with the common phase removed. -/
def translationCore (B : FilamentData) (t s : ℝ) (j : Fin 2) (y : ℝ²) : ℂ :=
  let u := EuclideanSpace.single j (1 : ℝ)
  (matchingCutoff (B.R / 4) y : ℂ) *
    (fderiv ℝ (fun z ↦ B.v s z t) y u +
      Complex.I * (fderiv ℝ (fun z ↦ B.Θ s z t) y u : ℝ) * B.v s y t)

/-- Differentiating the background in the normal coordinates separates its common phase. -/
theorem translation_eq_core_at {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {τ : ℝ} (ht : τ ∈ Icc 0 B.T)
    (s : ℝ) (j : Fin 2) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) :
    B.translation τ j s y = Complex.exp (Complex.I * B.Θ s y τ) * translationCore B τ s j y := by
  let S := ball (0 : ℝ²) (8 * B.d / B.ε)
  have hyS : y ∈ S := by
    change y ∈ ball (0 : ℝ²) (8 * B.d / B.ε)
    rw [LiftGeometry.radius_eq]
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hy).trans (by
      linarith [LiftGeometry.radius_pos H.toIsMovingTube]))
  let A (z : ℝ²) : (ℝ × ℝ²) × ℝ := ((s,z),τ)
  have hA : ContDiff ℝ ∞ A := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hm : MapsTo A S ((univ ×ˢ S) ×ˢ Icc 0 B.T) := fun z hz ↦ ⟨⟨mem_univ s,hz⟩,ht⟩
  have hΘ : DifferentiableAt ℝ (fun z ↦ B.Θ s z τ) y :=
    ((H.tubeSmooth.1.comp hA.contDiffOn hm).contDiffAt (isOpen_ball.mem_nhds hyS)).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ (fun z ↦ B.v s z τ) y :=
    ((H.tubeSmooth.2.1.comp hA.contDiffOn hm).contDiffAt (isOpen_ball.mem_nhds hyS)).differentiableAt (by simp)
  have hV : Differentiable ℝ (B.V · τ) := by
    have hc : ContDiffOn ℝ ∞ (B.V · τ) univ :=
      H.fieldSmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x hx ↦ ⟨hx, ht⟩)
    exact contDiffOn_univ.mp hc |>.differentiable (by simp)
  have he : (B.V · τ) ∘ B.point τ s =ᶠ[𝓝 y]
      fun z ↦ Complex.exp (Complex.I * B.Θ s z τ) * B.v s z τ := by
    filter_upwards [isOpen_ball.mem_nhds hyS] with z hz
    exact (H.tubeField τ ht s z hz).1
  have hexp := ((Complex.hasDerivAt_exp (Complex.I * B.Θ s y τ)).hasFDerivAt.restrictScalars ℝ).comp y
    ((Complex.ofRealCLM.hasFDerivAt.comp y hΘ.hasFDerivAt).const_mul Complex.I)
  have hprod := hexp.mul hv.hasFDerivAt
  change HasFDerivAt (fun z ↦ Complex.exp (Complex.I * B.Θ s z τ) * B.v s z τ) _ y at hprod
  have hp := (H.tubes τ ht).framed.hasFDerivAt_tubePoint s y
  have hc : HasFDerivAt (B.point τ s) _ y := hp.comp y (hasFDerivAt_prodMk_right s y)
  have hn : (fderiv ℝ ((B.V · τ) ∘ B.point τ s) y) (EuclideanSpace.single j 1) =
      (fderiv ℝ (B.V · τ) (B.point τ s y)) (B.normalVector τ (EuclideanSpace.single j 1) s) := by
    rw [fderiv_comp _ (hV _) hc.differentiableAt, hc.fderiv]
    change fderiv ℝ (B.V · τ) (B.point τ s y)
      (tubeLinear _ _ _ (0,EuclideanSpace.single j 1)) = _
    simp [tubeLinear_apply, FilamentData.normalVector]
  unfold FilamentData.translation translationCore
  rw [← hn, he.fderiv_eq, hprod.fderiv]
  simp [smul_eq_mul]
  ring

/-- The translation at the background time with the common phase factored out. -/
theorem translation_eq_core {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (j : Fin 2) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) B.R) :
    B.translation t j s y = Complex.exp (Complex.I * B.Θ s y t) * translationCore B t s j y :=
  translation_eq_core_at H H.scales.2.2.2.2.2.2.2.2 s j hy

/-- The common phase cancels in the Gram integral on the entire disc. -/
theorem lift_gram_eq_core {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) (i j : Fin 2) :
    B.liftGram t s i j = ∫ y in ball (0 : ℝ²) B.R, B.area t s y *
      ⟪Complex.I * translationCore B t s i y, translationCore B t s j y⟫_ℝ := by
  apply MeasureTheory.setIntegral_congr_fun measurableSet_ball
  intro y hy
  dsimp only
  rw [translation_eq_core H s i hy, translation_eq_core H s j hy, lift_pairing_mul]
  simp [Complex.norm_exp, Complex.mul_re]

/-- The normal jet of the amplitude in the exterior factors out the modulus correction. -/
theorem lift_v_normal_eq_at {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) {τ : ℝ} (ht : τ ∈ Icc 0 B.T) (s : ℝ) {y : ℝ²}
    (hy : y ∈ ball (0 : ℝ²) B.R) (hr : B.r₁ ≤ ‖y‖) (u : ℝ²) :
    fderiv ℝ (fun z ↦ B.v s z τ) y u = Complex.exp (μ s y τ) *
      (fderiv ℝ (GLSolvability.vortex w) y u + GLSolvability.vortex w y *
        fderiv ℝ (fun z ↦ μ s z τ) y u) := by
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hr₁ := H.scales.2.2.2.2.2.1
  have hyD : y ∈ D := by
    change B.r₁ / 2 < ‖y‖ ∧ ‖y‖ < 8 * B.d / B.ε
    rw [LiftGeometry.radius_eq]
    exact ⟨by linarith, (mem_ball_zero_iff.mp hy).trans (by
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


end GPFilament.LiftSize

end
