/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.ProjectionsColumns
import GPFilament.Linear.ProjectionsMatrix
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.ProjectionsPairing
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalDisc

/-! # The exact measurement identities for subtracting a lift -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Matrix
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem integral_disc_sub_mul {R a b : ℝ} {f g h : ℝ² → ℝ}
    (hf : IntegrableOn f (ball 0 R)) (hg : IntegrableOn g (ball 0 R))
    (hh : IntegrableOn h (ball 0 R)) :
    (∫ y in ball 0 R, f y - (a * g y + b * h y)) =
      (∫ y in ball 0 R, f y) - (a * (∫ y in ball 0 R, g y) + b * (∫ y in ball 0 R, h y)) := by
  change (∫ y in ball 0 R, (f - ((fun x ↦ a * g x) + fun x ↦ b * h x)) y) = _
  simp only [Pi.sub_apply,Pi.add_apply]
  have h₁ := integral_sub hf ((hg.const_mul a).add (hh.const_mul b))
  have h₂ := integral_add (hg.const_mul a) (hh.const_mul b)
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁,h₂,integral_const_mul,integral_const_mul]

set_option maxHeartbeats 850000 in
theorem coreMoment_sub_lift {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (he : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {χ : ℝ → ℝ} (hc : Continuous χ)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) {a : ℝ → ℝ²}
    (ha : Periodic a B.L) (i : Fin 2) (s : ℝ) :
    B.coreMoment t w χ (fun x ↦ h x - B.lift t a x) i s =
      B.coreMoment t w χ h i s - (B.coreGram t w χ s *ᵥ (a s).ofLp) i := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hstat := H.toIsRateBackground.toIsStaticBackground
  let k (j : Fin 2) := B.lift t (fun _ ↦ EuclideanSpace.single j 1)
  let F (f : ℝ³ → ℂ) (y : ℝ²) : ℝ :=
    χ ‖y‖ * ⟪planarTranslation w i y,B.reduced t w f s y⟫_ℝ
  have hI {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) : IntegrableOn (F f) (ball (0 : ℝ²) B.R) := by
    obtain ⟨Z,hZ,hZE⟩ := Regional.extend_reduced hstat hw he hf
    apply IntegrableOn.mono_set _ ball_subset_closedBall
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_
    have hZs : Continuous (fun z : ℝ² ↦ Z (s,z)) := hZ.continuous.comp (continuous_const.prodMk continuous_id)
    refine ((hc.comp continuous_norm).mul ((planarTranslation_continuous hw i).inner
      hZs)).continuousOn.congr ?_
    intro y hy
    change F f y = χ ‖y‖ * ⟪planarTranslation w i y,Z (s,y)⟫_ℝ
    exact congrArg (fun q : ℂ ↦ χ ‖y‖ * ⟪planarTranslation w i y,q⟫_ℝ) (hZE s hy).symm
  have hk (j : Fin 2) : IntegrableOn (F (k j)) (ball (0 : ℝ²) B.R) :=
    hI (LiftSize.lift_contDiff_slice H.toIsMovingTube ht contDiff_const (fun _ ↦ rfl))
  unfold FilamentData.coreMoment cutoffMoment at *
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,FilamentData.coreGram]
  change (∫ y in ball 0 B.R, χ ‖y‖ * ⟪planarTranslation w i y,
    B.reduced t w (fun x ↦ h x - B.lift t a x) s y⟫_ℝ) =
    (∫ y in ball 0 B.R, F h y) -
      ((∫ y in ball 0 B.R, F (k 0) y) * a s 0 + (∫ y in ball 0 B.R, F (k 1) y) * a s 1)
  rw [mul_comm _ (a s 0),mul_comm _ (a s 1),← integral_disc_sub_mul (hI hh) (hk 0) (hk 1)]
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  have hLift := ((lift_tube H.toIsMovingTube ht ha).1 s y hy).2
  have hcol (j : Fin 2) : k j (B.point t s y) = B.translation t j s y := by
    unfold k
    rw [((lift_tube H.toIsMovingTube ht (fun _ ↦ rfl)).1 s y hy).2]
    fin_cases j <;> simp [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two] at hLift
  let m := (((1 - B.cut ‖y‖ : ℝ) : ℂ) + (B.cut ‖y‖ : ℂ) *
    (GLSolvability.vortex w y / B.v s y t)) * Complex.exp (-Complex.I * B.Θ s y t)
  let Z := planarTranslation w i y
  let T (j : Fin 2) := B.translation t j s y
  have heq : m * (h (B.point t s y) - B.lift t a (B.point t s y)) =
      m * h (B.point t s y) - ((a s 0 : ℂ) * (m * T 0) + (a s 1 : ℂ) * (m * T 1)) := by
    rw [hLift]
    unfold T
    ring
  change χ ‖y‖ * ⟪Z,m * (h (B.point t s y) - B.lift t a (B.point t s y))⟫_ℝ =
    χ ‖y‖ * ⟪Z,m * h (B.point t s y)⟫_ℝ -
      (a s 0 * (χ ‖y‖ * ⟪Z,m * k 0 (B.point t s y)⟫_ℝ) +
       a s 1 * (χ ‖y‖ * ⟪Z,m * k 1 (B.point t s y)⟫_ℝ))
  rw [heq,hcol 0,hcol 1]
  simp only [inner_sub_right,inner_add_right,← Complex.real_smul,real_inner_smul_right]
  ring

theorem coreMoment_sub_coreCoeff {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (he : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {χ : ℝ → ℝ} (hc : Continuous χ)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hD : ∀ s, (B.coreGram t w χ s).det ≠ 0)
    (hp : Periodic (B.coreCoeff t w χ h) B.L) (i : Fin 2) (s : ℝ) :
    B.coreMoment t w χ (fun x ↦ h x - B.lift t (B.coreCoeff t w χ h) x) i s = 0 := by
  rw [coreMoment_sub_lift hw H he hc hh hp]
  unfold FilamentData.coreCoeff
  rw [WithLp.ofLp_toLp,inverse_solve (hD s),sub_self]

set_option maxHeartbeats 850000 in
theorem symplecticMoment_sub_lift {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) {a : ℝ → ℝ²} (ha : Periodic a B.L)
    (s : ℝ) :
    (B.symplecticMoment t (fun x ↦ h x - B.lift t a x) s).ofLp =
      (B.symplecticMoment t h s).ofLp - B.liftGram t s *ᵥ (a s).ofLp := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hstat := H.toIsRateBackground.toIsStaticBackground
  let X (y : ℝ²) := B.point t s y
  let S (y : ℝ²) : ℝ × ℝ² := (s,y)
  have hS : Continuous S := continuous_const.prodMk continuous_id
  have hXp : Continuous (fun p : ℝ × ℝ² ↦ B.point t p.1 p.2) := (Regional.point_smooth hstat).continuous
  have hX : Continuous X := hXp.comp hS
  obtain ⟨haC,hT⟩ := area_translation_continuous H.toIsMovingTube ht s
  funext i
  let F (y : ℝ²) := B.area t s y * ⟪Complex.I * B.translation t i s y,h (X y)⟫_ℝ
  let G (j : Fin 2) (y : ℝ²) := B.area t s y * ⟪Complex.I * B.translation t i s y,B.translation t j s y⟫_ℝ
  have hI {f : ℝ² → ℝ} (hf : Continuous f) : IntegrableOn f (ball (0 : ℝ²) B.R) :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hFc : Continuous F := haC.mul ((continuous_const.mul (hT i)).inner (hh.continuous.comp hX))
  have hGc (j : Fin 2) : Continuous (G j) := haC.mul ((continuous_const.mul (hT i)).inner (hT j))
  have hF := hI hFc
  have hG (j : Fin 2) := hI (hGc j)
  change (∫ y in ball 0 B.R, B.area t s y *
      ⟪Complex.I * B.translation t i s y,h (X y) - B.lift t a (X y)⟫_ℝ) =
      (∫ y in ball 0 B.R, F y) - (B.liftGram t s *ᵥ (a s).ofLp) i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,FilamentData.liftGram]
  change _ = _ - ((∫ y in ball 0 B.R, G 0 y) * a s 0 + (∫ y in ball 0 B.R, G 1 y) * a s 1)
  rw [mul_comm _ (a s 0),mul_comm _ (a s 1),← integral_disc_sub_mul hF (hG 0) (hG 1)]
  apply setIntegral_congr_fun measurableSet_ball
  intro y hy
  dsimp only [X]
  rw [((lift_tube H.toIsMovingTube ht ha).1 s y hy).2]
  simp only [F,G,Fin.sum_univ_two,← Complex.real_smul,inner_sub_right,inner_add_right,
    real_inner_smul_right]
  ring

end GPFilament.Projections

end
