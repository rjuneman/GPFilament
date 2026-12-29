/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftEnergyTangent
import GPFilament.Linear.LiftEnergyChartJet
public import GPFilament.Linear.RegionalGeometry
public import GPFilament.Linear.RegionalTransition
public import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.ProjectionsRadialPhase
import GPFilament.Linear.ProjectionsPhaseRate
import GPFilament.Linear.PhaseFormJets
import GPFilament.Linear.LiftTube

/-! # The tangential derivative of the reduced field in the core measurement -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.Projections

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The angular derivative of a section. -/
def angularSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → ℝ² → E) (s : ℝ) (y : ℝ²) : E :=
  fderiv ℝ (F s) y (Exterior.quarterTurn y)

/-- The parameter derivative with the rotation of the normal frame subtracted. -/
def axialSection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (F : ℝ → ℝ² → E) (s : ℝ) (y : ℝ²) : E :=
  deriv (fun u ↦ F u y) s - a • angularSection F s y

theorem axialSection_pullback {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {f : ℝ³ → ℂ} (s : ℝ) (y : ℝ²) (hf : DifferentiableAt ℝ f (B.point t s y)) :
    axialSection (frameConnection (B.e₁ · t) (B.e₂ · t) s)
      (fun u z ↦ f (B.point t u z)) s y =
        Regional.jac B t (s,y) • fderiv ℝ f (B.point t s y) (B.tangent t s) := by
  exact (tube_tangent_derivative
    (H.toIsMovingTube.tubes t H.scales.2.2.2.2.2.2.2.2).framed s y hf).symm

theorem axialSection_mul {F G : ℝ → ℝ² → ℂ} {s : ℝ} {y : ℝ²} (a : ℝ)
    (hFs : DifferentiableAt ℝ (fun u ↦ F u y) s) (hFy : DifferentiableAt ℝ (F s) y)
    (hGs : DifferentiableAt ℝ (fun u ↦ G u y) s) (hGy : DifferentiableAt ℝ (G s) y) :
    axialSection a (fun u z ↦ F u z * G u z) s y =
      axialSection a F s y * G s y + F s y * axialSection a G s y := by
  unfold axialSection angularSection
  have hs := hFs.hasDerivAt.mul hGs.hasDerivAt
  have hy' := hFy.hasFDerivAt.mul hGy.hasFDerivAt
  change HasDerivAt (fun u ↦ F u y * G u y) _ s at hs
  change HasFDerivAt (fun z ↦ F s z * G s z) _ y at hy'
  dsimp only
  rw [hs.deriv,hy'.fderiv]
  simp [smul_eq_mul,Complex.real_smul]
  ring

theorem axialSection_add {F G : ℝ → ℝ² → ℂ} {s : ℝ} {y : ℝ²} (a : ℝ)
    (hFs : DifferentiableAt ℝ (fun u ↦ F u y) s) (hFy : DifferentiableAt ℝ (F s) y)
    (hGs : DifferentiableAt ℝ (fun u ↦ G u y) s) (hGy : DifferentiableAt ℝ (G s) y) :
    axialSection a (fun u z ↦ F u z + G u z) s y =
      axialSection a F s y + axialSection a G s y := by
  unfold axialSection angularSection
  have hs := hFs.hasDerivAt.add hGs.hasDerivAt
  have hy' := hFy.hasFDerivAt.add hGy.hasFDerivAt
  change HasDerivAt (fun u ↦ F u y + G u y) _ s at hs
  change HasFDerivAt (fun z ↦ F s z + G s z) _ y at hy'
  dsimp only
  rw [hs.deriv,hy'.fderiv,add_apply,smul_add]
  abel

theorem axialSection_radial {f : ℝ → ℂ} {s : ℝ} {y : ℝ²} (a : ℝ) (hy : y ≠ 0)
    (hf : DifferentiableAt ℝ f ‖y‖) :
    axialSection a (fun _ z ↦ f ‖z‖) s y = 0 := by
  unfold axialSection angularSection
  have hn : DifferentiableAt ℝ (fun x : ℝ² ↦ ‖x‖) y :=
    (contDiffAt_id.norm ℝ hy).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
  have he := hf.hasFDerivAt.comp y hn.hasFDerivAt
  change HasFDerivAt (fun z ↦ f ‖z‖) _ y at he
  dsimp only
  rw [deriv_const,he.fderiv]
  rw [ContinuousLinearMap.comp_apply,norm_angular_deriv hy,map_zero,smul_zero,sub_zero]

theorem axialSection_rotateBack {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (a s : ℝ) {y : ℝ²} (hy : y ∈ ball (0 : ℝ²) (8 * B.d / B.ε)) :
    axialSection a (Regional.rotateBack B t) s y =
      (-Complex.I * (axialSection a (fun u z ↦ B.Θ u z t) s y : ℝ)) * Regional.rotateBack B t s y := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hY := (tube_slice_contDiffAt ht s isOpen_ball hy H.tubeSmooth.1).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ (fun u ↦ B.Θ u y t) s := by
    let A (u : ℝ) : (ℝ × ℝ²) × ℝ := ((u,y),t)
    have hA : ContDiff ℝ ∞ A := (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
    have hh := H.tubeSmooth.1.comp hA.contDiffOn
      (show MapsTo A univ _ from fun u _ ↦ ⟨⟨mem_univ _,hy⟩,ht⟩)
    exact (contDiffOn_univ.mp hh).differentiable (by simp) s
  have hFy := (-Complex.I • Complex.ofRealCLM).hasFDerivAt.comp y hY.hasFDerivAt
  have hFs := (-Complex.I • Complex.ofRealCLM).hasFDerivAt.comp_hasDerivAt s hS.hasDerivAt
  have hdy := ((Complex.hasDerivAt_exp (-Complex.I * B.Θ s y t)).hasFDerivAt.restrictScalars ℝ).comp y hFy
  have hds := ((Complex.hasDerivAt_exp (-Complex.I * B.Θ s y t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hFs
  change HasFDerivAt (Regional.rotateBack B t s) _ y at hdy
  change HasDerivAt (fun u ↦ Regional.rotateBack B t u y) _ s at hds
  unfold axialSection angularSection
  rw [hdy.fderiv,hds.deriv]
  simp [Regional.rotateBack,smul_eq_mul,Complex.real_smul]
  ring

/-- The angular speed of the phase term whose coefficient depends only on radius. -/
def radialPhaseRate (B : FilamentData) (t s r : ℝ) : ℝ :=
  (1 - B.cut r) * deriv (fun u ↦ B.Θ u 0 t) s +
    B.cut r * frameConnection (B.e₁ · t) (B.e₂ · t) s

/-- Replace the local phase rate in the core by its value on the filament. -/
theorem axial_phase_rate_core {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (s : ℝ) {y : ℝ²} (hy : ‖y‖ ≤ 2 * B.r₁) :
    |axialSection (frameConnection (B.e₁ · t) (B.e₂ · t) s)
        (fun u z ↦ B.Θ u z t) s y - deriv (fun u ↦ B.Θ u 0 t) s| ≤
      (K * B.ε * |Real.log B.ε| + K * B.ε ^ (7 / 8 : ℝ)) * ‖y‖ := by
  have h := H.corePhase s y (mem_closedBall_zero_iff.mpr hy)
  have hN := ((fderiv ℝ (fun z ↦ B.Θ s z t) y).le_opNorm (Exterior.quarterTurn y)).trans
    (mul_le_mul_of_nonneg_right h.1 (norm_nonneg _))
  rw [Exterior.norm_quarterTurn,Real.norm_eq_abs] at hN
  unfold axialSection angularSection
  rw [smul_eq_mul,sub_right_comm]
  have hK := (Regional.scales H.toIsRateBackground.toIsStaticBackground).1.le
  have hb : |frameConnection (B.e₁ · t) (B.e₂ · t) s *
      fderiv ℝ (fun z ↦ B.Θ s z t) y (Exterior.quarterTurn y)| ≤
        K * (B.ε ^ (7 / 8 : ℝ) * ‖y‖) := by
    rw [abs_mul]
    exact mul_le_mul (H.connection s) hN (abs_nonneg _) hK
  exact ((abs_sub _ _).trans (add_le_add (corePhase_rate_difference H s hy) hb)).trans_eq (by ring)

end GPFilament.Projections

end
