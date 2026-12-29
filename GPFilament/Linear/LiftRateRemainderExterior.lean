/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateRotated
public import GPFilament.Linear.LiftEnergyExteriorJets
import GPFilament.Linear.LiftEnergyRepresentations
import GPFilament.Linear.LiftTube
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftStaticExteriorTime
import GPFilament.Linear.LiftGramExterior

/-! # The exterior quotient and reduced field of the material remainder -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem exterior_lift_factor {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) {a : ℝ → ℝ²} (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    B.lift t a (B.point t s y) = B.V (B.point t s y) t *
      (matchingCutoff (B.R/4) y / w ‖y‖ : ℝ) * exteriorSum w B μ a s y t := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr)
  have hW : (w ‖y‖ : ℂ) ≠ 0 := by exact_mod_cast (hw.pos hr₀).ne'
  have htube := H.tubeField t ht s y (mem_ball_zero_iff.mpr (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2)
  have hv := htube.2 (by linarith only [hr,H.scales.2.2.2.2.2.1])
  rw [lift_eq_raw_sum H hp s hy,htube.1,hv,← vortex_eq,residual_vortex_value w (norm_ne_zero_iff.mp hr₀.ne')]
  unfold exteriorSum residualAmplitude
  rw [Fin.sum_univ_two,Fin.sum_univ_two,LiftStatic.translationCore_exterior hw H ht s 0 hr hy,
    LiftStatic.translationCore_exterior hw H ht s 1 hr hy]
  push_cast
  field_simp [hW]

/-- The exterior remainder relative to `V`, before the regional cutoff and dephasing. -/
def remainderFactor (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (a : ℝ → ℝ²) (t s : ℝ) (y : ℝ²) : ℂ :=
  let b := fieldDivergence (B.Y · t) (B.point t s y)/2-lengthRate B t
  let m₁ := valueTimeJet B.T μ s y 1 t
  let G := exteriorSum w B μ a s y t
  let G₁ := exteriorSumRate w B μ a s y 1 t
  (matchingCutoff (B.R/4) y / w ‖y‖ : ℝ) * (G₁ + (m₁ + (b : ℂ))*G)

theorem exterior_materialRemainder_eq {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) {a : ℝ → ℝ²}
    (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    materialRemainder B a t (B.point t s y) = B.V (B.point t s y) t *
      remainderFactor w B μ a t s y := by
  rw [materialRemainder,exteriorFirstMaterial hw H hd ha hp s hr hy,exterior_lift_factor hw H hd hp s hr hy,
    Complex.real_smul]
  dsimp only [remainderFactor,valueTimeJet,Complex.ofReal_sub]
  push_cast
  ring

theorem exterior_materialRemainder_reduced {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) {a : ℝ → ℝ²}
    (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hr : 2*B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    B.reduced t w (materialRemainder B a t) s y = GLSolvability.vortex w y * remainderFactor w B μ a t s y := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hr' : B.r₁ ≤ ‖y‖ := by linarith only [hr,H.scales.2.2.2.2.2.1]
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr')
  have htube := H.tubeField t ht s y (mem_ball_zero_iff.mpr (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2)
  have hv : B.v s y t ≠ 0 := by
    rw [htube.2 (by linarith only [hr,H.scales.2.2.2.2.2.1])]
    exact mul_ne_zero (hw.toGL.vortex_ne_zero (norm_ne_zero_iff.mp hr₀.ne')) (Complex.exp_ne_zero _)
  rw [FilamentData.reduced,Regional.cut_one H.toIsRateBackground.toIsStaticBackground hr,
    exterior_materialRemainder_eq hw H hd ha hp s hr' hy,htube.1]
  simp only [sub_self,Complex.ofReal_zero,Complex.ofReal_one,zero_add,one_mul,neg_mul,Complex.exp_neg]
  field_simp [hv,Complex.exp_ne_zero _]

theorem gramExteriorJet_eq_factor {w B μ t} (hw : IsVortexProfile w)
    (i : Fin 2) (s : ℝ) {y : ℝ²} (hy : y ≠ 0) :
    gramExteriorJet w B μ i s t y = (w ‖y‖ : ℂ)*liftExteriorFactor w B μ t i s y := by
  have hr := norm_pos_iff.mpr hy
  have hW : (w ‖y‖ : ℂ) ≠ 0 := by exact_mod_cast (hw.pos hr).ne'
  have hu := residual_unit_ne hy
  unfold gramExteriorJet liftExteriorFactor liftVortexLog
  dsimp only
  rw [← vortex_eq,residual_vortex_fderiv hw hy,residualAmplitude_fderiv hw hy,residual_vortex_value w hy]
  unfold gramRadial gramAngular residualAmplitude
  push_cast
  field_simp [hW,hu]
  ring

/-- A basis factor with the material change of the common phase removed. -/
def remainderBasisFactor (w : ℝ → ℝ) (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ)
    (t : ℝ) (i : Fin 2) (s : ℝ) (y : ℝ²) : ℂ :=
  let b := fieldDivergence (B.Y · t) (B.point t s y)/2-lengthRate B t
  let m₁ := valueTimeJet B.T μ s y 1 t
  let u := EuclideanSpace.single i (1:ℝ)
  (matchingCutoff (B.R/4) y : ℂ) * (normalTimeJet B.T μ s y u 1 t +
    Complex.I * (normalTimeJet B.T B.Θ s y u 1 t : ℝ) + (m₁ + (b : ℂ))*liftExteriorFactor w B μ t i s y)

theorem remainderFactor_eq_sum {w B μ t} (hw : IsVortexProfile w)
    (a : ℝ → ℝ²) (s : ℝ) {y : ℝ²} (hy : y ≠ 0) :
    remainderFactor w B μ a t s y = ∑ i, (a s i : ℂ)*remainderBasisFactor w B μ t i s y := by
  have hW : (w ‖y‖ : ℂ) ≠ 0 := by exact_mod_cast (hw.pos (norm_pos_iff.mpr hy)).ne'
  have he (i : Fin 2) : exteriorJetRate w B μ s i y 1 t =
      (w ‖y‖ : ℂ)*(normalTimeJet B.T μ s y (EuclideanSpace.single i 1) 1 t +
        Complex.I*(normalTimeJet B.T B.Θ s y (EuclideanSpace.single i 1) 1 t : ℝ)) := rfl
  simp only [remainderFactor,exteriorSum,exteriorSumRate,Fin.sum_univ_two,he,
    gramExteriorJet_eq_factor hw _ _ hy,remainderBasisFactor]
  push_cast
  field_simp [hW]
  ring

end GPFilament.LiftRate

end
