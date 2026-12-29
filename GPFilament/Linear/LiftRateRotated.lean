/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateExterior
public import GPFilament.Linear.LiftRateMaterial
public import GPFilament.Linear.LiftRateConnectionExterior
import GPFilament.Linear.LiftTimeBounds

/-! # The rotated second material derivative of an exterior lift -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- After the common phase is removed, only the material rate of the complex modulus enters. -/
theorem exterior_second_product {S : Set ℝ} {t : ℝ} {m m' G G' : ℝ → ℂ}
    {b : ℝ → ℝ} {m₂ G₂ : ℂ} {b₁ : ℝ} (C : ℂ)
    (hm : HasDerivWithinAt m (m' t) S t)
    (hm' : HasDerivWithinAt m' m₂ S t)
    (hG : HasDerivWithinAt G (G' t) S t)
    (hG' : HasDerivWithinAt G' G₂ S t)
    (hb : HasDerivWithinAt b b₁ S t) :
    let F (r : ℝ) := C * Complex.exp (m r) * (G' r + (m' r + (b r : ℂ)) * G r)
    HasDerivWithinAt F
      (C * Complex.exp (m t) *
        (G₂ + (2 * m' t + (b t : ℂ)) * G' t +
          (m' t * (m' t + (b t : ℂ)) + m₂ + (b₁ : ℂ)) * G t)) S t := by
  intro F
  have hb' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hb
  have h := ((hm.cexp.const_mul C).mul (hG'.add ((hm'.add hb').mul hG)))
  refine h.congr_deriv ?_
  simp only [Function.comp_apply,Complex.ofRealCLM_apply,Pi.add_apply,Pi.mul_apply]
  ring

/-- The first material lift expressed relative to the exterior background field. -/
theorem exteriorFirstMaterial {w K P B μ t} (hw : IsVortexProfile w)
    (H : IsLiftBackground w K P B μ t) (hd : B.d ≤ 1) {a : ℝ → ℝ²}
    (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let b := fieldDivergence (B.Y · t) (B.point t s y) / 2
    let m₁ := tubeJet B.T μ 0 0 1 s y t (fun _ ↦ 0)
    let G := exteriorSum w B μ a s y t
    let G₁ := exteriorSumRate w B μ a s y 1 t
    let χ := matchingCutoff (B.R/4) y
    timeLift B a (B.point t s y) t =
      B.V (B.point t s y) t * (χ / w ‖y‖ : ℝ) * (G₁ + (m₁ + (b : ℂ))*G) := by
  intro b m₁ G G₁ χ
  let S := Icc 0 B.T
  let D : Set ℝ² := {z | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hyμ : y ∈ D := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],(gram_scaled_radius H hd hy₀).2⟩
  have hm : HasDerivWithinAt (μ s y) m₁ S t := by
    simpa only [m₁,gramJetValue_zero] using
      gram_hasDeriv_jet_t hT hD hyμ H.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
  have hm₀ := hm.derivWithin (uniqueDiffOn_Icc hT t ht)
  have hBasis (i : Fin 2) : LiftTime.basisRate B t i s y =
      B.V (B.point t s y) t * (χ / w ‖y‖ : ℝ) * (exteriorJetRate w B μ s i y 1 t +
        (m₁ + (b : ℂ))*gramExteriorJet w B μ i s t y) := by
    have H' := LiftStatic.exterior_material_identity hw H s i hr hy
      (exteriorJet_time_rates H hd s i hr hy₀).1
    change movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ (fun _ ↦ EuclideanSpace.single i 1) x)
      (B.point t s y) t = _
    rw [H',hm₀]
    dsimp only [b,χ]
    ring
  change LiftTime.materialLift B a t (B.point t s y) = _
  rw [LiftTime.materialLift_sum H ha hp s hy]
  simp only [hBasis,G,G₁,exteriorSum,exteriorSumRate,Fin.sum_univ_two]
  ring

/-- Differentiating the first material lift uses only the first divergence derivative. -/
theorem rotated_second_lift {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R)
    (hw : IsVortexProfile w) {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    let m (r : ℝ) := μ s y r
    let m' (r : ℝ) := tubeJet B.T μ 0 0 1 s y r (fun _ ↦ 0)
    let m₂ := tubeJet B.T μ 0 0 2 s y t (fun _ ↦ 0)
    let b (r : ℝ) := fieldDivergence (B.Y · r) (B.point r s y) / 2
    let G := exteriorSum w B μ a s y
    let G' := exteriorSumRate w B μ a s y 1
    let G₂ := exteriorSumRate w B μ a s y 2 t
    ∀ {b₁ : ℝ}, HasDerivWithinAt b b₁ (Icc 0 B.T) t →
      movingDeriv B.T B.Y B.θ (timeLift B a) (B.point t s y) t =
        Complex.exp (Complex.I * B.Θ s y t) *
          ((matchingCutoff (B.R / 4) y : ℂ) * residualUnit y * Complex.exp (m t) *
            (G₂ + 2 * (m' t + (b t : ℂ)) * G' t +
              ((m' t + (b t : ℂ))^2 + m₂ + (b₁ : ℂ)) * G t)) := by
  intro m m' m₂ b G G' G₂ b₁ hb
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  let S := Icc 0 B.T
  let D : Set ℝ² := {z | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hy₀ := (mem_ball_zero_iff.mp hy).le
  have hyμ : y ∈ D := ⟨by linarith only [hr,Ht.scales.2.2.2.2.2.1],
    (gram_scaled_radius Ht hd hy₀).2⟩
  let U := (matchingCutoff (B.R/4) y : ℂ) * residualUnit y
  let F (r : ℝ) := U * Complex.exp (m r) * (G' r + (m' r + (b r : ℂ)) * G r)
  have hm (r : ℝ) (htr : r ∈ S) : HasDerivWithinAt m (m' r) S r := by
    simpa only [gramJetValue_zero,m,m'] using
      gram_hasDeriv_jet_t hT hD hyμ Ht.tubeSmooth.2.2 htr s 0 (fun _ ↦ 0)
  have hm' : HasDerivWithinAt m' m₂ S t :=
    hasDerivWithin_tubeJet_time hT hD hyμ Ht.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
  have hG (r : ℝ) (htr : r ∈ S) : HasDerivWithinAt G (G' r) S r :=
    (exteriorSum_derivatives (H r htr) hd a s hr hy₀).1
  have hG' : HasDerivWithinAt G' G₂ S t := (exteriorSum_derivatives Ht hd a s hr hy₀).2
  have hF := exterior_second_product U (hm t ht) hm' (hG t ht) hG' hb
  have hBasis (r : ℝ) (htr : r ∈ S) (i : Fin 2) :
      LiftTime.basisRate B r i s y = Complex.exp (Complex.I * B.Θ s y r) *
        (U * Complex.exp (m r) * (exteriorJetRate w B μ s i y 1 r +
          (m' r + (b r : ℂ))*gramExteriorJet w B μ i s r y)) := by
    have H' := LiftStatic.exterior_material_identity hw (H r htr) s i hr hy
      (exteriorJet_time_rates (H r htr) hd s i hr hy₀).1
    have hV := (H r htr).tubeField r htr s y (mem_ball_zero_iff.mpr hyμ.2)
    have hw₀ := (hw.pos (zero_lt_one.trans_le (Ht.scales.2.2.2.2.2.1.trans hr))).ne'
    have hym : B.r₁ / 2 < ‖y‖ := hyμ.1
    have hyne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hr,Ht.scales.2.2.2.2.2.1])
    have hm₀ := (hm r htr).derivWithin (uniqueDiffOn_Icc hT r htr)
    change movingDeriv B.T B.Y B.θ (fun x τ ↦ B.lift τ (fun _ ↦ EuclideanSpace.single i 1) x)
      (B.point r s y) r = _
    rw [H',hV.1,hV.2 hym,← vortex_eq,residual_vortex_value w hyne,hm₀]
    dsimp only [U,b,m,residualAmplitude]
    push_cast
    field_simp [hw₀]
    ring
  have hEq (r : ℝ) (htr : r ∈ S) :
      timeLift B a (B.point r s y) r = Complex.exp (Complex.I * B.Θ s y r) * F r := by
    change LiftTime.materialLift B a r (B.point r s y) = _
    rw [LiftTime.materialLift_sum (H r htr) ha hp s hy]
    simp only [hBasis r htr,F,G,G',exteriorSum,exteriorSumRate,Fin.sum_univ_two]
    ring
  have hZ := timeLift_slab Ht ha hp
  rw [LiftStatic.movingDeriv_tube_rotated Ht hZ.1 s hy hF.differentiableWithinAt hEq,
    hF.derivWithin (uniqueDiffOn_Icc hT t ht)]
  dsimp only [F,U]
  ring

end GPFilament.LiftRate

end
