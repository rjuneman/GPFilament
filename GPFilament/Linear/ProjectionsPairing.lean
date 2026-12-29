/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
public import GPFilament.Linear.ProjectionsSource
import GPFilament.Linear.ProjectionsSizes
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.TubePairing
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.RegionalGeometry

/-! # The norm of the symplectic measurements from the tube pairing bound -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Real Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.Projections

open TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem area_translation_continuous {K : ℝ} {B : FilamentData} {t : ℝ}
    (H : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) (s : ℝ) :
    Continuous (B.area t s) ∧ ∀ j, Continuous (B.translation t j s) := by
  let X (y : ℝ²) := ((s,y),t)
  have hc : Continuous X := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hm : ∀ y : ℝ², X y ∈ (univ : Set (ℝ × ℝ²)) ×ˢ Icc 0 B.T :=
    fun y ↦ ⟨mem_univ _,ht⟩
  have hA := (LiftGeometry.area_smooth H).continuousOn.comp_continuous hc hm
  have hT (j : Fin 2) := (LiftGeometry.translation_smooth H j).continuousOn.comp_continuous hc hm
  exact ⟨hA,hT⟩

theorem projection_integral_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {h : ℝ³ → ℂ} (hh : Continuous h) (a : ℝ → ℝ²) (s : ℝ) :
    (∫ y in ball 0 B.R, ⟪projectionSource B t a s y,h (B.point t s y)⟫_ℝ) =
      ⟪a s,B.symplecticMoment t h s⟫_ℝ := by
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hstat := H.toIsRateBackground.toIsStaticBackground
  let X (y : ℝ²) := ((s,y),t)
  have hc : Continuous X := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hm : ∀ y : ℝ², X y ∈ (univ : Set (ℝ × ℝ²)) ×ˢ Icc 0 B.T :=
    fun y ↦ ⟨mem_univ _,ht⟩
  have hA := (LiftGeometry.area_smooth H.toIsMovingTube).continuousOn.comp_continuous hc hm
  have hT (j : Fin 2) := (LiftGeometry.translation_smooth H.toIsMovingTube j).continuousOn.comp_continuous hc hm
  have hX : Continuous (B.point t s) :=
    (Regional.point_smooth hstat).continuous.comp (continuous_const.prodMk continuous_id)
  let F (j : Fin 2) (y : ℝ²) := B.area t s y *
    ⟪Complex.I * B.translation t j s y,h (B.point t s y)⟫_ℝ
  have hF (j : Fin 2) : IntegrableOn (F j) (ball (0 : ℝ²) B.R) :=
    ((hA.mul ((continuous_const.mul (hT j)).inner (hh.comp hX))).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,Real.inner_apply]
  change _ = a s 0 * (∫ y in ball 0 B.R, F 0 y) + a s 1 * (∫ y in ball 0 B.R, F 1 y)
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((hF 0).const_mul _) ((hF 1).const_mul _)]
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  simp only [projectionSource,Fin.sum_univ_two,inner_add_left,← Complex.real_smul,real_inner_smul_left,F]
  ring

theorem symplecticMoment_norm_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0,
      ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
        IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → B.ε ≤ 1 / 4 →
        B.ε ≤ Real.exp (-1) → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
        ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u → Continuous (B.symplecticMoment t u) →
          B.coeffSq (B.symplecticMoment t u) ≤ C * |Real.log B.ε| *
            (B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨T,δ,hδ,hpair⟩ := tube_pairing hw K
  obtain ⟨A,hA,hsrc⟩ := projectionSource_bounds hw K P
  obtain ⟨D,hD,e,he,hsize⟩ := projection_pairing_sizes P
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro d hd
  obtain ⟨J,f,hf,hpair'⟩ := hpair d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  let L := max J 0 * A + max T 0 * (A * D) + max T 0 * d ^ (-(1 / 3) : ℝ) * (A * D)
  refine ⟨L ^ 2,sq_nonneg _,min e f,lt_min he hf,?_⟩
  intro B μ t H hBd hε hε₄ hεL hmod u hu hau
  have hstat := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hε₀ := H.scales.2.2.2.1
  have hd₁ : B.d ≤ 1 := hBd ▸ hd.2.trans (min_le_right _ _)
  let a := B.symplecticMoment t u
  let p (r : ℝ) := projectionPhase B.ε P r
  let q (r : ℝ) := r⁻¹
  let R := B.R
  have hR : 1 ≤ R := by linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]
  have hq : ContinuousOn q (Icc 1 R) := continuousOn_id.inv₀
    (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hp : ContinuousOn p (Icc 1 R) := projectionPhase_continuousOn B.ε P
  have hp₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ p r := projectionPhase_nonneg hε₀.le P hr.1
  have hq₀ (r : ℝ) (hr : r ∈ Icc 1 R) : 0 ≤ q r := inv_nonneg.mpr (zero_le_one.trans hr.1)
  have ha := hsrc H hd₁ (hε₄.trans (by norm_num)) hmod a
  have hbound := hpair' hstat hBd (hε.trans (min_le_right _ _)) hu hA
    ((projectionSource_continuous H.toIsMovingTube ht hau).continuousOn) hau.norm (hp.const_mul A)
    (hq.const_mul A) (fun r hr ↦ ⟨mul_nonneg hA (hp₀ r hr),mul_nonneg hA (hq₀ r hr)⟩)
    (fun s y hy ↦ by simpa only [abs_norm] using ha.1 s y hy)
    (fun s y hr hR ↦ by simpa only [abs_norm] using ha.2 s y hr hR)
  have heq : (fun s ↦ ∫ y in ball 0 B.R, ⟪projectionSource B t a s y,u (B.point t s y)⟫_ℝ) =
      fun s ↦ ‖a s‖ ^ 2 :=
    funext fun s ↦ (projection_integral_eq H hu.1.continuous a s).trans (real_inner_self_eq_norm_sq _)
  rw [heq] at hbound
  let X := B.coeffSq a
  let Y := B.transverseEnergy t w u + B.farForm t u
  let Λ := |Real.log B.ε|
  have hX : 0 ≤ X := coeffSq_nonneg hε₀.le H.scales.1.le a
  have hY : 0 ≤ Y := add_nonneg (Regional.transverseEnergy_nonneg hstat u) (Regional.farForm_nonneg hstat u)
  have hP := (pairing_size_calculus hR hp hp hp₀ hp₀).2.1 A hA
  have hQ := (pairing_size_calculus hR hq hq hq₀ hq₀).2.1 A hA
  have hεR : R = 4 * d / B.ε := by unfold R FilamentData.R; rw [hBd]
  obtain ⟨hp',hq'⟩ := hsize hε₀ (hε.trans (min_le_left _ _)) hε₄ hεL hd.1
    (hd.2.trans (min_le_right _ _)) (hεR ▸ hR)
  rw [← hεR] at hp' hq'
  change |X| ≤ √X * √Y * (J * A * √Λ +
    T * amplitudeSize R (fun r ↦ A * q r) + T * d ^ (-(1 / 3) : ℝ) *
      phaseSize R (fun r ↦ A * p r)) at hbound
  rw [abs_of_nonneg hX,hP.1,hQ.2] at hbound
  have hp_nonneg : 0 ≤ phaseSize R p := by
    unfold phaseSize
    exact add_nonneg (intervalIntegral.integral_nonneg hR fun r hr ↦
      mul_nonneg (mul_nonneg (hp₀ r hr) (Real.sqrt_nonneg _)) (zero_le_one.trans hr.1)) (Real.sqrt_nonneg _)
  have hBr : J * A * √Λ + T * (A * amplitudeSize R q) +
      T * d ^ (-(1 / 3) : ℝ) * (A * phaseSize R p) ≤ L * √Λ := by
    calc
      _ ≤ max J 0 * A * √Λ + max T 0 * (A * (D * √Λ)) +
          max T 0 * d ^ (-(1 / 3) : ℝ) * (A * (D * √Λ)) := by
        have hTa : 0 ≤ max T 0 := le_max_right _ _
        have hJ' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left J 0) hA)
          (Real.sqrt_nonneg Λ)
        have hT' := mul_le_mul (le_max_left T 0) (mul_le_mul_of_nonneg_left hq' hA)
          (mul_nonneg hA (Real.sqrt_nonneg _)) hTa
        have hD' := mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left T 0)
          (Real.rpow_nonneg hd.1.le (-(1 / 3) : ℝ))) (mul_le_mul_of_nonneg_left hp' hA)
          (mul_nonneg hA hp_nonneg) (mul_nonneg hTa (Real.rpow_nonneg hd.1.le (-(1 / 3) : ℝ)))
        exact add_le_add (add_le_add hJ' hT') hD'
      _ = _ := by dsimp only [L]; ring
  have hB := hbound.trans (mul_le_mul_of_nonneg_left hBr (by positivity))
  have hL : 0 ≤ L := by dsimp only [L]; positivity [hd.1]
  change X ≤ L ^ 2 * Λ * Y
  by_cases hx : X = 0
  · rw [hx]; positivity
  have hx' : 0 < √X := Real.sqrt_pos.2 (lt_of_le_of_ne hX (Ne.symm hx))
  have hB' : √X ≤ √Y * (L * √Λ) := by
    apply (le_of_mul_le_mul_left ?_ hx')
    rw [← pow_two,Real.sq_sqrt hX]
    exact hB.trans_eq (by ring)
  have hB'' := pow_le_pow_left₀ (Real.sqrt_nonneg X) hB' 2
  rw [Real.sq_sqrt hX,mul_pow,mul_pow,Real.sq_sqrt hY,Real.sq_sqrt (abs_nonneg _)] at hB''
  exact hB''.trans_eq (by ring)

end GPFilament.Projections

end
