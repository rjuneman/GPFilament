/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.RegionalDisc
import GPFilament.Linear.RegionalDiscEnergyAlgebra
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftEnergyMass
import GPFilament.Linear.Lift
import GPFilament.Linear.LiftTube

/-! # The transverse energy before and after the core projection -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function Filter
open scoped ContDiff Topology

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem splitEnergy_integrable_slice {w K B t} (hw : IsVortexProfile w)
    (H : IsStaticBackground w K B t) (hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hR : R₀ ≤ B.R)
    (hI : ∀ {R : ℝ}, R₀ ≤ R → ∀ {Z : ℝ × ℝ² → ℂ}, ContDiff ℝ ∞ Z → ∀ L ≥ 0,
      IntervalIntegrable (fun s ↦ splitEnergy w R (fun y ↦ Z (s,y))) volume 0 L)
    {h : ℝ³ → ℂ} (hh : ContDiff ℝ ∞ h) :
    IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L := by
  obtain ⟨Z,hZ,hZE⟩ := Regional.extend_reduced H hw hmod hh
  have he : (fun s ↦ splitEnergy w B.R (fun y ↦ Z (s,y))) =
      fun s ↦ splitEnergy w B.R (B.reduced t w h s) :=
    funext fun s ↦ DiscPhase.splitEnergy_agree (hR₀.trans_le hR) (hZE s)
  rw [← he]
  exact hI hR hZ B.L H.scales.1.le

theorem transverseEnergy_add_lift {w : ℝ → ℝ} (hw : IsVortexProfile w) :
    ∃ R₀ > 0, ∀ {K P B μ t}, IsLiftBackground w K P B μ t → R₀ ≤ B.R →
      B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 →
      ∀ {u : ℝ³ → ℂ}, ContDiff ℝ ∞ u → ∀ {β : ℝ → ℝ²}, Periodic β B.L →
        ContDiff ℝ ∞ (B.lift t β) →
        B.transverseEnergy t w (fun x ↦ u x + B.lift t β x) ≤
          2 * B.transverseEnergy t w u + 2 * B.transverseEnergy t w (B.lift t β) := by
  obtain ⟨R₀,hR₀,hI⟩ := Regional.splitEnergy_integrable hw
  refine ⟨R₀,hR₀,?_⟩
  intro K P B μ t H hR hmod u hu β hβ hk
  let k := B.lift t β
  let h (x : ℝ³) := u x + k x
  have ht := H.scales.2.2.2.2.2.2.2.2
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hR' := hR₀.trans_le hR
  obtain ⟨U,hU,hUE⟩ := Regional.extend_reduced Hs hw hmod hu
  obtain ⟨Z,hZ,hZE⟩ := Regional.extend_reduced Hs hw hmod hk
  have hpoint (s : ℝ) : splitEnergy w B.R (B.reduced t w h s) ≤
      2 * splitEnergy w B.R (B.reduced t w u s) + 2 * splitEnergy w B.R (B.reduced t w k s) := by
    let Uₛ (y : ℝ²) := U (s,y)
    let Zₛ (y : ℝ²) := Z (s,y)
    have hUs : ContDiff ℝ 1 Uₛ := (hU.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have hZs : ContDiff ℝ 1 Zₛ := (hZ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have he : EqOn (Uₛ + Zₛ) (B.reduced t w h s) (closedBall 0 B.R) := by
      intro y hy
      change U (s,y) + Z (s,y) = _
      have hU' : U (s,y) = B.reduced t w u s y := hUE s hy
      have hZ' : Z (s,y) = B.reduced t w k s y := hZE s hy
      rw [hU',hZ']
      unfold FilamentData.reduced h
      rw [mul_add]
    rw [← DiscPhase.splitEnergy_agree hR' he,
      ← DiscPhase.splitEnergy_agree hR' (hUE s),← DiscPhase.splitEnergy_agree hR' (hZE s)]
    exact (le_add_of_nonneg_right (DiscPhase.splitEnergy_nonneg w (Uₛ - Zₛ) hR'.le)).trans_eq
      (Regional.splitEnergy_pair hw hUs hZs hR')
  have hi {f : ℝ³ → ℂ} (hf : ContDiff ℝ ∞ f) :=
    splitEnergy_integrable_slice hw Hs hmod hR₀ hR hI hf
  have htime := intervalIntegral.integral_mono_on H.scales.1.le (hi (hu.add hk))
    (((hi hu).const_mul 2).add ((hi hk).const_mul 2)) (fun s _ ↦ hpoint s)
  have hext :
      (∫ x in {x | B.R ≤ B.dist t x}, ‖B.V x t‖ ^ 2 *
        (‖fderiv ℝ (quotient (B.V · t) h) x‖ ^ 2 + ‖B.V x t‖ ^ 2 * (quotient (B.V · t) h x).im ^ 2)) =
      (∫ x in {x | B.R ≤ B.dist t x}, ‖B.V x t‖ ^ 2 *
        (‖fderiv ℝ (quotient (B.V · t) u) x‖ ^ 2 + ‖B.V x t‖ ^ 2 * (quotient (B.V · t) u x).im ^ 2)) := by
    apply setIntegral_congr_fun (measurableSet_le measurable_const (Metric.continuous_infDist_pt _).measurable)
    intro x hx
    have hh : quotient (B.V · t) h =ᶠ[𝓝 x] quotient (B.V · t) u := by
      change B.R ≤ B.dist t x at hx
      have hRpos := LiftGeometry.radius_pos H.toIsMovingTube
      have hn : ∀ᶠ z in 𝓝 x, 15 / 64 * B.R < B.dist t z :=
        (show Continuous (B.dist t) from Metric.continuous_infDist_pt _).continuousAt.eventually
          (Ioi_mem_nhds (show 15 / 64 * B.R < B.dist t x by linarith))
      filter_upwards [hn] with z hz
      simp only [quotient,h,k,((lift_tube H.toIsMovingTube ht hβ).2 z hz.le).2,add_zero]
    simp only [hh.fderiv_eq,hh.eq_of_nhds]
  have hpos := inv_nonneg.mpr H.scales.2.2.2.1.le
  change B.transverseEnergy t w h ≤ _
  rw [lift_transverseEnergy_eq_disc H.toIsMovingTube ht hβ]
  unfold FilamentData.transverseEnergy
  rw [hext]
  have hE := mul_le_mul_of_nonneg_left htime hpos
  rw [intervalIntegral.integral_add ((hi hu).const_mul 2) ((hi hk).const_mul 2),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hE
  have hP : 0 ≤ ∫ x in {x | B.R ≤ B.dist t x},
      ‖B.V x t‖ ^ 2 * (‖fderiv ℝ (quotient (B.V · t) u) x‖ ^ 2 +
        ‖B.V x t‖ ^ 2 * (quotient (B.V · t) u x).im ^ 2) := integral_nonneg (fun _ ↦ by positivity)
  linarith only [hE,hP]

end GPFilament.Projections

end
