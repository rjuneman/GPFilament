/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticPairing
import GPFilament.Linear.RegionalCoreEnergy

/-! # Combining continuous source estimates in the lift form -/

@[expose] public noncomputable section

open Set Metric MeasureTheory
open scoped InnerProductSpace

namespace GPFilament.LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem HasSourceEnvelope.weaken {B t G a k p q k' p' q'}
    (h : HasSourceEnvelope B t G a k p q)
    (hk : k ≤ k') (hp : ∀ r ∈ Icc 1 B.R, p r ≤ p' r)
    (hq : ∀ r ∈ Icc 1 B.R, q r ≤ q' r)
    (hp' : ContinuousOn p' (Icc 1 B.R)) (hq' : ContinuousOn q' (Icc 1 B.R))
    (hr₁ : 1 ≤ 2 * B.r₁) :
    HasSourceEnvelope B t G a k' p' q' where
  coreSize_nonneg := h.coreSize_nonneg.trans hk
  continuous := h.continuous
  phase_continuous := hp'
  amplitude_continuous := hq'
  radial_nonneg r hr := ⟨(h.radial_nonneg r hr).1.trans (hp r hr),
    (h.radial_nonneg r hr).2.trans (hq r hr)⟩
  core s y hy := (h.core s y hy).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  exterior s y hy hR :=
    let hr := ⟨hr₁.trans hy,hR⟩
    ⟨(h.exterior s y hy hR).1.trans (mul_le_mul_of_nonneg_right (hp _ hr) (norm_nonneg _)),
      (h.exterior s y hy hR).2.trans (mul_le_mul_of_nonneg_right (hq _ hr) (norm_nonneg _))⟩

theorem sourcePairing_congr_add {B : FilamentData} {t : ℝ} {F G H : ℝ → ℝ² → ℂ}
    {u : ℝ³ → ℂ} (hG : ContinuousOn (fun p : ℝ × ℝ² ↦ G p.1 p.2)
      (univ ×ˢ closedBall 0 B.R))
    (hH : ContinuousOn (fun p : ℝ × ℝ² ↦ H p.1 p.2) (univ ×ˢ closedBall 0 B.R))
    (hu : Continuous u) (hx : Continuous (Function.uncurry (B.point t)))
    (hL : 0 ≤ B.L) (he : ∀ s y, y ∈ ball 0 B.R → F s y = G s y + H s y) :
    sourcePairing B t F u = sourcePairing B t G u + sourcePairing B t H u := by
  let D := ball (0 : ℝ²) B.R
  let Bg (s : ℝ) (y : ℝ²) := ⟪G s y,u (B.point t s y)⟫_ℝ
  let Bh (s : ℝ) (y : ℝ²) := ⟪H s y,u (B.point t s y)⟫_ℝ
  have hcG : ContinuousOn (Function.uncurry Bg) (univ ×ˢ closedBall 0 B.R) :=
    hG.inner (hu.comp hx).continuousOn
  have hcH : ContinuousOn (Function.uncurry Bh) (univ ×ˢ closedBall 0 B.R) :=
    hH.inner (hu.comp hx).continuousOn
  have hi {b : ℝ → ℝ² → ℝ}
      (hc : ContinuousOn (Function.uncurry b) (univ ×ˢ closedBall 0 B.R)) (s : ℝ) :
      IntegrableOn (b s) D :=
    ((hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy ↦ ⟨mem_univ _,hy⟩)).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hI {b : ℝ → ℝ² → ℝ}
      (hc : ContinuousOn (Function.uncurry b) (univ ×ˢ closedBall 0 B.R)) :
      IntervalIntegrable (fun s : ℝ ↦ ∫ y in D, b s y) volume 0 B.L := by
    have hcut : uIoc 0 B.L ×ˢ D ⊆ Icc 0 B.L ×ˢ closedBall (0 : ℝ²) B.R :=
      prod_mono (by rw [uIoc_of_le hL]; exact Ioc_subset_Icc_self) ball_subset_closedBall
    have hc' := hc.mono (prod_mono (subset_univ (Icc 0 B.L))
      (subset_rfl : closedBall (0 : ℝ²) B.R ⊆ _))
    exact Regional.intervalIntegrable_nested measurableSet_ball ((hc'.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set hcut)
  have heq : ∀ s, (∫ y in D, ⟪F s y,u (B.point t s y)⟫_ℝ) =
      (∫ y in D, Bg s y) + ∫ y in D, Bh s y := by
    intro s
    rw [← integral_add (hi hcG s) (hi hcH s)]
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    change ⟪F s y,u (B.point t s y)⟫_ℝ = Bg s y + Bh s y
    rw [he s y hy,inner_add_left]
  unfold sourcePairing
  rw [show (fun s ↦ ∫ y in D, ⟪F s y,u (B.point t s y)⟫_ℝ) = _ from funext heq,
    intervalIntegral.integral_add (hI hcG) (hI hcH),mul_add]

end GPFilament.LiftStatic

end
