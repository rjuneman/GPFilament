/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateSlab
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftTimeSupport
import GPFilament.Linear.LiftChart

/-! # The common tube support after two material derivatives -/

@[expose] public noncomputable section

open Set Metric Function Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace Interval

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- A strict distance margin from the moving axis persists for nearby times. -/
theorem eventually_dist_ge {K B} (H : IsMovingTube K B) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (x : ℝ³) {r : ℝ} (hr : r < B.dist t x) :
    ∀ᶠ τ in 𝓝[Icc 0 B.T] t, r ≤ B.dist τ x := by
  let e := (B.dist t x-r)/2
  have he : 0 < e := by dsimp only [e]; linarith
  have hcurve := (LiftGeometry.curve_smooth H).continuousOn
  have hcont : ContinuousOn (uncurry fun (s τ : ℝ) ↦ B.curve τ s) (Icc 0 B.L ×ˢ Icc 0 B.T) :=
    hcurve.mono (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  obtain ⟨d,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu e he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hd)] with τ hτ hn
  unfold FilamentData.dist
  apply (le_infDist (range_nonempty _)).mpr
  rintro z ⟨s,rfl⟩
  obtain ⟨s',hs',heq⟩ := (H.tubes τ hτ).periodic.1.exists_mem_Ico₀ H.positive.1 s
  rw [heq]
  have hs₀ := Ico_subset_Icc_self hs'
  have hclose : dist (B.curve τ s') (B.curve t s') < e :=
    hδ (s',τ) ⟨hs₀,hτ⟩ (s',t) ⟨hs₀,ht⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact hn)
  have h₁ := infDist_le_dist_of_mem (x := x) (y := B.curve t s') (mem_range_self s')
  have h₂ := dist_triangle x (B.curve τ s') (B.curve t s')
  change B.dist t x ≤ _ at h₁
  dsimp only [e] at hclose
  linarith only [hclose,h₁,h₂,hr]

theorem movingDeriv_zero_of_dist {K B} (H : IsMovingTube K B) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {f : ℝ³ → ℝ → ℂ} {r : ℝ} (hz : ∀ τ ∈ Icc 0 B.T, ∀ x, r ≤ B.dist τ x → f x τ = 0)
    {x : ℝ³} (hx : r < B.dist t x) : movingDeriv B.T B.Y B.θ f x t = 0 := by
  have hS : Continuous (B.dist t) := Metric.continuous_infDist_pt _
  have hsp : (f · t) =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hS.continuousAt.eventually (Ioi_mem_nhds hx)] with z hz'
    exact hz t ht z (le_of_lt hz')
  have htime : f x =ᶠ[𝓝[Icc 0 B.T] t] fun _ ↦ 0 := by
    filter_upwards [self_mem_nhdsWithin,eventually_dist_ge H ht x hx] with τ hτ hnear
    exact hz τ hτ x hnear
  unfold movingDeriv transport
  rw [htime.derivWithin_eq (htime.self_of_nhdsWithin ht),hsp.fderiv_eq]
  simp [hsp.eq_of_nhds]

theorem second_material_lift_zero {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (hp : Periodic a B.L) {x : ℝ³} (hx : B.R ≤ B.dist t x) :
    movingDeriv B.T B.Y B.θ (timeLift B a) x t = 0 := by
  have hR := LiftGeometry.radius_pos (H t ht).toIsMovingTube
  have h₁ : ∀ τ ∈ Icc 0 B.T, ∀ q : ℝ³, B.R/2 ≤ B.dist τ q → timeLift B a q τ = 0 := by
    intro τ hτ q hq
    unfold timeLift
    apply movingDeriv_zero_of_dist (H τ hτ).toIsMovingTube hτ
      (r := 15/64*B.R) (fun u hu z hz ↦ ((lift_tube (H u hu).toIsMovingTube hu hp).2 z hz).2)
    linarith only [hq,hR]
  exact movingDeriv_zero_of_dist (H t ht).toIsMovingTube ht h₁ (by linarith only [hx,hR])

end GPFilament.LiftRate

end
