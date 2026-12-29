/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakMultipliers
import GPFilament.Linear.LiftStaticRadialDirections
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube

/-! # The spatial derivative of the weak axial field in a centered chart -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem horizontal_matchingCutoff_zero {B : FilamentData} {t R : ℝ} {p : Q}
    (hg : inverseMetric B t p ≠ 0) :
    along (horizontal (B.e₁ · t) (B.e₂ · t)) (fun q ↦ matchingCutoff R q.2) p = 0 := by
  let f (z : ℝ) := Real.smoothTransition ((225-256*(z/R^2))/29)
  have hf : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const _)) |>.div_const _)
  have he : (fun q : Q ↦ matchingCutoff R q.2) = fun q ↦ f (‖q.2‖^2) := by
    funext q
    unfold matchingCutoff f
    rw [div_pow]
  have hz := along_tangentDirection_radial (B := B) (t := t) (p := p) (hf.differentiable (by simp) _)
  rw [← he] at hz
  change (fderiv ℝ (fun q ↦ matchingCutoff R q.2) p) (inverseMetric B t p • horizontal (B.e₁ · t) (B.e₂ · t) p) = 0 at hz
  rw [map_smul,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hg

/-- The factor left after differentiating the centered axial flux and fixing the base-point phase. -/
def centeredWeakRate (B : FilamentData) (t : ℝ) (i : Fin 2) (p q : Q) : ℂ :=
  derivWithin (centeredWeakFlux B i p q) (Icc 0 B.T) t-
    weakMultiplier B t p q*centeredWeakFlux B i p q t

set_option maxHeartbeats 850000 in
theorem weakAxialSource_local_eq {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (i : Fin 2)
    {p q : Q} (hp : p.2 ∈ ball 0 B.R) (hq : q.2 ∈ ball 0 B.R)
    (hD : DifferentiableWithinAt ℝ (centeredWeakFlux B i p q) (Icc 0 B.T) t) :
    weakAxialSource B t i q = pointPhase B p t*
      ((matchingCutoff B.R q.2*liftCutoff B q:ℝ):ℂ)*centeredWeakRate B t i p q := by
  let S := Icc 0 B.T
  let F := centeredWeakFlux B i p q
  let z := pointPhase B p
  let χ := liftCutoff B q
  let χ₀ := matchingCutoff B.R q.2
  let x := B.point t q.1 q.2
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hρ : p.2 ∈ ball 0 (8*B.d/B.ε) := by
    rw [LiftGeometry.radius_eq]
    exact ball_subset_ball (by linarith [LiftGeometry.radius_pos Ht.toIsMovingTube]) hp
  have hmap : MapsTo (fun r : ℝ ↦ (p,r)) S ((univ ×ˢ ball (0:ℝ²) (8*B.d/B.ε)) ×ˢ S) :=
    fun r hr ↦ ⟨⟨mem_univ _,hρ⟩,hr⟩
  have hΘ : DifferentiableWithinAt ℝ (B.Θ p.1 p.2) S t := by
    have hs : ContDiffOn ℝ ∞ (B.Θ p.1 p.2) S := Ht.tubeSmooth.1.comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hmap
    exact (hs t ht).differentiableWithinAt (by simp)
  have hz : HasDerivWithinAt z (z t*(Complex.I*(chartPhaseRate B p.1 p.2 t:ℂ))) S t :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t hΘ.hasDerivWithinAt).const_mul Complex.I).cexp
  have heq : EqOn (weakAxialPath B i q) (fun r ↦ z r*((χ:ℂ)*F r)) S := fun r hr ↦ by
    have h := centered_weak_flux_eq (H r hr) hp hq i
    simpa only [z,χ,F,Complex.real_smul] using h
  have hd := ((hz.mul (hD.hasDerivWithinAt.const_mul (χ:ℂ))).congr heq (heq ht)).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hθ : B.θ x t = chartPhaseRate B q.1 q.2 t := (Ht.material t ht q.1 q.2 hq).2
  unfold weakAxialSource weakAxialField centeredWeakRate weakMultiplier
  change (χ₀:ℂ)*(derivWithin (weakAxialPath B i q) S t-
    (((fieldDivergence (B.Y · t) x/2:ℝ):ℂ)+Complex.I*(B.θ x t:ℂ))*weakAxialPath B i q t) = _
  rw [hd,heq ht,hθ]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul]
  change _ = z t*((χ₀:ℂ)*(χ:ℂ))*_
  ring

end GPFilament.LiftRate

end
