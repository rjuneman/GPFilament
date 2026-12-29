/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCorrectionFormula
public import GPFilament.Linear.LiftRateTransverseSplit
import GPFilament.Linear.LiftTube

/-! # The transverse basis source in the centered chart -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftStatic LiftSize StaticLift

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem along_const_mul_nhds {p : Q} {X : Q → Q} {f g : Q → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ ∞ f p) (h : g =ᶠ[𝓝 p] fun x ↦ z*f x) :
    along X g =ᶠ[𝓝 p] fun x ↦ z*along X f x := by
  filter_upwards [h.eventuallyEq_nhds,(hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)] with x hx hd
  rw [along_congr_nhds hx,along_const_mul (hd.differentiableAt (by simp))]

/-- The basis source without its constant phase at the tube evaluation point. -/
def centeredBasisSource (B : FilamentData) (i : Fin 2) (p : Q) (t : ℝ) : ℂ :=
  transverseComm B t (fun _ ↦ e i) p/pointPhase B p t

set_option maxHeartbeats 650000 in
theorem centered_basis_source_formula {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : p.2 ∈ ball 0 B.R) (i : Fin 2) :
    let F := (centeredField B p · t)
    let T := tangentDirection B t
    let N := vertical (e i)
    let G := curvatureDirection B t
    let z := pointPhase B p t
    centeredBasisSource B i p t = (liftCutoff B p : ℂ)*
      (along (directionBracket N G) F p+along N (along T (along T F)) p)-
      StaticLift.liftCutoffError B t (along N F) p+
      (B.cut ‖p.2‖ : ℂ)*longitudinalCorrection T ((B.V · t) ∘ uncurry (B.point t)) (basisLift B t i) p/z+
      centeredFrameSource B i p t := by
  intro F T N G z
  let V := (B.V · t) ∘ uncurry (B.point t)
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hpR := (mem_ball_zero_iff.mp hp).trans hR
  have hp' : p.2 ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr (by rwa [← Regional.radius])
  have hT : ContDiffAt ℝ ∞ T p :=
    (smoothTangentDirection_smooth Hs).contDiffAt.congr_of_eventuallyEq (tangentDirection_eq_nhds Hs hpR).symm
  have hF : ContDiffAt ℝ ∞ F p := by
    have h := (centeredField_smooth H hp').comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq ↦ ⟨hq,ht⟩)
    exact (h p ⟨mem_univ _,hp'⟩).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hp'⟩)
  have hV : V =ᶠ[𝓝 p] fun x ↦ z*F x := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp')] with x hx
    exact centeredField_chart_eq H ht hx
  have hN : ContDiffAt ℝ ∞ N p := contDiffAt_const
  have hFₙ := along_smooth hN hF
  have hVₙ := along_const_mul_nhds (X := N) hF hV
  have h₀ : along (directionBracket N G) V p = z*along (directionBracket N G) F p :=
    (along_const_mul_nhds hF hV).eq_of_nhds
  have h₁ : along N (along T (along T V)) p = z*along N (along T (along T F)) p :=
    (along_const_mul_nhds (along_smooth hT (along_smooth hT hF))
      (along_const_mul_nhds (along_smooth hT hF) (along_const_mul_nhds hF hV))).eq_of_nhds
  have h₂ : StaticLift.liftCutoffError B t (along N V) p = z*StaticLift.liftCutoffError B t (along N F) p := by
    unfold StaticLift.liftCutoffError
    dsimp only
    rw [Fin.sum_univ_two,Fin.sum_univ_two,hVₙ.eq_of_nhds,
      (along_const_mul_nhds (X := vertical (e 0)) hFₙ hVₙ).eq_of_nhds,
      (along_const_mul_nhds (X := vertical (e 1)) hFₙ hVₙ).eq_of_nhds]
    ring
  have he := transverseComm_basis_eq H i (s := p.1) hp
  have h := basis_spatial_commutator H i hp
  change transverseComm B t (fun _ ↦ e i) p = basisSpatialSource B t i p+basisFrameSource B t i p at he
  change basisSpatialSource B t i p = liftCutoff B p •
    (along (directionBracket N G) V p+along N (along T (along T V)) p)-
      StaticLift.liftCutoffError B t (along N V) p+(B.cut ‖p.2‖:ℂ)*longitudinalCorrection T V (basisLift B t i) p at h
  unfold centeredBasisSource centeredFrameSource
  rw [he,h,h₀,h₁,h₂]
  have hz : z ≠ 0 := pointPhase_ne_zero B p t
  change _/z = _ + basisFrameSource B t i p/z
  simp only [Complex.real_smul]
  field_simp [hz]
  dsimp only [V]

end GPFilament.LiftRate

end
