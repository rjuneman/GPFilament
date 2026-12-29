/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateFrameSource
public import GPFilament.Linear.StaticLiftSpatialIdentity
import GPFilament.Linear.LiftStaticLongDifference
import GPFilament.Linear.LiftStaticCommutator
import GPFilament.Linear.LiftTube

/-! # The quotient in the longitudinal correction after removing the regular phase -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open LiftStatic LiftSize StaticLift

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem along_const_mul {X : Q → Q} {f : Q → ℂ} {p : Q}
    (hf : DifferentiableAt ℝ f p) (z : ℂ) :
    along X (fun q ↦ z*f q) p = z*along X f p := by
  unfold along
  rw [(hf.hasFDerivAt.const_mul z).fderiv]
  rfl

theorem along_div_complex {X : Q → Q} {f g : Q → ℂ} {p : Q}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hn : g p ≠ 0) :
    along X (fun q ↦ f q/g q) p = along X f p*(g p)⁻¹-f p*along X g p*((g p)⁻¹)^2 := by
  have hinv := ((hasFDerivAt_inv hn).restrictScalars ℝ).comp p hg.hasFDerivAt
  have hh := (hf.hasFDerivAt.mul hinv).fderiv
  unfold along
  simp only [div_eq_mul_inv]
  change fderiv ℝ (f * ((fun z : ℂ ↦ z⁻¹) ∘ g)) p (X p) = _
  rw [hh]
  change f p * ((fderiv ℝ g p (X p)) * (-(g p^2)⁻¹))+(g p)⁻¹ * fderiv ℝ f p (X p) = _
  rw [inv_pow]
  ring

set_option maxHeartbeats 550000 in
theorem centered_correction_formula {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : p.2 ∈ ball 0 B.R) (i : Fin 2) (hn : B.V (B.point t p.1 p.2) t ≠ 0) :
    let V := (B.V · t) ∘ uncurry (B.point t)
    let T := tangentDirection B t
    let F := (centeredField B p · t)
    let N := vertical (e i)
    let g := along N F
    let v := (F p)⁻¹
    let l := along T F p
    let b := g p*v
    let db := along T g p*v-g p*l*v^2
    longitudinalCorrection T V (basisLift B t i) p/pointPhase B p t =
      (liftCutoff B p : ℂ)*(-(along T (along T F) p)*b-
        2*Complex.I*((l*v).im:ℂ)*F p*db) := by
  intro V T F N g v l b db
  let z := pointPhase B p t
  let q (x : Q) := basisLift B t i x/V x
  let ψ := liftCutoff B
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
  have hf := hF.differentiableAt (by simp)
  have hg := (along_smooth (X := N) contDiffAt_const hF).differentiableAt (by simp)
  have hV : V =ᶠ[𝓝 p] fun x ↦ z*F x := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp')] with x hx
    exact centeredField_chart_eq H ht hx
  have hz : z ≠ 0 := pointPhase_ne_zero B p t
  have hnF : F p ≠ 0 := by
    have h : V p ≠ 0 := hn
    rw [hV.eq_of_nhds,mul_ne_zero_iff] at h
    exact h.2
  have hAlong (X : Q → Q) : along X V =ᶠ[𝓝 p] fun x ↦ z*along X F x := by
    filter_upwards [hV.eventuallyEq_nhds,(hF.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)] with x hx hh
    rw [along_congr_nhds hx,along_const_mul (hh.differentiableAt (by simp))]
  have hl : along T V p = z*l := (hAlong T).eq_of_nhds
  have hLL : along T (along T V) p = z*along T (along T F) p := by
    rw [along_congr_nhds (hAlong T),along_const_mul ((along_smooth hT hF).differentiableAt (by simp))]
  have hq : q =ᶠ[𝓝 p] fun x ↦ ψ x • (g x/F x) := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp),hV,hAlong N,
      hF.continuousAt.eventually_ne hnF] with x hx hVx hNx hFx
    unfold q
    rw [basisLift_normal H i hx]
    change (ψ x • along N V x)/V x = _
    rw [hNx,hVx]
    simp only [Complex.real_smul]
    field_simp [hz,hFx]
    rfl
  have hqD : DifferentiableAt ℝ (fun x ↦ g x/F x) p := by
    have hi := ((hasFDerivAt_inv hnF).restrictScalars ℝ).comp p hf.hasFDerivAt
    simp only [div_eq_mul_inv]
    exact (hg.hasFDerivAt.mul hi).differentiableAt
  have hD : along T q p = ψ p • db := by
    rw [along_congr_nhds hq,along_smul ((liftCutoff_smooth B).differentiable (by simp) p)
      hqD,along_tangent_liftCutoff,zero_smul,add_zero,along_div_complex hg hf hnF]
  have hq₀ : q p = ψ p • b := by rw [hq.eq_of_nhds,div_eq_mul_inv]
  change (-(along T (along T V) p)*q p-2*Complex.I*((along T V p/V p).im:ℂ)*V p*along T q p)/z = _
  rw [hLL,hq₀,hl,hV.eq_of_nhds,hD,mul_div_mul_left _ _ hz,div_eq_mul_inv]
  simp only [Complex.real_smul]
  field_simp [hz]
  dsimp only [ψ,v]
  ring_nf

end GPFilament.LiftRate

end
