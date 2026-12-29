/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.SolidAngleFamily

/-! # Smoothness and differentiation of the solid-angle phase -/

@[expose] public noncomputable section

open MeasureTheory Set Function Filter
open scoped ContDiff InnerProductSpace Matrix Laplacian Topology

namespace GPFilament

open SolidAngle

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

set_option maxHeartbeats 600000 in
/-- P1 (Lemma 3.1 and `phasetexact`): the phase is smooth in the point and in the parameters. Its derivative in the point is the Biot–Savart field,
and its derivative in the parameters is the integral `loopPhaseRate` for the velocity of the curve. -/
theorem solid_angle_phase {L : ℝ} (hL : 0 < L) {K : Set P} (hconv : Convex ℝ K) (hK : UniqueDiffOn ℝ K) {γ : ℝ → P → ℝ³} (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (hp : ∀ v ∈ K, Periodic (γ · v) L) :
    ContDiffOn ℝ ∞ (fun p : ℝ³ × P ↦ loopPhase L (γ · p.2) p.1) (curveExterior K γ) ∧
      ∀ p ∈ curveExterior K γ, ‖loopPhase L (γ · p.2) p.1‖ = 1 ∧ ∀ w : ℝ³ × P,
        fderivWithin ℝ (fun p : ℝ³ × P ↦ loopPhase L (γ · p.2) p.1) (curveExterior K γ) p w =
          Complex.I * ((⟪loopBiotSavart L (γ · p.2) p.1, w.1⟫_ℝ + loopPhaseRate L (γ · p.2) (fun s ↦ fderivWithin ℝ (γ s) K p.2 w.2) p.1 : ℝ) : ℂ)
            * loopPhase L (γ · p.2) p.1 := by
  constructor
  · intro p hpExt
    have hpK := hpExt.1
    obtain ⟨e,he⟩ := exists_freeRay hL (smooth_slice hγ hpK) (hp p.2 hpK) hpExt.2
    obtain ⟨U,hU,hpU,hr⟩ := ray_neighborhood hL hγ hp hpK he
    let V := (univ ×ˢ K) ∩ U
    have hpV : p ∈ V := ⟨⟨mem_univ _,hpK⟩,hpU⟩
    have hset : V =ᶠ[𝓝 p] curveExterior K γ := by
      filter_upwards [hU.mem_nhds hpU] with q hq
      exact ⟨fun hv ↦ ray_neighborhood_exterior hr hv,fun hx ↦ ⟨⟨mem_univ _,hx.1⟩,hq⟩⟩
    have H := (rayPhase_family hL hconv hK hγ hp hU hr).1
    have hloc : ContDiffOn ℝ ∞ (fun q : ℝ³ × P ↦ Complex.exp (Complex.I * (rayPhase L (γ · q.2) e q.1 : ℂ))) V :=
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn H)).cexp
    exact ((hloc p hpV).congr (fun q hq ↦ loopPhase_eq hL (smooth_slice hγ hq.1.2) (hp q.2 hq.1.2) (hr q hq))
      (loopPhase_eq hL (smooth_slice hγ hpK) (hp p.2 hpK) he)).congr_set hset
  · intro p hpExt
    have hpK := hpExt.1
    obtain ⟨e,he⟩ := exists_freeRay hL (smooth_slice hγ hpK) (hp p.2 hpK) hpExt.2
    have hpEq := loopPhase_eq hL (smooth_slice hγ hpK) (hp p.2 hpK) he
    refine ⟨by rw [hpEq,Complex.norm_exp_I_mul_ofReal],fun w ↦ ?_⟩
    obtain ⟨U,hU,hpU,hr⟩ := ray_neighborhood hL hγ hp hpK he
    let V := (univ ×ˢ K) ∩ U
    have hpV : p ∈ V := ⟨⟨mem_univ _,hpK⟩,hpU⟩
    have hV : UniqueDiffOn ℝ V := (uniqueDiffOn_univ.prod hK).inter hU
    have hset : curveExterior K γ =ᶠ[𝓝 p] V := by
      filter_upwards [hU.mem_nhds hpU] with q hq
      exact ⟨fun hx ↦ ⟨⟨mem_univ _,hx.1⟩,hq⟩,fun hv ↦ ray_neighborhood_exterior hr hv⟩
    have H := rayPhase_family hL hconv hK hγ hp hU hr
    let F (q : ℝ³ × P) := rayPhase L (γ · q.2) e q.1
    have hF : HasFDerivWithinAt F (fderivWithin ℝ F V p) V p :=
      ((H.1 p hpV).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h := ((Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt p hF).const_mul Complex.I).cexp
    have H' := DFunLike.congr_fun (h.fderivWithin (hV p hpV)) w
    have hfun : Set.EqOn (fun q : ℝ³ × P ↦ loopPhase L (γ · q.2) q.1)
        (fun q : ℝ³ × P ↦ Complex.exp (Complex.I * (F q : ℂ))) V :=
      fun q hq ↦ loopPhase_eq hL (smooth_slice hγ hq.1.2) (hp q.2 hq.1.2) (hr q hq)
    rw [fderivWithin_congr_set hset,fderivWithin_congr hfun hpEq]
    change _ = Complex.exp (Complex.I * (F p : ℂ)) * (Complex.I * (fderivWithin ℝ F V p w : ℂ)) at H'
    rw [← hpEq, H.2 p hpV w, mul_comm (loopPhase L (γ · p.2) p.1)] at H'
    exact H'

namespace SolidAngle

/-- Composition along a smooth affine slice of the exterior. -/
theorem phase_affine_deriv {L : ℝ} (hL : 0 < L) {K : Set P} (hconv : Convex ℝ K) (hK : UniqueDiffOn ℝ K)
    {γ : ℝ → P → ℝ³} (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ K))
    (hper : ∀ v ∈ K, Periodic (γ · v) L) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : Set H} {y : H} {p : H → ℝ³ × P} {p' : H →L[ℝ] ℝ³ × P}
    (hpy : p y ∈ curveExterior K γ) (hpd : HasFDerivWithinAt p p' J y)
    (hpK : ∀ z ∈ J, (p z).2 ∈ K) :
    HasFDerivWithinAt (fun z ↦ loopPhase L (γ · (p z).2) (p z).1)
      ((fderivWithin ℝ (fun q : ℝ³ × P ↦ loopPhase L (γ · q.2) q.1) (curveExterior K γ) (p y)).comp p') J y := by
  obtain ⟨e,he⟩ := exists_freeRay hL (smooth_slice hγ hpy.1) (hper _ hpy.1) hpy.2
  obtain ⟨U,hU,hpU,hr⟩ := ray_neighborhood hL hγ hper hpy.1 he
  let V := J ∩ p ⁻¹' U
  have hm : p ⁻¹' U ∈ 𝓝[J] y := hpd.continuousWithinAt (hU.mem_nhds hpU)
  have hc := (solid_angle_phase hL hconv hK hγ hper).1 _ hpy
  have hVJ : V ⊆ J := inter_subset_left
  have H := (hc.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp y (hpd.mono hVJ)
    (fun z (hz : z ∈ V) ↦ ray_neighborhood_exterior hr ⟨⟨mem_univ _,hpK z hz.1⟩,hz.2⟩)
  exact (hasFDerivWithinAt_congr_set (mem_nhdsWithin_iff_eventuallyEqSet.mp hm).symm).mp H

end SolidAngle

/-- A family on a time interval: the time derivative of the phase at a fixed point. -/
theorem loopPhase_time {L T : ℝ} (hL : 0 < L) (hT : 0 < T) {γ : ℝ → ℝ → ℝ³} (hγ : ContDiffOn ℝ ∞ (uncurry γ) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (γ · t) L) {x : ℝ³} {t : ℝ} (ht : t ∈ Icc 0 T) (hx : ∀ s, x ≠ γ s t) :
    derivWithin (fun t ↦ loopPhase L (γ · t) x) (Icc 0 T) t =
      Complex.I * (loopPhaseRate L (γ · t) (fun s ↦ derivWithin (γ s) (Icc 0 T) t) x : ℂ) * loopPhase L (γ · t) x := by
  let A : ℝ →L[ℝ] ℝ³ × ℝ := ContinuousLinearMap.inr ℝ ℝ³ ℝ
  have hd : HasFDerivAt (fun τ : ℝ ↦ (x,τ)) A t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have hpy : (x,t) ∈ curveExterior (Icc 0 T) γ := ⟨ht,hx⟩
  have H := phase_affine_deriv hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ hp hpy hd.hasFDerivWithinAt
    (fun _ hz ↦ hz)
  have hf := (H.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hT t ht)
  rw [hf]
  change fderivWithin ℝ (fun q : ℝ³ × ℝ ↦ loopPhase L (γ · q.2) q.1) (curveExterior (Icc 0 T) γ)
    (x,t) (0,1) = _
  rw [(solid_angle_phase hL (convex_Icc 0 T) (uniqueDiffOn_Icc hT) hγ hp).2 (x,t) hpy |>.2 (0,1)]
  simp [derivWithin]

end GPFilament

end
