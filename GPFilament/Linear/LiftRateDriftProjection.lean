/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateBasisFormula
import GPFilament.Linear.LiftRateAxialCoefficients
import GPFilament.Linear.LiftRateRealLogBounds
import GPFilament.Linear.LiftRateRemainderDecay
import GPFilament.Linear.LiftRateRemainderTangential
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube

/-! # The real normal projection of the differentiated translation -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem centeredField_normal_log {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : p.2 ∈ ball 0 B.R) (a : ℝ²) :
    along (vertical a) (centeredField B p · t) p/centeredField B p p t =
      StaticLift.fieldNormalLog B t p.1 p.2 a := by
  let z := pointPhase B p t
  let F := (centeredField B p · t)
  let V := (B.V · t) ∘ uncurry (B.point t)
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hp' : p.2 ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr (by
    rw [LiftGeometry.radius_eq]
    linarith only [mem_ball_zero_iff.mp hp,LiftGeometry.radius_pos H.toIsMovingTube])
  have hF : ContDiffAt ℝ ∞ F p := by
    have h := (centeredField_smooth H hp').comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq ↦ ⟨hq,ht⟩)
    exact (h p ⟨mem_univ _,hp'⟩).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hp'⟩)
  have hV : V =ᶠ[𝓝 p] fun x ↦ z*F x := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp')] with x hx
    exact centeredField_chart_eq H ht hx
  have hN := (along_const_mul_nhds (X := vertical a) hF hV).eq_of_nhds
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hd := ((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).differentiable (by simp) p
  have h := along_vertical_eq (g := fun s y ↦ V (s,y)) (p := p) a hd
  change along (vertical a) V p = _ at h
  unfold StaticLift.fieldNormalLog
  change along (vertical a) F p/F p = (V p)⁻¹*fderiv ℝ (fun y ↦ V (p.1,y)) p.2 a
  rw [← h,hV.eq_of_nhds,hN,mul_comm ((z*F p)⁻¹),← div_eq_mul_inv,mul_div_mul_left _ _ (pointPhase_ne_zero B p t)]

set_option maxHeartbeats 1200000 in
/-- The time derivative of the centered field at the center of the chart has no regular phase rate. -/
theorem centered_exterior_value_rate {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (he₁ : B.ε ≤ 1) (hw : IsVortexProfile w) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hr : B.r₁ ≤ ‖y‖) (hy : y ∈ ball 0 B.R) :
    let p : Q := (s,y)
    ∃ z, HasDerivWithinAt (centeredField B p p) z (Icc 0 B.T) t ∧
      ‖z‖ ≤ 2*(K*(4*(P.factorial:ℝ)*Real.exp 1)+6)*B.ε := by
  intro p
  let S := Icc 0 B.T
  let M := K*(4*(P.factorial:ℝ)*Real.exp 1)+6
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR := (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  let Ω := {y : ℝ² | B.r₁/2 < ‖y‖ ∧ ‖y‖ < 8*B.d/B.ε}
  have hΩ : y ∈ Ω := ⟨by linarith only [hr,H.scales.2.2.2.2.2.1],hR⟩
  have hmap : MapsTo (fun r : ℝ ↦ ((s,y),r)) S ((univ ×ˢ Ω) ×ˢ S) := fun r hr ↦ ⟨⟨mem_univ s,hΩ⟩,hr⟩
  have hmap' : ContDiffOn ℝ ∞ (fun r : ℝ ↦ ((s,y),r)) S := (contDiff_const.prodMk contDiff_id).contDiffOn
  have hμs : ContDiffOn ℝ ∞ (μ s y) S := H.tubeSmooth.2.2.comp hmap' hmap
  have hμ := (hμs t ht).differentiableWithinAt (by simp)
  have hΦ := hμ.hasDerivWithinAt.cexp.const_mul (GLSolvability.vortex w y)
  have hEq (r : ℝ) (hr' : r ∈ S) : centeredField B p p r = GLSolvability.vortex w y*Complex.exp (μ s y r) := by
    have h := (H.tubeField r hr' s y (mem_ball_zero_iff.mpr hR)).2 hΩ.1
    unfold centeredField
    simp only [p,sub_self,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul]
    exact h
  refine ⟨_,hΦ.congr hEq (hEq t ht),?_⟩
  have hμB : ‖derivWithin (μ s y) S t‖ ≤ M*B.ε := by
    have h := exterior_modulus_rate_jet H hd he₁ (i := 0) (k := 0) (by decide) s hr (mem_ball_zero_iff.mp hy).le
    have h₀ := gram_jet_eval_le (F := μ) (T := B.T) (fun _ : Fin 0 ↦ (0:ℝ²)) (fun j ↦ Fin.elim0 j) 0 1 s y t
    have h₁ := h₀.trans h
    have heq : tubeJet B.T μ 0 0 1 s y t (fun _ : Fin 0 ↦ 0) = derivWithin (μ s y) S t := by
      have h := gram_hasDeriv_jet_t H.toIsMovingTube.positive.2.1
        ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
        hΩ H.tubeSmooth.2.2 ht s 0 (fun _ ↦ 0)
      simp only [gramJetValue_zero] at h
      exact (h.derivWithin (uniqueDiffOn_Icc H.toIsMovingTube.positive.2.1 t ht)).symm
    simpa only [heq,pow_zero,mul_one] using h₁
  have hv : ‖GLSolvability.vortex w y*Complex.exp (μ s y t)‖ ≤ 2 := by
    rw [← hEq t ht]
    have h := (remainder_outer_V hw H hd hm s hr hy).2
    change ‖B.V (B.point t p.1 p.2) t‖ ≤ 2 at h
    rw [centeredField_value H (p := p) (mem_ball_zero_iff.mpr hR),norm_mul] at h
    simpa only [pointPhase,Complex.norm_exp,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul] using h
  rw [← mul_assoc,norm_mul]
  exact (mul_le_mul hv hμB (norm_nonneg _) (by norm_num)).trans_eq (by unfold M; ring)

end GPFilament.LiftRate

end
