/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCenteredField
public import GPFilament.Linear.LiftRateAxialBound
import GPFilament.Linear.LiftRateMaterialJets
import GPFilament.Linear.StaticLiftPhaseRecovery

/-! # The spatial jets of the physical field in a gauge fixed at the evaluation point -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open StaticLift LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

/-- Put the value of the regular phase at the fixed point outside the spatial derivatives. -/
def centeredField (B : FilamentData) (p : Q) (z : Q) (r : ℝ) : ℂ :=
  Complex.exp (Complex.I*((B.Θ z.1 z.2 r-B.Θ p.1 p.2 r : ℝ):ℂ))*B.v z.1 z.2 r

theorem centeredField_chart_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p z : Q} {r : ℝ} (hr : r ∈ Icc 0 B.T) (hz : z.2 ∈ ball 0 (8*B.d/B.ε)) :
    B.V (B.point r z.1 z.2) r = Complex.exp (Complex.I*(B.Θ p.1 p.2 r:ℂ))*centeredField B p z r := by
  rw [(H.tubeField r hr z.1 z.2 hz).1,centeredField,← mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem centeredField_smooth {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : p.2 ∈ ball 0 (8*B.d/B.ε)) :
    ContDiffOn ℝ ∞ (uncurry (centeredField B p)) ((univ ×ˢ ball 0 (8*B.d/B.ε)) ×ˢ Icc 0 B.T) := by
  let D : Set (Q × ℝ) := (univ ×ˢ ball (0:ℝ²) (8*B.d/B.ε)) ×ˢ Icc 0 B.T
  have hφ : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ B.Θ p.1 p.2 z.2) D := H.tubeSmooth.1.comp
    (contDiff_const.prodMk contDiff_snd).contDiffOn (fun z hz ↦ ⟨⟨mem_univ _,hp⟩,hz.2⟩)
  have h := Complex.ofRealCLM.contDiff.comp_contDiffOn (H.tubeSmooth.1.sub hφ)
  exact (Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul h)).mul H.tubeSmooth.2.1

theorem centeredField_time_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p z : Q} (hp : p.2 ∈ ball 0 (8*B.d/B.ε)) (hz : z.2 ∈ ball 0 (8*B.d/B.ε)) :
    let m (q : Q) := chartPhaseRate B q.1 q.2 t
    let S := Icc 0 B.T
    derivWithin (centeredField B p z) S t =
      Complex.exp (Complex.I*((B.Θ z.1 z.2 t-B.Θ p.1 p.2 t : ℝ):ℂ))*
        (derivWithin (B.v z.1 z.2) S t+Complex.I*(m z-m p)*B.v z.1 z.2 t) := by
  intro m S
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hΘ (q : Q) (hq : q.2 ∈ ball 0 (8*B.d/B.ε)) : HasDerivWithinAt (B.Θ q.1 q.2) (m q) S t :=
    (((H.tubeSmooth.1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun r hr ↦ ⟨⟨mem_univ _,hq⟩,hr⟩)) t ht).differentiableWithinAt (by simp)).hasDerivWithinAt
  have hf : ContDiffOn ℝ ∞ (B.v z.1 z.2) S := H.tubeSmooth.2.1.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun r hr ↦ ⟨⟨mem_univ _,hz⟩,hr⟩)
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t ((hΘ z hz).sub (hΘ p hp))).const_mul Complex.I
  have he := (h.cexp.mul ((hf.differentiableOn (by simp) t ht).hasDerivWithinAt)).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  change derivWithin (centeredField B p z) S t = _ at he
  rw [he]
  simp only [Function.comp_apply,Pi.sub_apply,Complex.ofRealCLM_apply,Complex.ofReal_sub]
  ring

set_option maxHeartbeats 650000 in
theorem centered_field_spatial_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y a : ℝ²), y ∈ ball 0 B.R → ‖a‖ ≤ 1 →
      StaticLift.FieldJet (centeredField B (s,y) · t) s y a C ∧
        StaticLift.FieldJet (fun z ↦ derivWithin (centeredField B (s,y) z) (Icc 0 B.T) t) s y a C := by
  obtain ⟨A,hA,hAB⟩ := StaticLift.axial_phase_second_bound hw K P d hd
  obtain ⟨D,hD,hDB⟩ := axial_phase_time_bound hw K P d hd
  obtain ⟨W,hW,hWB⟩ := vortex_scaled_jet hw
  let k := max 0 K
  let L := 4*((1+2*k)^3+12*k+A)
  let M := 4*((1+2*k)^3+8*k+D)
  let V₀ := 4*(1+2*k)^3
  let V₁ := 32*(k*(4*(P.factorial:ℝ)*Real.exp 1)+4)
  let V₂ := 32*(k*(4*(P.factorial:ℝ)*Real.exp 1)+6)
  have hL : 0 ≤ L := by dsimp only [L,k]; positivity
  have hV₁ : 0 ≤ V₁ := by dsimp only [V₁,k]; positivity
  obtain ⟨E,hE,hEB⟩ := FieldJet.exp_bound L hL
  obtain ⟨J,hJ,hJB⟩ := FieldJet.exp_bound V₁ hV₁
  let U₀ := W+V₀+8*W*J
  let U₁ := V₀+8*(8*W*J)*V₂
  let C := 8*E*(U₀+U₁+8*M*U₀)
  refine ⟨C,by dsimp only [C,U₀,U₁,V₀,V₂,M,k]; positivity,?_⟩
  intro B μ H t ht hBd he₁ hc hlog hs hm hpow s y a hy ha
  let p : Q := (s,y)
  let S := Icc 0 B.T
  let v (q : Q) := B.v q.1 q.2 t
  let v₁ (q : Q) := derivWithin (B.v q.1 q.2) S t
  let θ (q : Q) := B.Θ q.1 q.2 t
  let θ₁ (q : Q) := chartPhaseRate B q.1 q.2 t
  let w₀ (q : Q) := GLSolvability.vortex w q.2
  let μ₀ (q : Q) := μ q.1 q.2 t
  let μ₁ (q : Q) := derivWithin (μ q.1 q.2) S t
  let z (q : Q) := Complex.exp (Complex.I*((θ q-θ p : ℝ):ℂ))
  have Ht := H t ht
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hyR := (mem_ball_zero_iff.mp hy).le
  have hyU := mem_ball_zero_iff.mpr (gram_scaled_radius Ht hd₁ hyR).2
  have hD₀ : IsOpen ((univ : Set ℝ) ×ˢ ball (0:ℝ²) (8*B.d/B.ε)) := isOpen_univ.prod isOpen_ball
  have hp : p ∈ (univ : Set ℝ) ×ˢ ball (0:ℝ²) (8*B.d/B.ε) := ⟨mem_univ _,hyU⟩
  obtain ⟨hP,hN⟩ := phase_scaled_jet Ht hd' hs s hyR hA (hAB Ht hBd he₁ hc hm hs s y hyR) a ha
  have hNC : normalComponent a (fun q ↦ θ q-θ p) = normalComponent a θ := by
    funext q; unfold normalComponent; rw [fderiv_sub_const]
  have hΘ := (Ht.toIsRateBackground.toIsStaticBackground.smooth.1 p hp).contDiffAt (hD₀.mem_nhds hp)
  have hΦ : StaticLift.FieldJet (fun q ↦ ((θ q-θ p : ℝ):ℂ)) s y a L :=
    FieldJet.ofReal (hΘ.sub contDiffAt_const) hP (by rw [hNC]; exact hN)
  have hz : StaticLift.FieldJet z s y a E := by
    refine hEB ?_
    simpa only [Complex.norm_I,one_mul] using hΦ.constMul Complex.I
  have hAx := hDB H ht hBd he₁ hc hlog hs hm hpow s y hyR
  have hθ₁ : StaticLift.FieldJet (fun q ↦ Complex.I*((θ₁ q-θ₁ p : ℝ):ℂ)) s y a M := by
    simpa only [Complex.norm_I,one_mul] using
      (centered_phase_rate_scaled_jet Ht hd' hs s hyR hD hAx.1 hAx.2 a ha).constMul Complex.I
  have hw₀ : StaticLift.FieldJet w₀ s y a W := ⟨(hWB s y a ha).1,(hWB s y a ha).2⟩
  have hv : StaticLift.FieldJet v s y a U₀ ∧ StaticLift.FieldJet v₁ s y a U₁ := by
    rcases le_or_gt ‖y‖ (2*B.r₁) with hr | hr
    · obtain ⟨h₀,h₁⟩ := core_error_scaled_jet hw Ht hs s hr a ha
      have h : StaticLift.FieldJet (v-w₀) s y a V₀ := ⟨h₀,h₁⟩
      have heq : v =ᶠ[𝓝 (s,y)] w₀+(v-w₀) := Eventually.of_forall fun q ↦ by simp
      have h' := (hw₀.add h).congr_nhds heq
      exact ⟨h'.mono (le_add_of_nonneg_right (by positivity)),
        (core_dephased_rate_scaled_jet hw Ht hs s hr a ha).mono (le_add_of_nonneg_right (by positivity))⟩
    · have hR : B.r₁ ≤ ‖y‖ := by linarith only [hr,Ht.scales.2.2.2.2.2.1]
      have hyr : B.r₁/2 < ‖y‖ := by linarith only [hR,Ht.scales.2.2.2.2.2.1]
      obtain ⟨h₀,h₁⟩ := modulus_scaled_jet Ht hd₁ he₁ s hR hyR a ha
      have hμ : StaticLift.FieldJet μ₀ s y a V₁ := by
        refine ⟨?_,?_⟩
        · convert h₀ using 1; unfold V₁ k; ring
        · convert h₁ using 1; unfold V₁ k; ring
      have hnear : ∀ᶠ q : Q in 𝓝 p, q.2 ∈ ball (0:ℝ²) (8*B.d/B.ε) ∧ B.r₁/2 < ‖q.2‖ :=
        (continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hyU)).and
          (continuous_snd.continuousAt.eventually ((isOpen_lt continuous_const continuous_norm).mem_nhds hyr))
      have heq : v =ᶠ[𝓝 p] fun q ↦ w₀ q*Complex.exp (μ₀ q) := hnear.mono (fun q hq ↦
        (Ht.tubeField t ht q.1 q.2 hq.1).2 hq.2)
      have hv : StaticLift.FieldJet v s y a (8*W*J) := (hw₀.mul (hJB hμ)).congr_nhds heq
      obtain ⟨hm₀,hm₁⟩ := exterior_modulus_rate_scaled_jet Ht hd₁ he₁ s hR hyR a ha
      have hV₂ : 0 ≤ V₂ := by dsimp only [V₂,k]; positivity
      have hμ₁ : StaticLift.FieldJet μ₁ s y a V₂ := by
        have h : StaticLift.FieldJet μ₁ s y a (V₂*B.ε) := by
          refine ⟨?_,?_⟩
          · convert hm₀ using 1; unfold V₂ k; ring
          · convert hm₁ using 1; unfold V₂ k; ring
        exact h.mono (mul_le_of_le_one_right hV₂ he₁)
      have hrate : v₁ =ᶠ[𝓝 p] fun q ↦ v q*μ₁ q := by
        filter_upwards [hnear] with q hq
        let U := {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε}
        have hs : ContDiffOn ℝ ∞ (μ q.1 q.2) S := Ht.tubeSmooth.2.2.comp
          (contDiff_const.prodMk contDiff_id).contDiffOn (fun r hr ↦ ⟨⟨mem_univ _,hq.2,mem_ball_zero_iff.mp hq.1⟩,hr⟩)
        have he (r : ℝ) (hr : r ∈ S) : B.v q.1 q.2 r = w₀ q*Complex.exp (μ q.1 q.2 r) :=
          (Ht.tubeField r hr q.1 q.2 hq.1).2 hq.2
        have h := ((((hs.differentiableOn (by simp) t ht).hasDerivWithinAt).cexp.const_mul (w₀ q)).congr he
          (he t ht)).derivWithin (uniqueDiffOn_Icc Ht.toIsMovingTube.positive.2.1 t ht)
        change derivWithin (B.v q.1 q.2) S t = _
        rw [h,show v q = _ from he t ht,mul_assoc]
      exact ⟨hv.mono (le_add_of_nonneg_left (by positivity)),
        ((hv.mul hμ₁).congr_nhds hrate).mono (le_add_of_nonneg_left (by dsimp only [V₀,k]; positivity))⟩
  have h₀ : StaticLift.FieldJet (centeredField B p · t) s y a (8*E*U₀) := hz.mul hv.1
  have hE₁ := hz.mul (hv.2.add (hθ₁.mul hv.1))
  have hEq : (fun q ↦ derivWithin (centeredField B p q) S t) =ᶠ[𝓝 p]
      fun q ↦ z q*(v₁ q+(Complex.I*((θ₁ q-θ₁ p:ℝ):ℂ))*v q) := by
    filter_upwards [hD₀.mem_nhds hp] with q hq
    simpa only [z,v₁,θ,θ₁,v,Complex.ofReal_sub] using centeredField_time_eq Ht (p := p) (z := q) hyU hq.2
  have h₁ := hE₁.congr_nhds hEq
  have hU₀ : 0 ≤ U₀ := by dsimp only [U₀,V₀,k]; positivity
  have hU₁ : 0 ≤ U₁ := by dsimp only [U₁,V₀,V₂,k]; positivity
  have hM : 0 ≤ M := by dsimp only [M,k]; positivity
  refine ⟨h₀.mono ?_,h₁.mono ?_⟩
  · unfold C
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith only [hU₁,mul_nonneg hM hU₀]
  · unfold C
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith only [hU₀]

end GPFilament.LiftRate

end
