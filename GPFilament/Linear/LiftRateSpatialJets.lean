/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCenteredFieldBounds
public import GPFilament.Linear.LiftRateDirectionComm
import GPFilament.Linear.LiftStaticTubeOperator
import GPFilament.Linear.LiftTube
import GPFilament.Linear.StaticLiftSpatialDerivatives

/-! # The tangent-square commutator on the centered spatial jets -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem centered_field_chart_jets {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    (hd : B.d ≤ 1) (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) (a : ℝ²) {C : ℝ}
    (h₀ : StaticLift.FieldJet (centeredField B (s,y) · t) s y a C)
    (h₁ : StaticLift.FieldJet (fun z ↦ derivWithin (centeredField B (s,y) z) (Icc 0 B.T) t) s y a C) :
    let d := 1+‖y‖
    let D := {q : Q | ‖(dilatedChart d y q).2‖ < B.R}
    let F (q : Q) (r : ℝ) := centeredField B (s,y) (dilatedChart d y q) r
    let N (q : Q) (r : ℝ) := along (vertical a) (centeredField B (s,y) · r) (dilatedChart d y q)
    ChartJet B.T D t (s,0) 2 F C ∧ ChartJet B.T D t (s,0) 2 N (C/d) := by
  intro d D F N
  let U := (univ : Set ℝ) ×ˢ ball (0:ℝ²) (8*B.d/B.ε)
  let f := centeredField B (s,y)
  let S := Icc 0 B.T
  have hT := H.toIsMovingTube.positive.2.1
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hD : IsOpen U := isOpen_univ.prod isOpen_ball
  have hyU := mem_ball_zero_iff.mpr (gram_scaled_radius H hd (mem_ball_zero_iff.mp hy).le).2
  have hf : ContDiffOn ℝ ∞ (uncurry f) (U ×ˢ S) := centeredField_smooth H hyU
  have hfN := chart_along_smooth hT hD hf (X := fun q (_ : ℝ) ↦ vertical a q) contDiffOn_const
  have hC : MapsTo (fun q : Q × ℝ ↦ (dilatedChart d y q.1,q.2)) (D ×ˢ S) (U ×ˢ S) := fun q hq ↦
    ⟨⟨mem_univ _,mem_ball_zero_iff.mpr (gram_scaled_radius H hd (show ‖(dilatedChart d y q.1).2‖ < B.R from hq.1).le).2⟩,hq.2⟩
  have hSmooth (r : ℝ) (hr : r ∈ S) : ContDiffOn ℝ ∞ (f · r) U :=
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦ ⟨hq,hr⟩)
  have hTime : ContDiffOn ℝ ∞ (fun q ↦ derivWithin (f q) S t) U :=
    (chart_time_smooth hT hD hf).comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦ ⟨hq,ht⟩)
  have h₀' : dilatedChart d y (s,0) = (s,y) := by simp [dilatedChart]
  have hp : (s,y) ∈ U := ⟨mem_univ _,hyU⟩
  have hNear : ∀ᶠ q in 𝓝 (s,(0:ℝ²)), dilatedChart d y q ∈ U :=
    (dilatedChart_smooth d y).continuous.continuousAt.eventually (p := fun q ↦ q ∈ U) (by
      rw [h₀']
      exact hD.mem_nhds hp)
  refine ⟨⟨hf.comp (((dilatedChart_smooth d y).comp contDiff_fst).prodMk contDiff_snd).contDiffOn hC,h₀.field,h₁.field⟩,
    ⟨hfN.comp (((dilatedChart_smooth d y).comp contDiff_fst).prodMk contDiff_snd).contDiffOn hC,?_,?_⟩⟩
  · refine h₀.normal.congr_nhds ?_
    filter_upwards [hNear] with q hq
    exact along_vertical_eq (g := fun s y ↦ f (s,y) t) (p := dilatedChart d y q) a
      ((((hSmooth t ht) _ hq).contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp))
  · refine h₁.normal.congr_nhds ?_
    filter_upwards [hNear] with q hq
    let z := dilatedChart d y q
    have h := chart_time_along hT hD hf (x := z) hq ht (X := fun q (_ : ℝ) ↦ vertical a q)
      (hasDerivWithinAt_const t S (vertical a z))
    change derivWithin (fun r ↦ along (vertical a) (f · r) z) S t = _
    rw [h.derivWithin (uniqueDiffOn_Icc hT t ht),map_zero,add_zero]
    exact along_vertical_eq (g := fun s y ↦ derivWithin (f (s,y)) S t) (p := z) a
      (((hTime z hq).contDiffAt (hD.mem_nhds hq)).differentiableAt (by simp))

theorem centered_tangent_square_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y a : ℝ²), y ∈ ball 0 B.R → ‖a‖ ≤ 1 →
      let p : Q := (s,y)
      let Z (r : ℝ) := tangentDirection B r
      let F (r : ℝ) := (centeredField B p · r)
      TimeBound (Icc 0 B.T) t (fun r ↦ along (vertical a) (along (Z r) (along (Z r) (F r))) p)
        (C*B.ε^2/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_field_spatial_jets hw K P d hd
  obtain ⟨G,hG,hGB⟩ := scaled_tangent_time_jets K
  let C := 24*A*G^2
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he₁ hc hlog hs hm hpow s y a hy ha p Z F
  let S := Icc 0 B.T
  let δ := 1+‖y‖
  let D := {q : Q | ‖(dilatedChart δ y q).2‖ < B.R}
  let z : Q := (s,0)
  let f (q : Q) (r : ℝ) := F r (dilatedChart δ y q)
  let vf (q : Q) (r : ℝ) := along (vertical a) (F r) (dilatedChart δ y q)
  let T (q : Q) (r : ℝ) := scaledDirection δ y (Z r) q
  let R (q : Q) (r : ℝ) := scaledDirection δ y (directionBracket (vertical a) (Z r)) q
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have he := Ht.scales.2.2.2.1
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth δ y).continuous.snd
  have hz₀ : dilatedChart δ y z = p := by simp [z,p,dilatedChart]
  have hz : z ∈ D := by change ‖(dilatedChart δ y z).2‖ < B.R; rw [hz₀]; exact mem_ball_zero_iff.mp hy
  obtain ⟨h₀,h₁⟩ := hAB H ht hBd he₁ hc hlog hs hm hpow s y a hy ha
  obtain ⟨hf,hvf⟩ := centered_field_chart_jets Ht hd₁ s hy a h₀ h₁
  obtain ⟨hg,hR⟩ := hGB H ht hd' he₁ s y hy a ha
  have hTTN := (hvf.along hT hD hz ht hg).along hT hD hz ht (hg.mono (by decide : 0 ≤ 1) le_rfl)
  have hRT := (hf.along hT hD hz ht hg).along hT hD hz ht (hR.mono (by decide : 0 ≤ 1) le_rfl)
  have hTR := (hf.along hT hD hz ht hR).along hT hD hz ht (hg.mono (by decide : 0 ≤ 1) le_rfl)
  let V := (univ : Set ℝ) ×ˢ ball (0:ℝ²) (8*B.d/B.ε)
  have hV : IsOpen V := isOpen_univ.prod isOpen_ball
  have hpV : p ∈ V := ⟨mem_univ _,mem_ball_zero_iff.mpr (gram_scaled_radius Ht hd₁ (mem_ball_zero_iff.mp hy).le).2⟩
  have hc (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ ∞ (F r) p := by
    have h := centeredField_smooth (H r hr) hpV.2
    exact ((h.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun q hq ↦ ⟨hq,hr⟩)) p hpV).contDiffAt
      (hV.mem_nhds hpV)
  have hR₀ : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hpR := (mem_ball_zero_iff.mp hy).trans hR₀
  have hZ (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ ∞ (Z r) p :=
    (smoothTangentDirection_smooth (H r hr).toIsRateBackground.toIsStaticBackground).contDiffAt.congr_of_eventuallyEq
      (tangentDirection_eq_nhds (H r hr).toIsRateBackground.toIsStaticBackground (p := p) hpR).symm
  have hEq (r : ℝ) (hr : r ∈ S) : along (vertical a) (along (Z r) (along (Z r) (F r))) p =
      along (T · r) (along (T · r) (vf · r)) z+
        (along (R · r) (along (T · r) (f · r)) z+along (T · r) (along (R · r) (f · r)) z) := by
    let N := vertical a
    let U := directionBracket N (Z r)
    have hN : ContDiffAt ℝ ∞ N p := contDiffAt_const
    have hU : ContDiffAt ℝ ∞ U p := (along_smooth hN (hZ r hr)).sub (along_smooth (hZ r hr) hN)
    have hVₙ := along_smooth hN (hc r hr)
    have h₀ := along_scaled_eventuallyEq (X := Z r) (s := s) hδ.ne' hVₙ
    have h₁ := along_scaled_eventuallyEq (X := Z r) (s := s) hδ.ne' (hc r hr)
    have h₂ := along_scaled_eventuallyEq (X := U) (s := s) hδ.ne' (hc r hr)
    change along N (along (Z r) (along (Z r) (F r))) p =
      along (scaledDirection δ y (Z r)) (along (scaledDirection δ y (Z r)) (along N (F r) ∘ dilatedChart δ y)) (s,0)+
      (along (scaledDirection δ y U) (along (scaledDirection δ y (Z r)) (F r ∘ dilatedChart δ y)) (s,0)+
        along (scaledDirection δ y (Z r)) (along (scaledDirection δ y U) (F r ∘ dilatedChart δ y)) (s,0))
    rw [along_congr_nhds h₀,along_congr_nhds h₁,along_congr_nhds h₂,
      along_scaledDirection hδ.ne',along_scaledDirection hδ.ne',along_scaledDirection hδ.ne',hz₀]
    · have h := along_square_comm hN (hZ r hr) (hc r hr)
      change along N (along (Z r) (along (Z r) (F r))) p-along (Z r) (along (Z r) (along N (F r))) p =
        along U (along (Z r) (F r)) p+along (Z r) (along U (F r)) p at h
      exact (eq_add_of_sub_eq h).trans (add_comm _ _)
    all_goals
      rw [hz₀]
      first
      | exact (along_smooth (hZ r hr) hVₙ).differentiableAt (by simp)
      | exact (along_smooth (hZ r hr) (hc r hr)).differentiableAt (by simp)
      | exact (along_smooth hU (hc r hr)).differentiableAt (by simp)
  let h := ((hTTN.add hT hD hz ht (hRT.add hT hD hz ht hTR)).timeBound hz ht).congr ht hEq
  refine h.mono ?_
  unfold C
  simp only [pow_zero,pow_one,mul_one]
  field_simp [hδ.ne']
  ring_nf
  exact le_rfl

end GPFilament.LiftRate

end
