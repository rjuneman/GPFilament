/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateBasisBound
public import GPFilament.Linear.LiftRateTangentJets
import GPFilament.Linear.LiftTube

/-! # The unadjusted basis commutator with its regular phase removed -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The basis translation divided by the unit phase at the chart point. -/
def centeredTranslation (B : FilamentData) (i : Fin 2) (p : Q) (t : ℝ) : ℂ :=
  liftCutoff B p • along (vertical (e i)) (centeredField B p · t) p

theorem centered_translation_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : p.2 ∈ ball 0 B.R) (i : Fin 2) :
    let T := tangentDirection B t
    let N := vertical (e i)
    let F := (centeredField B p · t)
    let z := pointPhase B p t
    basisLift B t i p = z*centeredTranslation B i p t ∧
      along T (basisLift B t i) p = z*(liftCutoff B p • along T (along N F) p) ∧
      along T (along T (basisLift B t i)) p = z*(liftCutoff B p • along T (along T (along N F)) p) := by
  intro T N F z
  let V := (B.V · t) ∘ uncurry (B.point t)
  let χ := liftCutoff B
  let f := along N F
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hR : ‖p.2‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [mem_ball_zero_iff.mp hp,LiftGeometry.radius_pos H.toIsMovingTube]
  have hp' : p.2 ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr (by rwa [← Regional.radius])
  have hF : ContDiffAt ℝ ∞ F p := by
    have h := (centeredField_smooth H hp').comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq ↦ ⟨hq,ht⟩)
    exact (h p ⟨mem_univ _,hp'⟩).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hp'⟩)
  have hT : ContDiffAt ℝ ∞ T p :=
    (smoothTangentDirection_smooth Hs).contDiffAt.congr_of_eventuallyEq (tangentDirection_eq_nhds Hs hR).symm
  have hV : V =ᶠ[𝓝 p] fun x ↦ z*F x := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp')] with x hx
    exact centeredField_chart_eq H ht hx
  have h₀ : along N V =ᶠ[𝓝 p] fun q ↦ z*f q := along_const_mul_nhds hF hV
  have hB : basisLift B t i =ᶠ[𝓝 p] fun q ↦ z*(χ q • f q) := by
    filter_upwards [h₀,continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hp)] with q hq hq'
    rw [basisLift_normal H i hq']
    change χ q • along N V q = _
    rw [hq]
    simp only [Complex.real_smul]
    ring
  have hf : ContDiffAt ℝ ∞ f p := along_smooth (X := N) contDiffAt_const hF
  have hχ := liftCutoff_smooth B
  have hZ := along_const_mul_nhds (X := T) (hχ.contDiffAt.smul hf) hB
  refine ⟨hB.eq_of_nhds,?_,?_⟩
  · rw [hZ.eq_of_nhds]
    change z*along T (fun q ↦ liftCutoff B q • f q) p = _
    rw [along_smul (hχ.differentiable (by simp) p) (hf.differentiableAt (by simp)),
      along_tangent_liftCutoff,zero_smul,add_zero]
  · rw [(along_const_mul_nhds (along_smooth hT (hχ.contDiffAt.smul hf)) hZ).eq_of_nhds]
    change z*along T (along T (fun q ↦ liftCutoff B q • f q)) p = _
    rw [liftCutoff_tangent_square Hs hR hf]

/-- The centered basis source of the original Jacobi commutator. -/
def centeredRawBasis (B : FilamentData) (i : Fin 2) (p : Q) (t : ℝ) : ℂ :=
  jacobiComm B (fun _ ↦ e i) (B.point t p.1 p.2) t/pointPhase B p t

theorem centered_raw_basis_formula {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p : Q} (hp : p.2 ∈ ball 0 B.R) (i : Fin 2) :
    let T := tangentDirection B t
    let N := vertical (e i)
    let F := (centeredField B p · t)
    centeredRawBasis B i p t = centeredBasisSource B i p t-
      (liftCutoff B p : ℂ)*along T (along T (along N F)) p-centeredCorrection B i p t := by
  intro T N F
  let z := pointPhase B p t
  let V := (B.V · t) ∘ uncurry (B.point t)
  let f := basisLift B t i
  have hT := (centered_translation_eq H hp i).2.2
  unfold centeredBasisSource centeredRawBasis centeredCorrection transverseComm
  dsimp only
  change _/z = (_+along T (along T f) p+(B.cut ‖p.2‖:ℂ)*longitudinalCorrection T V f p)/z-_-_
  rw [hT]
  have hz : z ≠ 0 := pointPhase_ne_zero B p t
  change _/z = (_+z*(liftCutoff B p • along T (along T (along N F)) p)+(B.cut ‖p.2‖:ℂ)*longitudinalCorrection T V f p)/z-
    _-((B.cut ‖p.2‖:ℂ)*longitudinalCorrection T V f p)/z
  simp only [Complex.real_smul]
  field_simp [hz]
  ring

set_option maxHeartbeats 550000 in
theorem centered_raw_basis_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        TimeBound (Icc 0 B.T) t (centeredRawBasis B i (s,y)) (C*B.c/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_basis_source_time_bound hw K P d hd
  obtain ⟨J,hJ,hJB⟩ := centered_correction_time_bound hw K P d hd
  obtain ⟨D,hD,hDB⟩ := centered_normal_tangent_square hw K P d hd
  refine ⟨A+D+J,by positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i
  let p : Q := (s,y)
  let S := Icc 0 B.T
  let δ := 1+‖y‖
  have hχ : ‖(liftCutoff B p:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact gram_cutoff_abs_le B y
  have h₀ := hAB H ht hBd he hc hl hs hm hpow s y hy i
  have h₁ := (hDB H ht hBd he hc hl hs hm hpow s y (e i) hy (by simp)).const_mul (liftCutoff B p:ℂ)
  have h₂ := hJB H ht hBd he hc hl hs hm hpow s y hy i
  refine ((h₀.sub h₁).sub h₂).congr ht (fun r hr ↦ centered_raw_basis_formula (H r hr) (p := p) hy i) |>.mono ?_
  have hc' : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hl
  have hδ : 0 < δ := by unfold δ; positivity
  change A*B.c/δ+‖(liftCutoff B p:ℂ)‖*(D*B.ε^2/δ)+J*B.ε^2/δ ≤ (A+D+J)*B.c/δ
  have h (C : ℝ) (hC : 0 ≤ C) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc' hC) hδ.le
  refine (add_le_add (add_le_add le_rfl ((mul_le_of_le_one_left (by positivity) hχ).trans (h D hD))) (h J hJ)).trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

end GPFilament.LiftRate

end
