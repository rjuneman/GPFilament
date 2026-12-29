/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeakFieldSmooth
import GPFilament.Linear.LiftRateDirectionGeometry
import GPFilament.Linear.LiftRateSpatialJets
import GPFilament.Linear.StaticLiftScaledDirections
import GPFilament.Linear.LiftTube

/-! # The value and first spatial jet of the axial flux in the centered chart -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open StaticLift LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The axial flux before multiplication by the frozen radial translation cutoff. -/
def centeredWeakFlux (B : FilamentData) (i : Fin 2) (p q : Q) (r : ℝ) : ℂ :=
  inverseMetric B r q • along (vertical (e i)) (centeredField B p · r) q

theorem centered_weak_flux_chart_jet {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        let δ := 1+‖y‖
        let D := {q : Q | ‖(dilatedChart δ y q).2‖ < B.R}
        ChartJet B.T D t (s,0) 1 (fun q r ↦ centeredWeakFlux B i (s,y) (dilatedChart δ y q) r) (C*B.ε/δ) := by
  obtain ⟨A,hA,hAB⟩ := centered_field_spatial_jets hw K P d hd
  let k := max 0 K
  let M := 32*k^8
  let J := 1+64*M
  let I := 2+4*J+4*(2+4*J)^2*J
  let G := 16*k^3*I
  let C := 4*A*G
  have hG : 0 ≤ G := by dsimp only [G,k,I,J,M]; positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i δ D
  let z : Q := (s,0)
  let p : Q := (s,y)
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hz₀ : dilatedChart δ y z = p := by simp [z,p,dilatedChart]
  have hz : z ∈ D := by change ‖(dilatedChart δ y z).2‖ < B.R; rw [hz₀]; exact mem_ball_zero_iff.mp hy
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth δ y).continuous.snd
  obtain ⟨h₀,h₁⟩ := hAB H ht hBd he hc hl hs hm hpow s y (e i) hy (by simp)
  have hN := (centered_field_chart_jets Ht hd₁ s hy (e i) h₀ h₁).2.mono (by decide : 1 ≤ 2) le_rfl
  have hG' : ChartJet B.T D t z 1 (fun q r ↦ inverseMetric B r (dilatedChart δ y q)) (G*B.ε) := by
    unfold G I J M
    rw [hk]
    exact (scaled_metric_time_jets H ht hd' he s hy).2.1
  refine (hG'.smul hT hD hz ht hN).mono le_rfl ?_
  simp only [C,div_eq_mul_inv]
  ring_nf
  exact le_rfl

/-- Relate the centered flux to the global smooth path before taking the time derivative. -/
theorem centered_weak_flux_eq {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {p q : Q} (hp : p.2 ∈ ball 0 B.R) (hq : q.2 ∈ ball 0 B.R) (i : Fin 2) :
    weakAxialPath B i q t = pointPhase B p t*(liftCutoff B q • centeredWeakFlux B i p q t) := by
  let F := (centeredField B p · t)
  let V := (B.V · t) ∘ uncurry (B.point t)
  let z := pointPhase B p t
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hρ : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hqR := (mem_ball_zero_iff.mp hq).trans hρ
  have hp' : p.2 ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hp).trans hρ)
  have hq' : q.2 ∈ ball 0 (8*B.d/B.ε) := mem_ball_zero_iff.mpr hqR
  have hF : ContDiffAt ℝ ∞ F q := by
    have h := (centeredField_smooth H hp').comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun q hq ↦ ⟨hq,ht⟩)
    exact (h q ⟨mem_univ _,hq'⟩).contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _,hq'⟩)
  have hV : V =ᶠ[𝓝 q] fun x ↦ z*F x := by
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds hq')] with x hx
    exact centeredField_chart_eq H ht hx
  have hn := (along_const_mul_nhds (X := vertical (e i)) hF hV).eq_of_nhds
  unfold weakAxialPath centeredWeakFlux
  rw [smoothInverseMetric_eq H.toIsRateBackground.toIsStaticBackground hqR.le,basisLift_normal H i hq]
  change _*(liftCutoff B q • along (vertical (e i)) V q) = _
  rw [hn]
  simp only [Complex.real_smul]
  change _ = z*_
  ring

end GPFilament.LiftRate

end
