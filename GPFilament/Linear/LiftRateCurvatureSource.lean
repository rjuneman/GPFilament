/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateCenteredGradient
import GPFilament.Linear.LiftStaticCommutator
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftRateGeometryBounds
import GPFilament.Linear.StaticLiftScaledDirections

/-! # The transverse curvature commutator on the centered field -/

@[expose] public noncomputable section

open Set Metric Function
open scoped InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize StaticLift

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem along_vertical_coordinates (v : ℝ²) (f : Q → ℂ) (p : Q) :
    along (vertical v) f p = v 0 • along (vertical (e 0)) f p+v 1 • along (vertical (e 1)) f p := by
  have hv : vertical v p = v 0 • vertical (e 0) p+v 1 • vertical (e 1) p := by
    suffices v = v 0 • e 0+v 1 • e 1 by simpa [vertical,Prod.smul_def,Prod.add_def] using this
    ext i
    fin_cases i <;> simp [EuclideanSpace.single]
  unfold along
  rw [hv,map_add,map_smul,map_smul]

set_option maxHeartbeats 450000 in
theorem centered_curvature_comm_time_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y : ℝ²), y ∈ ball 0 B.R → ∀ i : Fin 2,
        let p : Q := (s,y)
        TimeBound (Icc 0 B.T) t (fun r ↦ along (directionBracket (vertical (e i)) (curvatureDirection B r))
          (centeredField B p · r) p) (C*B.ε^2/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_directions_time_bounds hw K P d hd
  let M := 32*K^8
  let J := 1+64*M
  let I := 2+4*J+4*(2+4*J)^2*J
  let C := 128*M^2*I^2*A
  refine ⟨C,by dsimp only [C,I,J,M]; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y hy i p
  let δ := 1+‖y‖
  let D := {q : Q | ‖(dilatedChart δ y q).2‖ < B.R}
  let z : Q := (s,0)
  let S := Icc 0 B.T
  let m (r : ℝ) := (tubeMetric B r p)⁻¹
  let κ (r : ℝ) := tubeCurvature B r s
  let F (r : ℝ) := (centeredField B p · r)
  let N (j : Fin 2) (r : ℝ) := along (vertical (e j)) (F r) p
  have Ht := H t ht
  have hd' := hBd.trans_le hd.2
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos Ht.toIsMovingTube]
  have hRp := (mem_ball_zero_iff.mp hy).le.trans hR.le
  have hz₀ : dilatedChart δ y z = p := by simp [z,p,dilatedChart]
  have hz : z ∈ D := by change ‖(dilatedChart δ y z).2‖ < B.R; rw [hz₀]; exact mem_ball_zero_iff.mp hy
  have hm' : TimeBound S t m I := by
    have h := (scaled_metric_time_jets H ht hd' he s hy).1.timeBound hz ht
    exact h.congr ht (fun r _ ↦ by change (tubeMetric B r p)⁻¹ = (tubeMetric B r (dilatedChart δ y z))⁻¹; rw [hz₀])
  have hκ : TimeBound S t κ (M*B.ε) := (tubeCurvature_time_bound H ht s).1
  have hN (j : Fin 2) : TimeBound S t (N j) (A/δ) := (hAB H ht hBd he hc hl hs hm hpow s y hy).2.2 j
  have hK (j : Fin 2) : TimeBound S t (fun r ↦ ⟪κ r,e j⟫_ℝ) (2*(M*B.ε)*1) :=
    hκ.inner (TimeBound.of_const (e j) (by simp))
  have hJ (j : Fin 2) : TimeBound S t (fun r ↦ (κ r) j) (2*(M*B.ε)*1) :=
    (hK j).congr ht (fun r _ ↦ by simp [EuclideanSpace.inner_single_right])
  have hB := ((hJ 0).smul (hN 0)).add ((hJ 1).smul (hN 1))
  have hG := (hm'.smul hB).neg
  have hC := ((hK i).mul hm').smul hG
  have hEq (r : ℝ) (hr : r ∈ S) :
      along (directionBracket (vertical (e i)) (curvatureDirection B r)) (F r) p =
        (⟪κ r,e i⟫_ℝ * m r) • -(m r • ((κ r) 0 • N 0 r+(κ r) 1 • N 1 r)) := by
    unfold along
    rw [normal_curvature_bracket (H r hr).toIsRateBackground.toIsStaticBackground (p := p) hRp (e i)]
    have he : curvatureDirection B r p = -(m r) • vertical (κ r) p := by
      simp [m,κ,p,tubeCurvature,curvatureDirection,vertical,Prod.smul_def]
    rw [he]
    rw [map_smul,map_smul,neg_smul]
    change (⟪κ r,e i⟫_ℝ * m r) • -(m r • along (vertical (κ r)) (F r) p) = _
    rw [along_vertical_coordinates]
  refine (hC.congr ht hEq).mono ?_
  simp only [C,div_eq_mul_inv]
  ring_nf
  exact le_rfl

end GPFilament.LiftRate

end
