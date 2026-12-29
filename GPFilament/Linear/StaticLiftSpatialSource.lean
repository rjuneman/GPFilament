/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftSpatialDerivatives
import GPFilament.Linear.StaticLiftCutoffBounds
import GPFilament.Linear.StaticLiftLongitudinalBound
import GPFilament.Linear.LiftGramExterior
import GPFilament.Linear.LiftTube

/-! # The constant-lift spatial source bound -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.StaticLift

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

theorem basis_spatial_source_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε →
      B.ε^(3/4:ℝ) ≤ 1/2 → K*B.ε*|Real.log B.ε| ≤ 1 →
      ∀ i (p : Q), p.2 ∈ ball 0 B.R →
        ‖basisSpatialSource B t i p‖ ≤ C*B.ε^2/(1+‖p.2‖) := by
  obtain ⟨A,hA,hAB⟩ := lift_field_scaled_jet hw K P d hd
  obtain ⟨D,hD,hDB⟩ := spatial_differential_bounds K A hA
  obtain ⟨M,hM,hMB⟩ := liftCutoffError_bound K d D hd.1 hD
  obtain ⟨L,hL,hLB⟩ := longitudinal_correction_bound hw hD
  refine ⟨2*D+M+L,by positivity,?_⟩
  intro B μ t H hBd he hc hm hs i p hp
  let V := (B.V · t) ∘ uncurry (B.point t)
  let N := vertical (en i)
  let T := tangentDirection B t
  let G := curvatureDirection B t
  let Z := 1+‖p.2‖
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hz : ‖p.2‖ < Regional.radius B := by
    have hh := LiftGeometry.radius_pos H.toIsMovingTube
    rw [Regional.radius,LiftGeometry.radius_eq]
    exact (mem_ball_zero_iff.mp hp).trans (by linarith only [hh])
  have hf : ContDiffAt ℝ ∞ V p :=
    ((Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)).contDiffAt
  have hn := along_smooth (X := N) contDiffAt_const hf
  have hunit : ‖en i‖ ≤ 1 := by simp
  have hF := hAB H hBd he hc hm hs p.1 p.2 (en i) hp hunit
  obtain ⟨hN,hNN,hT,hTT,hTN,hNTT,hNG⟩ := hDB H (hBd.trans_le hd.2) he p.1 p.2 (en i) hp hunit hF
  have hcut := hMB H hBd p.1 p.2 hp (hn.differentiableAt (by simp)) hN hNN
  have hlong := hLB H hm i p hp hN hT hTT hTN
  have hχ : |liftCutoff B p| ≤ 1 := gram_cutoff_abs_le B p.2
  have hS : ‖liftCutoff B p • (along (directionBracket N G) V p + along N (along T (along T V)) p)‖ ≤
      2*D*B.ε^2/Z := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hχ ((norm_add_le ..).trans (add_le_add hNG hNTT)) (norm_nonneg _) zero_le_one).trans_eq
      (by dsimp only [Z]; ring)
  rw [basis_spatial_commutator H i hp]
  exact ((norm_add_le ..).trans (add_le_add ((norm_sub_le ..).trans (add_le_add hS hcut)) hlong)).trans_eq
    (by dsimp only [Z]; ring)

end GPFilament.StaticLift

end
