/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.StaticLiftSourceNorms
import GPFilament.Linear.LiftStaticExteriorNormal
import GPFilament.Linear.LiftGramArea
import GPFilament.Linear.LiftTube

/-! # The constant-lift envelope from the spatial and frame estimates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.StaticLift

open LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

set_option maxHeartbeats 850000 in
theorem basis_source_envelopes {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) {M : ℝ}
    (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
        B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → K * B.ε * |Real.log B.ε| ≤ 1 →
        1 ≤ |Real.log B.ε| →
        (∀ i p, ‖p.2‖ ≤ 2 * B.r₁ →
          ‖basisSpatialSource B t i p‖ ≤ M * B.ε ^ 2 ∧ ‖basisFrameSource B t i p‖ ≤ M * B.c) →
        (∀ i p, 2 * B.r₁ ≤ ‖p.2‖ → p.2 ∈ ball 0 B.R →
          let V := B.V (B.point t p.1 p.2) t
          ‖basisSpatialSource B t i p‖ ≤ M * B.ε ^ 2 / ‖p.2‖ ∧
            |⟪Complex.I * V,basisFrameSource B t i p⟫_ℝ| ≤ M * B.c / ‖p.2‖ ^ 2 ∧
            |⟪V,basisFrameSource B t i p⟫_ℝ| ≤ M * B.c / ‖p.2‖) →
        ∀ {a : ℝ → ℝ²}, ContDiff ℝ ∞ a →
          HasSourceEnvelope B t (staticSource B t a) a (C * B.c)
            (fun r ↦ C * staticPhase B.ε r) (fun r ↦ C * staticAmplitude B.ε r) := by
  obtain ⟨A,hA,hAB⟩ := basisMaterialSource_core_bound hw K
  obtain ⟨D,hD,hDB⟩ := basisMaterialSource_exterior_bound hw K P
  let k := max 0 K
  let U := Real.exp (k * (4 * (P.factorial : ℝ) * Real.exp 1) + 3)
  let J := (3 / 2) * k
  let M₀ := J * (A + 1 + 2 * M + D + M + U * (4 + M))
  refine ⟨2 * M₀,by dsimp only [M₀,J,U,k]; positivity,?_⟩
  intro B μ t H hd he hm hs hlog hcore hext a ha
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have he₀ := H.scales.2.2.2.1
  have hR := LiftGeometry.radius_pos H.toIsMovingTube
  have hR' : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hc₂ : B.ε ^ 2 ≤ B.c := by
    unfold FilamentData.c
    exact le_mul_of_one_le_right (sq_nonneg _) hlog
  have hε₁₀ : B.ε ^ 10 ≤ B.ε ^ 2 := pow_le_pow_of_le_one he₀.le he (by decide)
  have hε₉ : B.ε ^ 9 ≤ B.ε ^ 2 := pow_le_pow_of_le_one he₀.le he (by decide)
  have hk : k = K := max_eq_right hK.le
  have hJ : 0 ≤ J := by dsimp only [J,k]; positivity
  have hU : 0 ≤ U := (Real.exp_pos _).le
  have hM₀ : 0 ≤ M₀ := by dsimp only [M₀]; positivity
  have hArea (s : ℝ) (y : ℝ²) (hy : ‖y‖ ≤ B.R) : |B.area t s y| ≤ J := by
    obtain ⟨h₁,_⟩ := gram_area_value H s hy
    simpa only [J,hk] using h₁
  refine staticSource_envelope_of_basis hM₀ he₀ ha.continuous
    (basisSource_continuous hw H hm) ?_ ?_
  · intro i s y hy
    let p : Q := (s,y)
    have hy' : y ∈ ball (0 : ℝ²) B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
      linarith only [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]))
    have hZ := basisSource_eq H i (p := p) hy'
    rw [hZ,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h₀ := hAB H hs i p hy
    have h₁ := (basisResidualSource_bound H i (p := p) hy').trans (hε₁₀.trans hc₂)
    have hh := hcore i p hy
    have hs' := hh.1.trans (mul_le_mul_of_nonneg_left hc₂ hM)
    have hB := ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add h₀ h₁)) hh.2)) hs'))
    have hB' := mul_le_mul (hArea s y (mem_ball_zero_iff.mp hy').le) hB (norm_nonneg _) hJ
    exact hB'.trans (by
      dsimp only [M₀]
      nlinarith only [show 0 ≤ J * B.c * (D + M + U * (4 + M)) by positivity])
  · intro i s y hy hR₀
    let p : Q := (s,y)
    let r := ‖y‖
    let V := B.V (B.point t s y) t
    have hr : B.r₁ ≤ r := by linarith only [hy,H.scales.2.2.2.2.2.1]
    have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr)
    rcases hR₀.lt_or_eq with hlt | hEq
    · have hY : y ∈ ball (0 : ℝ²) B.R := mem_ball_zero_iff.mpr hlt
      have hv : ‖V‖ ≤ U := by simpa only [U,hk] using exterior_field_upper hw H hd he s hr hR₀
      have hvI : ‖Complex.I * V‖ ≤ U := by rw [norm_mul,Complex.norm_I,one_mul]; exact hv
      have hres : ‖basisResidualSource B t i p‖ ≤ 4 * B.ε ^ 2 / r := by
        have hεr := (gram_scaled_radius H hd hR₀).1
        have he' : B.ε ≤ 4 / r := (le_div_iff₀ hr₀).2 hεr
        refine (basisResidualSource_bound H i (p := p) hY).trans ?_
        calc
          _ = B.ε ^ 9 * B.ε := by ring
          _ ≤ B.ε ^ 2 * (4 / r) := mul_le_mul hε₉ he' he₀.le (sq_nonneg _)
          _ = _ := by ring
      have hmat := hDB H hd he i p hr hY
      have hex := hext i p hy hY
      have hcP : |⟪Complex.I * V,basisMaterialSource B t i p⟫_ℝ| +
          |⟪Complex.I * V,basisFrameSource B t i p⟫_ℝ| ≤ (D + M) * B.c / r ^ 2 :=
        (add_le_add hmat.1 hex.2.1).trans_eq (by ring)
      have hcA : |⟪V,basisMaterialSource B t i p⟫_ℝ| +
          |⟪V,basisFrameSource B t i p⟫_ℝ| ≤ (D + M) * B.c / r :=
        (add_le_add hmat.2 hex.2.2).trans_eq (by ring)
      have hs' (z : ℂ) (hz : ‖z‖ ≤ U) :
          |⟪z,basisResidualSource B t i p⟫_ℝ| + |⟪z,basisSpatialSource B t i p⟫_ℝ| ≤
            U * (4 + M) * B.ε ^ 2 / r := by
        have hb {w : ℂ} {v : ℝ} (hw : ‖w‖ ≤ v) : |⟪z,w⟫_ℝ| ≤ U * v :=
          (abs_real_inner_le_norm z w).trans (mul_le_mul hz hw (norm_nonneg _) hU)
        exact (add_le_add (hb hres) (hb hex.1)).trans_eq (by ring)
      have hall (z : ℂ) {q : ℝ}
          (hz : ‖z‖ ≤ U) (hq : |⟪z,basisMaterialSource B t i p⟫_ℝ| +
            |⟪z,basisFrameSource B t i p⟫_ℝ| ≤ q) :
          |⟪z,basisSource B t i p⟫_ℝ| ≤ J * (q + U * (4 + M) * B.ε ^ 2 / r) := by
        rw [basisSource_eq H i (p := p) hY,← Complex.real_smul,real_inner_smul_right,abs_mul]
        apply mul_le_mul (hArea s y hR₀) _ (abs_nonneg _) hJ
        simp only [inner_add_right]
        let z₀ := ⟪z,basisMaterialSource B t i p⟫_ℝ
        let z₁ := ⟪z,basisResidualSource B t i p⟫_ℝ
        let z₂ := ⟪z,basisFrameSource B t i p⟫_ℝ
        let z₃ := ⟪z,basisSpatialSource B t i p⟫_ℝ
        change |z₀ + z₁ + z₂ + z₃| ≤ _
        rw [show z₀ + z₁ + z₂ + z₃ = (z₀ + z₂) + (z₁ + z₃) by ring]
        exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans hq) ((abs_add_le ..).trans (hs' z hz)))
      have hp₀ : J * (D + M) ≤ M₀ := by
        dsimp only [M₀]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith only [hA,hM,show 0 ≤ U * (4 + M) by positivity]) hJ
      have hp₁ : J * (U * (4 + M)) ≤ M₀ := by
        dsimp only [M₀]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hJ
      have hsum (q : ℝ) (hq : 0 ≤ q) :
          J * ((D + M)*q + U*(4+M)*(B.ε^2/r)) ≤ M₀ * (B.ε^2/r + q) := by
        have h₀ := mul_le_mul_of_nonneg_right hp₀ hq
        have h₁ := mul_le_mul_of_nonneg_right hp₁ (show 0 ≤ B.ε^2/r by positivity)
        linarith only [h₀,h₁]
      constructor
      · refine (hall _ hvI hcP).trans ?_
        convert hsum (B.c/r^2) (by positivity) using 1 <;>
          simp only [staticPhase, FilamentData.c, r, div_eq_mul_inv, inv_pow]; ring
      · refine (hall _ hv hcA).trans ?_
        convert hsum (B.c/r) (by positivity) using 1 <;>
          simp only [staticAmplitude, FilamentData.c, r, div_eq_mul_inv, add_mul, mul_assoc]
    · have hz := basisSource_zero_near_boundary H i (s := s) (y := y) (by rw [hEq]; linarith) (hEq.trans_lt hR')
      rw [hz,inner_zero_right,inner_zero_right,abs_zero]
      unfold staticPhase staticAmplitude
      constructor <;> positivity

end GPFilament.StaticLift

end
