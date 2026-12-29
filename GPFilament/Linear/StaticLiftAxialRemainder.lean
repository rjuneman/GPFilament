/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticAngularBounds
public import GPFilament.Linear.LiftStaticGeometryBounds
import GPFilament.Linear.LiftStaticLaplacianAlgebra
import GPFilament.Linear.LiftStaticAxialRates
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.LiftTube

/-! # The remainder after isolating the pure axial second derivative -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff Laplacian InnerProductSpace

namespace GPFilament.StaticLift

open LiftStatic

open LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "en" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The terms in the tangential square containing at most one pure axial derivative. -/
def tangentSquareRemainder (B : FilamentData) (t : ℝ) (V : Q → ℂ) (p : Q) : ℂ :=
  let α := frameConnection (B.e₁ · t) (B.e₂ · t)
  let X := horizontal (B.e₁ · t) (B.e₂ · t)
  let g := inverseMetric B t
  g p ^ 2 • (-(2 * α p.1) • along axialDirection (along angularDirection V) p +
    α p.1 ^ 2 • along angularDirection (along angularDirection V) p -
      deriv α p.1 • along angularDirection V p) + (g p * along X g p) • along X V p

theorem tangentSquare_eq {w K B t} (H : IsStaticBackground w K B t) {V : Q → ℂ} {p : Q}
    (hp : ‖p.2‖ ≤ Regional.radius B) (hV : ContDiffAt ℝ ∞ V p) :
    along (tangentDirection B t) (along (tangentDirection B t) V) p =
      (inverseMetric B t p) ^ 2 • along axialDirection (along axialDirection V) p +
        tangentSquareRemainder B t V p := by
  have h := tangent_square_expand H hp hV
  dsimp only at h
  rw [h,horizontal_square_expand H hV]
  unfold tangentSquareRemainder inverseMetric
  module

theorem exterior_tangentSquare_remainder_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 / 4 → B.ε ≤ 1 →
      ∀ s (y : ℝ²), B.r₁ < ‖y‖ → y ∈ ball 0 B.R →
        ‖tangentSquareRemainder B t ((B.V · t) ∘ uncurry (B.point t)) (s,y)‖ ≤ C * B.ε ^ 2 := by
  obtain ⟨A,hA,hAB⟩ := exterior_normal_first_bound hw K P
  obtain ⟨D,hD,hDB⟩ := exterior_normal_second_bound hw K P
  obtain ⟨E,hE,hEB⟩ := exterior_axial_first_bound hw K P
  obtain ⟨F,hF,hFB⟩ := exterior_axial_normal_bound hw K P
  let k := max 0 K
  let C₀ := 2 * k * (2 * F) + k ^ 2 * (4 * D + A) + 2 * k ^ 2 * A
  let C := (2 * k) ^ 2 * C₀ + 2 * k * (16 * k ^ 5 + 4 * k ^ 3) * (E + k * A)
  refine ⟨C,by dsimp only [C,C₀,k]; positivity,?_⟩
  intro B μ t H hd he s y hr hy
  let V := (B.V · t) ∘ uncurry (B.point t)
  let p : Q := (s,y)
  let α := frameConnection (B.e₁ · t) (B.e₂ · t)
  let g := inverseMetric B t p
  let X := horizontal (B.e₁ · t) (B.e₂ · t)
  let r := ‖y‖
  let ε := B.ε
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hK := zero_lt_one.trans_le (gram_background_K H)
  have hk : k = K := max_eq_right hK.le
  have hd' : B.d ≤ 1 := hd.trans (by norm_num)
  have he₀ := H.scales.2.2.2.1
  have hr₀ := zero_lt_one.trans_le (H.scales.2.2.2.2.2.1.trans hr.le)
  have hR : B.R < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith [LiftGeometry.radius_pos H.toIsMovingTube]
  have hp : ‖p.2‖ ≤ Regional.radius B := (mem_ball_zero_iff.mp hy).le.trans hR.le
  have hV : ContDiff ℝ ∞ V := (Regional.slice_smooth Hs).comp (Regional.point_smooth Hs)
  have h₁ := hAB H hd' he s y hr.le hy
  have h₂ : ‖fderiv ℝ (fderiv ℝ (fun z ↦ V (s,z))) y‖ ≤ 4 * (D / r ^ 2) :=
    normal_hessian_opNorm_le (hV.contDiffAt.comp y (contDiff_prodMk_right s).contDiffAt)
      (by positivity) (hDB H hd' he s y hr hy)
  have hN : ‖along angularDirection V p‖ ≤ A :=
    (along_angular_bound (hV.differentiable (by simp) p) h₁).trans_eq (by field_simp [r,hr₀.ne'])
  have hNN : ‖along angularDirection (along angularDirection V) p‖ ≤ 4 * D + A :=
    (angular_square_bound hV.contDiffAt h₁ h₂).trans_eq (by field_simp [r,hr₀.ne']; dsimp only [r]; ring)
  have hAN : ‖along axialDirection (along angularDirection V) p‖ ≤ 2 * F :=
    (axial_angular_bound hV.contDiffAt (show 0 ≤ F / r by positivity) (hFB H hd he s y hr.le hy)).trans_eq
      (by field_simp [r,hr₀.ne']; rfl)
  have hA' : ‖along axialDirection V p‖ ≤ E :=
    (along_axialDirection_eq (hV.differentiable (by simp) p)).symm ▸ hEB H hd he s y hr.le (mem_ball_zero_iff.mp hy).le
  have hα : |α s| ≤ K := H.connection s
  have hX' : ‖along X V p‖ ≤ E + K * A := by
    change ‖along (horizontal (B.e₁ · t) (B.e₂ · t)) V p‖ ≤ _
    rw [horizontal_eq_axial_angular,along_sub_dir,along_smul_dir]
    exact (norm_sub_le ..).trans (add_le_add hA' (by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hα hN (norm_nonneg _) hK.le))
  have hg := inverseMetric_bound H hp
  have hDg := along_horizontal_inverseMetric_bound H hp
  have hεr : ε * r ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le he₀.le
    change B.ε * r ≤ 1
    unfold FilamentData.R at hh
    rw [mul_div_cancel₀ _ he₀.ne'] at hh
    linarith only [hh,hd]
  have hDg' : |along X (inverseMetric B t) p| ≤ (16 * K ^ 5 + 4 * K ^ 3) * ε := by
    refine hDg.trans ?_
    have h := mul_le_mul_of_nonneg_left hεr (show 0 ≤ (16 * K ^ 5 + 4 * K ^ 3) * ε by positivity)
    dsimp only [r,ε] at h ⊢
    nlinarith only [h]
  let Z : ℂ := -(2 * α s) • along axialDirection (along angularDirection V) p +
    α s ^ 2 • along angularDirection (along angularDirection V) p -
      deriv α s • along angularDirection V p
  have hZ : ‖Z‖ ≤ C₀ := by
    unfold Z
    refine ((norm_sub_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),abs_pow]
    dsimp only [C₀]
    rw [hk]
    exact add_le_add (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left hα (by norm_num)) hAN (norm_nonneg _) (by positivity))
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hα 2) hNN (norm_nonneg _) (by positivity)))
      (mul_le_mul (connection_deriv_bound H s) hN (norm_nonneg _) (by positivity))
  change ‖g ^ 2 • Z + (g * along X (inverseMetric B t) p) • along X V p‖ ≤ _
  refine (norm_add_le ..).trans ?_
  have hgp : 0 < g := hg.1
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hgp]
  have hg₂ := pow_le_pow_left₀ hg.1.le hg.2.1 2
  have hZ₀ := mul_le_mul hg₂ hZ (norm_nonneg _) (sq_nonneg _)
  have hZ₁ := mul_le_mul (mul_le_mul hg.2.1 hDg' (abs_nonneg _) (by positivity)) hX' (norm_nonneg _) (by positivity)
  exact (add_le_add hZ₀ hZ₁).trans_eq (by dsimp only [C,ε]; rw [hk]; ring)

end GPFilament.StaticLift

end
