/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.Fields
public import GPFilament.Planar.ModeSource
public import GLSolvability.Statements.SatisfiesOrthogonality
import GPFilament.Planar.HighTail
import GPFilament.Planar.Translation
import GLSolvability.Proof.Fourier.Pairing

/-! # Estimates for the projected planar solution -/

@[expose] public section

open MeasureTheory Set Asymptotics Filter Function Metric
open scoped ContDiff Topology InnerProductSpace Interval ENNReal

set_option autoImplicit false

noncomputable section

namespace GPFilament

open GLSolvability

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem IsModeSource.orient {p q A : ℝ} {f : ℝ → ℝ²}
    (hf : IsModeSource p q A f) (l : ModeType) : IsModeSource p q A (modeOrientation l ∘ f) := by
  refine ⟨(modeOrientation l).continuous.comp_continuousOn hf.continuousOn, ?_, ?_, ?_⟩
  · simpa only [Function.comp_apply, norm_modeOrientation] using hf.inner
  · simpa only [Function.comp_apply, abs_modeOrientation_apply] using hf.outer
  · obtain ⟨R, hR⟩ := hf.support
    exact ⟨R, fun r hr => by simp [hR r hr]⟩

theorem IsRegularMode.orient {w : ℝ → ℝ} {k : ℕ} {l : ModeType} {f u u' : ℝ → ℝ²}
    (hu : IsRegularMode w k l.sign f u u') :
    IsRegularMode w k 1 (modeOrientation l ∘ f) (modeOrientation l ∘ u) (modeOrientation l ∘ u') := by
  refine ⟨?_, ?_, ?_⟩
  · cases l
    · exact hu.solution
    · exact isModeSolution_two_iff.mp hu.solution
  · obtain ⟨C, hC⟩ := hu.origin.bound
    exact IsBigO.of_bound C (by simpa only [Function.comp_apply, norm_modeOrientation] using hC)
  · obtain ⟨C, hC⟩ := hu.infinity.bound
    exact IsBigO.of_bound C (by simpa only [Function.comp_apply, norm_modeOrientation] using hC)

private theorem normStarStar_ne_top_of_compactSupport {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {h : ℝ² → ℂ} (hh : Continuous h) (hhc : HasCompactSupport h) : normStarStar w h ≠ ⊤ := by
  obtain ⟨R, hR, hR'⟩ := hhc.isBounded.exists_pos_norm_lt
  obtain ⟨B, hB⟩ := hhc.exists_bound_of_continuous hh
  let D := max B 0 / w 1
  have hw₁ := hw.pos zero_lt_one
  have hD : 0 ≤ D := div_nonneg (le_max_right ..) hw₁.le
  have hψ x (hx : 2 ≤ ‖x‖) : ‖psi w h x‖ ≤ D := by
    have hx₀ : 0 < ‖x‖ := by linarith
    have hwx := hw.pos hx₀
    have hl := hw.toGL.strictMonoOn.monotoneOn (show 1 ∈ Ici (0 : ℝ) from zero_le_one)
      (show ‖x‖ ∈ Ici (0 : ℝ) from hx₀.le) (show 1 ≤ ‖x‖ by linarith)
    rw [psi, norm_div, norm_mul, Complex.norm_I, one_mul, hw.toGL.norm_vortex_eq (norm_pos_iff.mp hx₀)]
    exact (div_le_div_of_nonneg_right ((hB x).trans (le_max_left ..)) hwx.le).trans
      (div_le_div_of_nonneg_left (le_max_right ..) hw₁ hl)
  have hbound := normStarStar_le_of_bounds (w := w) (fun x _ => hB x)
    (B := D * R ^ 2) (fun x hx => ?_) (fun x hx => (Complex.abs_im_le_norm _).trans (hψ x hx))
  · exact ne_top_of_le_ne_top (by simp) hbound
  · by_cases hr : ‖x‖ ≤ R
    · refine ((Complex.abs_re_le_norm _).trans (hψ x hx)).trans
        ((le_div_iff₀ (pow_pos (show 0 < ‖x‖ by linarith) 2)).mpr ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr _) hD
    · have hzero : h x = 0 := by
        by_contra hn
        exact hr (hR' x (subset_tsupport _ (mem_support.mpr hn))).le
      simp only [psi, hzero, zero_div, Complex.zero_re, abs_zero]
      positivity

private theorem translation_moment_eq_zero {w : ℝ → ℝ} (hw : IsVortexProfile w) {h : ℝ² → ℂ}
    (hh : Continuous h) (hhc : HasCompactSupport h) (horth : SatisfiesOrthogonality w h) (l : ModeType) :
    ∫ r in Ioi (0 : ℝ), w r ^ 2 * r *
      ⟪modeOrientation l (modeCoeff (psi w h) 1 l r), translationSol w r⟫_ℝ = 0 := by
  have hn := normStarStar_ne_top_of_compactSupport hw hh hhc
  cases l
  · have hpair := hw.toGL.integral_inner_fderiv_vortex_one_eq hh hn
    rw [(horth 1).2] at hpair
    have he (r : ℝ) : ⟪modeOrientation .one (modeCoeff (psi w h) 1 .one r), translationSol w r⟫_ℝ =
        modeCoeff (psi w h) 1 .one r 0 * r⁻¹ - modeCoeff (psi w h) 1 .one r 1 * (deriv w r / w r) := by
      simp only [modeOrientation, ContinuousLinearMap.id_apply, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two, star_trivial, translationSol_apply_zero, translationSol_apply_one]
      ring
    simpa only [he] using (mul_eq_zero.mp hpair.symm).resolve_left Real.pi_ne_zero
  · have hpair := hw.toGL.integral_inner_fderiv_vortex_zero_eq hh hn
    rw [(horth 0).2] at hpair
    have he (r : ℝ) : ⟪modeOrientation .two (modeCoeff (psi w h) 1 .two r), translationSol w r⟫_ℝ =
        modeCoeff (psi w h) 1 .two r 0 * r⁻¹ + modeCoeff (psi w h) 1 .two r 1 * (deriv w r / w r) := by
      change ⟪signFlip (modeCoeff (psi w h) 1 .two r), translationSol w r⟫_ℝ = _
      rw [signFlip_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [star_trivial, translationSol_apply_zero, translationSol_apply_one]
      change r⁻¹ * modeCoeff (psi w h) 1 .two r 0 + -(deriv w r / w r) *
        -(modeCoeff (psi w h) 1 .two r 1) = _
      ring
    simpa only [he] using (mul_eq_zero.mp hpair.symm).resolve_left (neg_ne_zero.mpr Real.pi_ne_zero)

/-- Each type-one-frequency block has the claimed bound after its translation is removed. -/
theorem exists_planar_translation_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ p) (l : ModeType) :
    ∃ C : ℝ, ∀ {h φ : ℝ² → ℂ} {A : ℝ},
      IsModeSource p q A (modeCoeff (psi w h) 1 l) → Continuous h → HasCompactSupport h →
      (1 ≤ p ∨ SatisfiesOrthogonality w h) → ContDiff ℝ ∞ φ →
      (∀ y, linearizedOp w φ y = h y) → HasLowGrowth w φ →
      ∃ c : ℝ, ∀ r > 0, let v := modeCoeff (psi w φ) 1 l r - c • modeOrientation l (translationSol w r)
        |v 0| ≤ C * A * ((1 + r) ^ p * (1 + Real.log (1 + r))) ∧
        |v 1| ≤ C * A * ((1 + r) ^ max q (p - 2) * (1 + Real.log (1 + r))) := by
  obtain ⟨C, hC⟩ := translation_green hw hp hq
  refine ⟨C, fun {h φ A} hf hh hhc ho hφ he hlo => ?_⟩
  have hu := isRegularMode_planarModeCoeff hw hφ he hlo 1 l
  simp only [Nat.one_ne_zero, ite_false, planarModeCoeff] at hu
  have hm := ho.imp_right (fun h => translation_moment_eq_zero hw hh hhc h l)
  obtain ⟨c, hc⟩ := hC (hf.orient l) hu.orient hm
  refine ⟨c, fun r hr => ?_⟩
  have hv : modeOrientation l (modeCoeff (psi w φ) 1 l r - c • modeOrientation l (translationSol w r)) =
      modeOrientation l (modeCoeff (psi w φ) 1 l r) - c • translationSol w r := by
    rw [map_sub, map_smul, modeOrientation_modeOrientation]
  simpa only [Function.comp_apply, ← hv, abs_modeOrientation_apply] using hc r hr

/-- A fixed higher mode of the planar solution, with its growing mode removed when required. -/
theorem exists_planar_fixed_mode_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} (hk : 2 ≤ k)
    {z z' : Fin 4 → ℝ → ℝ²} (hz : IsHighModeBasis w k z z') (hs : IsSymplecticBasis w z z' 1)
    {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ p) (l : ModeType) :
    ∃ C : ℝ, ∀ {h φ : ℝ² → ℂ} {A : ℝ},
      IsModeSource p q A (modeCoeff (psi w h) k l) → ContDiff ℝ ∞ φ →
      (∀ y, linearizedOp w φ y = h y) → HasLowGrowth w φ →
      ∀ r > 0, let v := modeCoeff (psi w φ) k l r -
        (if (k : ℝ) ≤ p then growthCoeff w (modeOrientation l ∘ z 0) (modeCoeff (psi w h) k l) else 0) •
          modeOrientation l (z 1 r)
      |v 0| ≤ C * A * ((1 + r) ^ p * (1 + Real.log (1 + r))) ∧
      |v 1| ≤ C * A * ((1 + r) ^ max q (p - 2) * (1 + Real.log (1 + r))) := by
  obtain ⟨C, hC⟩ := higher_green hw hk hz hs hp hq
  refine ⟨C, fun {h φ A} hf hφ he hlo r hr => ?_⟩
  have hk₀ : k ≠ 0 := by omega
  have hu := isRegularMode_planarModeCoeff hw hφ he hlo k l
  have hσ : (if k = 0 then 1 else l.sign) = l.sign := ite_eq_right hk₀
  rw [hσ] at hu
  have hu' := hu.orient
  simp only [planarModeCoeff, ite_eq_right hk₀] at hu'
  have hest := hC (hf.orient l) hu' r hr
  have hcoeff : growthCoeff w (z 0) (modeOrientation l ∘ modeCoeff (psi w h) k l) =
      growthCoeff w (modeOrientation l ∘ z 0) (modeCoeff (psi w h) k l) := by
    simp only [growthCoeff, Function.comp_apply, inner_modeOrientation]
  rw [hcoeff] at hest
  let c := if (k : ℝ) ≤ p then growthCoeff w (modeOrientation l ∘ z 0) (modeCoeff (psi w h) k l) else 0
  have hv : modeOrientation l (modeCoeff (psi w φ) k l r - c • modeOrientation l (z 1 r)) =
      modeOrientation l (modeCoeff (psi w φ) k l r) - c • z 1 r := by
    rw [map_sub, map_smul, modeOrientation_modeOrientation]
  change |(modeOrientation l (modeCoeff (psi w φ) k l r) - c • z 1 r) 0| ≤ _ ∧
    |(modeOrientation l (modeCoeff (psi w φ) k l r) - c • z 1 r) 1| ≤ _ at hest
  rwa [← hv, abs_modeOrientation_apply, abs_modeOrientation_apply] at hest

/-- The high-mode tail of a planar solution inherits the source's rapid angular decay. -/
theorem exists_planar_high_tail_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) {p q : ℝ} (hq : q ≤ p)
    (n : ℕ) : ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {h φ : ℝ² → ℂ} {A : ℝ}, ContDiff ℝ ∞ h → HasCompactSupport h → HasOrder w n A (p - 2) q 0 h →
      ContDiff ℝ ∞ φ → (∀ y, linearizedOp w φ y = h y) → HasLowGrowth w φ →
      ∀ (k : ℕ), K ≤ k → ∀ (l : ModeType) r, 0 < r →
      |planarModeCoeff (psi w φ) k l r 0| ≤ C * A / (max 1 (k : ℝ)) ^ n * (1 + r) ^ p ∧
      |planarModeCoeff (psi w φ) k l r 1| ≤ (1 + k) * (C * A / (max 1 (k : ℝ)) ^ n) * (1 + r) ^ max q (p - 2) := by
  obtain ⟨K, B, hK⟩ := uniform_high_tail hw hq
  obtain ⟨D, hD, hD'⟩ := exists_planar_mode_source hw n
  let C := max B 0 * D
  refine ⟨K, C, by dsimp [C]; positivity, fun {h φ A} hh hhc ho hφ he hlo k hk l r hr => ?_⟩
  have hA := (norm_nonneg _).trans (ho.core 0 (Nat.zero_le _) 0 (by norm_num))
  let M := D * A / (max 1 (k : ℝ)) ^ n
  let σ := if k = 0 then (1 : ℝ) else l.sign
  have hσ : σ ^ 2 = 1 := by by_cases hk : k = 0 <;> cases l <;> simp [σ, hk, ModeType.sign]
  have hu := isRegularMode_planarModeCoeff hw hφ he hlo k l
  obtain ⟨h₁, h₂⟩ := hK k hk σ hσ (hD' hh hhc ho k l) hu r hr
  have hBM : B * M ≤ C * A / (max 1 (k : ℝ)) ^ n :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by dsimp [M]; positivity)).trans_eq (by unfold M C; ring)
  have hbase : 1 < 1 + r := by linarith
  have hpow (s : ℝ) : r * (1 + r) ^ (s - 1) ≤ (1 + r) ^ s := by
    have he := Real.rpow_add_one (show 1 + r ≠ 0 by positivity) (s - 1)
    rw [sub_add_cancel] at he
    rw [he]
    exact (mul_le_mul_of_nonneg_right (show r ≤ 1 + r by linarith)
      (Real.rpow_nonneg (by positivity) _)).trans_eq (by ring)
  have hmax s (hs : s ≤ max q (p - 2)) : r * (1 + r) ^ (s - 1) ≤ (1 + r) ^ max q (p - 2) :=
    (hpow s).trans (Real.rpow_le_rpow_of_exponent_le hbase.le hs)
  have hC₀ : 0 ≤ C * A / (max 1 (k : ℝ)) ^ n := by unfold C; positivity
  refine ⟨h₁.trans ((mul_le_mul_of_nonneg_right hBM (by positivity)).trans
    (mul_le_mul_of_nonneg_left (hpow p) hC₀)), h₂.trans ((mul_le_mul_of_nonneg_right hBM (by positivity)).trans ?_)⟩
  have he₃ : p - 3 = p - 2 - 1 := by ring
  rw [he₃]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hmax (p - 2) (le_max_right ..)) (by positivity : 0 ≤ (k : ℝ)))
    (hmax q (le_max_left ..))
  exact (mul_le_mul_of_nonneg_left h hC₀).trans_eq (by ring)

end GPFilament
