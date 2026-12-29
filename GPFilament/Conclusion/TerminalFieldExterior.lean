/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Conclusion.TerminalFieldJets
import GPFilament.Phase.SolidAngleCurve

/-! # Cancellation of the spatial carrier and the small-distance estimate -/

@[expose] public noncomputable section

open Set Metric Function Filter ContinuousLinearMap
open scoped ContDiff Topology InnerProductSpace Interval

namespace GPFilament.TerminalField

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def carrierSlope (L : ℝ) (γ : ℝ → ℝ³) (x : ℝ³) : ℝ³ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (innerSL ℝ (loopBiotSavart L γ x))

def fieldError (L : ℝ) (γ : ℝ → ℝ³) (U : ℝ³ → ℂ) (x : ℝ³) : ℝ³ →L[ℝ] ℂ :=
  fderiv ℝ U x - (Complex.I * U x) • carrierSlope L γ x

theorem carrierSlope_norm (L : ℝ) (γ : ℝ → ℝ³) (x : ℝ³) :
    ‖carrierSlope L γ x‖ ≤ ‖loopBiotSavart L γ x‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  change ‖(⟪loopBiotSavart L γ x,z⟫_ℝ : ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

theorem carrier_norm {L : ℝ} (hL : 0 < L) {γ : ℝ → ℝ³}
    (hγ : ContDiff ℝ ∞ γ) (hPer : Periodic γ L)
    {x : ℝ³} (hx : x ∉ range γ) (z : ℂ) :
    ‖loopPhase L γ x * Complex.exp z‖ = Real.exp z.re := by
  rw [norm_mul,(SolidAngle.phase_curve_local hL hγ hPer).2 x hx |>.1,one_mul,Complex.norm_exp]

theorem carrier_pullback {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 0 < L) {γ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ) (hPer : Periodic γ L)
    {U : ℝ³ → ℂ} {Z : E → ℝ³} {g : E → ℂ} {p : E} (hx : Z p ∉ range γ)
    (hU : DifferentiableAt ℝ U (Z p)) (hZ : DifferentiableAt ℝ Z p)
    (hg : DifferentiableAt ℝ g p)
    (he : (U ∘ Z) =ᶠ[𝓝 p] (fun q ↦ loopPhase L γ (Z q) * Complex.exp (g q))) :
    (fieldError L γ U (Z p)).comp (fderiv ℝ Z p) = (U (Z p)) • fderiv ℝ g p := by
  have hPhase := SolidAngle.phase_curve_local hL hγ hPer
  have hPh := ((hPhase.1.contDiffAt
    ((SolidAngle.exterior_open hL hγ.continuous hPer).mem_nhds hx)).differentiableAt (by simp))
  have hPhZ := hPh.hasFDerivAt.comp p hZ.hasFDerivAt
  have hgExp := ((Complex.hasDerivAt_exp (g p)).hasFDerivAt.restrictScalars ℝ).comp p hg.hasFDerivAt
  have hEq := (hU.hasFDerivAt.comp p hZ.hasFDerivAt).unique ((hPhZ.mul hgExp).congr_of_eventuallyEq he)
  ext z
  have h := congrArg (fun A : E →L[ℝ] ℂ ↦ A z) hEq
  change fderiv ℝ U (Z p) (fderiv ℝ Z p z) =
    loopPhase L γ (Z p) * (fderiv ℝ g p z * Complex.exp (g p)) +
      Complex.exp (g p) * fderiv ℝ (loopPhase L γ) (Z p) (fderiv ℝ Z p z) at h
  have hval : U (Z p) = loopPhase L γ (Z p)*Complex.exp (g p) := he.eq_of_nhds
  change fderiv ℝ U (Z p) (fderiv ℝ Z p z) -
    Complex.I * U (Z p) * (⟪loopBiotSavart L γ (Z p),fderiv ℝ Z p z⟫_ℝ : ℂ) =
    U (Z p)*fderiv ℝ g p z
  rw [h,hval,(hPhase.2 _ hx).2]
  ring

theorem biotSavart_le {L A r : ℝ} (hL : 0 < L) (hr : 0 < r)
    {γ : ℝ → ℝ³} {x : ℝ³} (hD : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ ≤ A)
    (hx : r ≤ infDist x (range γ)) :
    ‖loopBiotSavart L γ x‖ ≤ (L/2*‖Field.cross‖*A)/r^2 := by
  have hA := (norm_nonneg _).trans (hD 0 ⟨le_rfl,hL.le⟩)
  have hnorm (s : ℝ) : r ≤ ‖x-γ s‖ :=
    hx.trans (by simpa only [dist_eq_norm] using infDist_le_dist_of_mem (x := x) (mem_range_self s))
  unfold loopBiotSavart
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := L) (C := ‖Field.cross‖*A/r^2)
    (f := fun s ↦ (‖x-γ s‖^3)⁻¹ • Field.cross (deriv γ s) (x-γ s)) (fun s hs ↦ by
      have hs' : s ∈ Icc 0 L := Ioc_subset_Icc_self (by simpa only [uIoc_of_le hL.le] using hs)
      have hp := hr.trans_le (hnorm s)
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ (‖x-γ s‖^3)⁻¹*(‖Field.cross‖*A*‖x-γ s‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact ((Field.cross (deriv γ s)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right ((Field.cross.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (hD s hs') (norm_nonneg _))) (norm_nonneg _))
        _ = (‖Field.cross‖*A)/(‖x-γ s‖^2) := by field_simp [hp.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hr.le (hnorm s) _))
  simp only [sub_zero,abs_of_pos hL,Field.cross_apply] at H
  exact ((mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by ring))

theorem core_error {L ε r A B C : ℝ} (hL : 0 < L) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hr : 0 < r) (hrε : r ≤ 2*ε) {γ : ℝ → ℝ³} {U : ℝ³ → ℂ} {x : ℝ³}
    (hD : ∀ s ∈ Icc 0 L, ‖deriv γ s‖ ≤ A)
    (hx : r ≤ infDist x (range γ)) (hU : ‖U x‖ ≤ B) (hDU : ‖fderiv ℝ U x‖ ≤ C/ε) :
    |‖U x‖-1| + ‖fieldError L γ U x‖ ≤
      (8*(B+1+C)+2*B*(L/2*‖Field.cross‖*A))*ε/r^3 := by
  have hB := (norm_nonneg _).trans hU
  have hA := (norm_nonneg _).trans (hD 0 ⟨le_rfl,hL.le⟩)
  have hBS := biotSavart_le hL hr hD hx
  have hErr : ‖fieldError L γ U x‖ ≤ C/ε+B*((L/2*‖Field.cross‖*A)/r^2) := by
    refine (norm_sub_le ..).trans (add_le_add hDU ?_)
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul]
    exact mul_le_mul hU ((carrierSlope_norm _ _ _).trans hBS) (norm_nonneg _) hB
  have hM : |‖U x‖-1| ≤ B+1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (norm_nonneg _),abs_one]
    exact add_le_add_left hU 1
  have hr3 : r^3 ≤ 8*ε^3 := (pow_le_pow_left₀ hr.le hrε 3).trans_eq (by ring)
  have he3 : ε^3 ≤ ε^2 := by
    nlinarith only [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hε₁)]
  have he2 : ε^2 ≤ ε := by
    nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hc : 0 ≤ C := by
    have H := mul_nonneg ((norm_nonneg _).trans hDU) hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at H
  refine (add_le_add hM hErr).trans ?_
  apply (le_div_iff₀ (by positivity)).mpr
  have H₁ := mul_le_mul_of_nonneg_left (hr3.trans (mul_le_mul_of_nonneg_left (he3.trans he2) (by norm_num))) (show 0 ≤ B+1 by positivity)
  have H₂ := mul_le_mul_of_nonneg_left (hr3.trans (mul_le_mul_of_nonneg_left he3 (by norm_num))) (show 0 ≤ C/ε by positivity)
  have H₃ := mul_le_mul_of_nonneg_left hrε (show 0 ≤ B*(L/2*‖Field.cross‖*A) by positivity)
  have h₂ : (C/ε)*(8*ε^2) = 8*C*ε := by field_simp [hε.ne']
  have h₃ : B*((L/2*‖Field.cross‖*A)/r^2)*r^3 = B*(L/2*‖Field.cross‖*A)*r := by
    field_simp [hr.ne']
  rw [h₂] at H₂
  calc
    _ = (B+1)*r^3 + (C/ε)*r^3 + (B*((L/2*‖Field.cross‖*A)/r^2))*r^3 := by ring
    _ ≤ _ := by
      rw [h₃]
      nlinarith only [H₁,H₂,H₃]

end GPFilament.TerminalField
