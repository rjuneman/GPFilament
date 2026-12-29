/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PositiveFormIdentities
public import GPFilament.Linear.EnergyPartsNorm
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalAdmissible
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalPolarization
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.LiftChart

/-! # The corrected energy and its polarized estimate -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff Matrix InnerProductSpace

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- L15 (`linear-eq-Qintro`): the form with the correction for the translations and the mass term, both with the factor `g`. -/
def FilamentData.fullEnergy (B : FilamentData) (t g : ℝ) (h : ℝ³ → ℂ) : ℝ :=
  movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h + g * B.c * B.coeffSq (B.symplecticCoeff t h) + g * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2

namespace PositiveForm

open Regional EnergyParts

theorem moment_density_integrable {w K B t} (H : IsStaticBackground w K B t)
    (Ht : IsMovingTube K B) {h : ℝ³ → ℂ} (hh : Continuous h) (s : ℝ) (i : Fin 2) :
    IntegrableOn (fun y ↦ B.area t s y * ⟪Complex.I * B.translation t i s y,h (B.point t s y)⟫_ℝ)
      (ball (0:ℝ²) B.R) := by
  let A (y : ℝ²) := ((s,y),t)
  have hc : Continuous A := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hm : MapsTo A univ (univ ×ˢ Icc 0 B.T) := fun _ _ ↦ ⟨mem_univ _,time_mem H⟩
  have ha := (LiftGeometry.area_smooth Ht).continuousOn.comp hc.continuousOn hm
  have htr := (LiftGeometry.translation_smooth Ht i).continuousOn.comp hc.continuousOn hm
  have hp : Continuous (fun y ↦ B.point t s y) :=
    ((Regional.point_smooth H).continuous.comp (continuous_const.prodMk continuous_id))
  have hcont : ContinuousOn
      (fun y ↦ B.area t s y * ⟪Complex.I * B.translation t i s y,h (B.point t s y)⟫_ℝ) univ :=
    ha.mul ((continuousOn_const.mul htr).inner (hh.comp hp).continuousOn)
  exact ((hcont.mono (subset_univ _)).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

theorem symplecticCoeff_linear {w K B t} (H : IsStaticBackground w K B t)
    (Ht : IsMovingTube K B) {h k : ℝ³ → ℂ} (hh : Continuous h) (hk : Continuous k) (a b : ℝ) :
    B.symplecticCoeff t (a • h+b • k) = a • B.symplecticCoeff t h+b • B.symplecticCoeff t k := by
  have hm (s : ℝ) :
      B.symplecticMoment t (a • h+b • k) s = a • B.symplecticMoment t h s+b • B.symplecticMoment t k s := by
    ext i
    change (∫ y in ball 0 B.R, B.area t s y *
        ⟪Complex.I * B.translation t i s y,(a • h+b • k) (B.point t s y)⟫_ℝ) =
      a*(∫ y in ball 0 B.R, B.area t s y * ⟪Complex.I * B.translation t i s y,h (B.point t s y)⟫_ℝ) +
      b*(∫ y in ball 0 B.R, B.area t s y * ⟪Complex.I * B.translation t i s y,k (B.point t s y)⟫_ℝ)
    have hI := (moment_density_integrable H Ht hh s i).const_mul a
    have hJ := (moment_density_integrable H Ht hk s i).const_mul b
    rw [← integral_const_mul,← integral_const_mul,← integral_add hI hJ]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      simp only [Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right]
      ring
  funext s
  unfold FilamentData.symplecticCoeff
  rw [hm s]
  ext i
  fin_cases i <;> simp [Matrix.mulVec_add,Matrix.mulVec_smul]

theorem coeffSq_smul (B : FilamentData) (r : ℝ) (f : ℝ → ℝ²) :
    B.coeffSq (r • f) = r^2*B.coeffSq f := by
  unfold FilamentData.coeffSq
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,intervalIntegral.integral_const_mul]
  ring

theorem coeffSq_pair (B : FilamentData) {u v : ℝ → ℝ²} (hu : Continuous u) (hv : Continuous v) :
    B.coeffSq (u+v)+B.coeffSq (u-v) = 2*B.coeffSq u+2*B.coeffSq v := by
  unfold FilamentData.coeffSq
  have hi : IntervalIntegrable (fun s ↦ ‖(u+v) s‖^2) volume 0 B.L :=
    ((hu.add hv).norm.pow 2).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun s ↦ ‖(u-v) s‖^2) volume 0 B.L :=
    ((hu.sub hv).norm.pow 2).intervalIntegrable _ _
  rw [← mul_add,← intervalIntegral.integral_add hi hj]
  simp only [Pi.add_apply,Pi.sub_apply,parallelogram_law_with_norm ℝ]
  have hi' : IntervalIntegrable (fun s ↦ ‖u s‖^2) volume 0 B.L := (hu.norm.pow 2).intervalIntegrable _ _
  have hj' : IntervalIntegrable (fun s ↦ ‖v s‖^2) volume 0 B.L := (hv.norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi' hj']
  ring

theorem mass_pair {u v : ℝ³ → ℂ} (hu : IsSobolevSmooth u) (hv : IsSobolevSmooth v) :
    mass (u+v)+mass (u-v) = 2*mass u+2*mass v := by
  unfold mass
  rw [← integral_add (mass_integrable (Regional.sobolevSmooth_add hu hv))
    (mass_integrable (Regional.sobolevSmooth_sub hu hv))]
  simp only [Pi.add_apply,Pi.sub_apply,parallelogram_law_with_norm ℝ]
  rw [integral_const_mul, integral_add (mass_integrable hu) (mass_integrable hv)]
  ring

theorem mass_smul (r : ℝ) (h : ℝ³ → ℂ) : mass (r • h) = r^2*mass h := by
  unfold mass
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]

theorem fullEnergy_polar {w K B t g} (H : IsStaticBackground w K B t)
    (Ht : IsMovingTube K B) (hg : 0 ≤ g) (hc : 0 ≤ B.c) {D C : ℝ}
    (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hQ : ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h → 0 ≤ B.fullEnergy t g h)
    (hb : ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h → Continuous (B.symplecticCoeff t h))
    (hdiag : ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      B.c*B.coeffSq (B.symplecticCoeff t h)+B.c^2*mass h ≤ D*B.fullEnergy t g h)
    (hUpper : ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h → B.fullEnergy t g h ≤ C*hNorm 1 h^2)
    {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
    |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h k| ≤
      (2*(1+g*D)*√C)*√(B.fullEnergy t g h)*hNorm 1 k := by
  let Q (u : Regional.admissible) := B.fullEnergy t g u
  let b (u v : Regional.admissible) := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) u v
  have hp (u v : Regional.admissible) : Q (u+v)+Q (u-v) ≤ 4*Q u+4*Q v := by
    let x := (u : ℝ³ → ℂ)
    let y := (v : ℝ³ → ℂ)
    have ha := symplecticCoeff_linear H Ht u.property.1.continuous v.property.1.continuous 1 1
    have hS := symplecticCoeff_linear H Ht u.property.1.continuous v.property.1.continuous 1 (-1)
    simp only [one_smul] at ha
    simp only [one_smul,neg_smul,← sub_eq_add_neg] at hS
    have hPa := coeffSq_pair B (hb u.property) (hb v.property)
    have hM := mass_pair u.property v.property
    have hB := movingForm_diagonal_pair H u.property v.property
    have he : B.fullEnergy t g (x+y)+B.fullEnergy t g (x-y) =
        2*B.fullEnergy t g x+2*B.fullEnergy t g y := by
      unfold FilamentData.fullEnergy
      rw [ha,hS]
      have hPa' := congrArg (fun z : ℝ ↦ (g*B.c)*z) hPa
      have hM' := congrArg (fun z : ℝ ↦ (g*B.c^2)*z) hM
      linarith only [hB,hPa',hM']
    change B.fullEnergy t g (x+y)+B.fullEnergy t g (x-y) ≤ 4*B.fullEnergy t g x+4*B.fullEnergy t g y
    rw [he]
    linarith only [hQ u.property,hQ v.property]
  have hs (r : ℝ) (u : Regional.admissible) : Q (r • u) = r^2*Q u := by
    let x := (u : ℝ³ → ℂ)
    have hS := symplecticCoeff_linear H Ht u.property.1.continuous u.property.1.continuous r 0
    rw [zero_smul,add_zero,zero_smul,add_zero] at hS
    have hB := Regional.movingForm_smul B t u.property u.property r r
    change B.fullEnergy t g (r • x) = r^2*B.fullEnergy t g x
    unfold FilamentData.fullEnergy
    rw [hB,hS,coeffSq_smul]
    change _ + g*B.c^2*mass (r • x) = _
    rw [mass_smul]
    ring
  have hdiag' (u : Regional.admissible) : |b u u| ≤ (1+g*D)*Q u := by
    have hU := hQ u.property
    have hV := mul_le_mul_of_nonneg_left (hdiag u.property) hg
    have hW : 0 ≤ B.c*B.coeffSq (B.symplecticCoeff t u)+B.c^2*mass u :=
      add_nonneg (mul_nonneg hc (Projections.coeffSq_nonneg H.scales.2.2.2.1.le H.scales.1.le _))
        (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ ↦ sq_nonneg _)))
    apply abs_le.mpr
    change 0 ≤ Q u at hU
    have h₀ : Q u = b u u + g*(B.c*B.coeffSq (B.symplecticCoeff t u)+B.c^2*mass u) := by
      unfold Q b FilamentData.fullEnergy
      ring
    exact ⟨by linarith only [h₀,hV,hU],by linarith only [h₀,hV,hU,mul_nonneg hg hW,mul_nonneg (mul_nonneg hg hD) hU]⟩
  have h := Regional.polarization_bound (Q := Q) (b := b) (by positivity)
    (fun u ↦ hQ u.property) hp hs
    (fun u v ↦ Regional.movingForm_polar H u.property v.property)
    (fun r d u v ↦ Regional.movingForm_smul B t u.property v.property r d)
    hdiag' (⟨h,hh⟩ : Regional.admissible) (⟨k,hk⟩ : Regional.admissible)
  have hK := (Real.sqrt_le_sqrt (hUpper hk)).trans_eq (by
    rw [Real.sqrt_mul hC,Real.sqrt_sq (Sobolev.hNorm_nonneg _ _)])
  refine h.trans ((mul_le_mul_of_nonneg_left hK (by dsimp only [Q]; positivity)).trans_eq ?_)
  dsimp only [Q]
  ring

end PositiveForm

end GPFilament

end
