/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Expansion
public import GPFilament.Phase.ProjectionPolar
public import GPFilament.Phase.ProjectionAverages
import GLSolvability.Preliminaries.MeasureTheory.Integral.EuclideanPolar

@[expose] public noncomputable section

open MeasureTheory Set Function
open scoped ContDiff InnerProductSpace Real Matrix Interval

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The components of a vector in the normal frame. -/
def normalComponents (e₁ e₂ : ℝ → ℝ³) (s : ℝ) (x : ℝ³) : ℝ² := !₂[⟪x, e₁ s⟫_ℝ, ⟪x, e₂ s⟫_ℝ]

/-- The drift in the first inner source, with the polar-angle field subtracted. -/
def firstDrift (L ε : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (z : ℝ²) : ℝ² :=
  -|Real.log ε| • normalComponents e₁ e₂ s (X s) +
    (2 : ℝ) • (normalComponents e₁ e₂ s (loopBiotSavart L c (tubePoint c e₁ e₂ s z)) - polarField z)

/-- The first inner source in the normal plane. -/
def firstSource (w : ℝ → ℝ) (L lam ε : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) (y : ℝ²) : ℂ :=
  Complex.I * fderiv ℝ (vortex w) y (firstDrift L ε c e₁ e₂ X s (ε • y)) -
    (deriv w ‖y‖ * ⟪normalCurvature lam c e₁ e₂ s, y⟫_ℝ / ‖y‖ ^ 2 : ℝ) *
      ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)

/-- The two real translation moments of a source on the disc of radius `R`. -/
def translationMoment (w : ℝ → ℝ) (R : ℝ) (H : ℝ² → ℂ) : ℝ² :=
  !₂[∫ y in Metric.ball 0 R, ⟪H y, fderiv ℝ (vortex w) y (EuclideanSpace.single 0 1)⟫_ℝ,
    ∫ y in Metric.ball 0 R, ⟪H y, fderiv ℝ (vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ]

/-- The left side of the curve equation in the normal frame. -/
def curveDefect (w : ℝ → ℝ) (L lam ε R : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) : ℝ² :=
  -|Real.log ε| • normalComponents e₁ e₂ s (X s) +
    (Real.log (L * lam / ε) + coreConstant w R) • rotPlane (normalCurvature lam c e₁ e₂ s) +
    normalComponents e₁ e₂ s (loopField L c s)

theorem normalComponents_add (e₁ e₂ : ℝ → ℝ³) (s : ℝ) (x y : ℝ³) :
    normalComponents e₁ e₂ s (x+y) = normalComponents e₁ e₂ s x + normalComponents e₁ e₂ s y := by
  ext j
  fin_cases j <;> simp [normalComponents, inner_add_left]

theorem normalComponents_smul (e₁ e₂ : ℝ → ℝ³) (s a : ℝ) (x : ℝ³) :
    normalComponents e₁ e₂ s (a • x) = a • normalComponents e₁ e₂ s x := by
  ext j
  fin_cases j <;> simp [normalComponents, real_inner_smul_left]

theorem normalComponents_sub (e₁ e₂ : ℝ → ℝ³) (s : ℝ) (x y : ℝ³) :
    normalComponents e₁ e₂ s (x-y) = normalComponents e₁ e₂ s x - normalComponents e₁ e₂ s y := by
  ext j
  fin_cases j <;> simp [normalComponents, inner_sub_left]

theorem normalComponents_frame {lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ) (a : ℝ²) :
    normalComponents e₁ e₂ s (a 0 • e₁ s + a 1 • e₂ s) = a := by
  have H := orthonormal_iff_ite.mp (hf.orthonormal s)
  have h₀ : ⟪e₁ s,e₁ s⟫_ℝ = 1 := by simpa using H 0 0
  have h₁ : ⟪e₂ s,e₂ s⟫_ℝ = 1 := by simpa using H 1 1
  have h₀₁ : ⟪e₁ s,e₂ s⟫_ℝ = 0 := by simpa using H 0 1
  have h₁₀ : ⟪e₂ s,e₁ s⟫_ℝ = 0 := by simpa using H 1 0
  rw [real_inner_self_eq_norm_sq] at h₀ h₁
  ext j
  fin_cases j <;> simp [normalComponents, inner_add_left, real_inner_smul_left, h₀,h₁,h₀₁,h₁₀]

/-- The normal drift is an explicit leading part plus twice the normal component
of the Biot–Savart remainder. -/
theorem firstDrift_eq_main_add_remainder {L lam ε : ℝ} {c e₁ e₂ X : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²) :
    let k := normalCurvature lam c e₁ e₂ s
    firstDrift L ε c e₁ e₂ X s z =
      -|Real.log ε| • normalComponents e₁ e₂ s (X s) +
      (Real.log (L * lam / ‖z‖) - 1) • rotPlane k + ⟪k,z⟫_ℝ • polarField z +
      normalComponents e₁ e₂ s (loopField L c s) +
      (2 : ℝ) • normalComponents e₁ e₂ s (loopBiotSavart L c (tubePoint c e₁ e₂ s z) -
        biotSavartMain L lam c e₁ e₂ s z) := by
  dsimp only [firstDrift]
  rw [normalComponents_sub]
  unfold biotSavartMain
  rw [normalComponents_add, normalComponents_frame hf, normalComponents_smul]
  module

/-- The polar profile of each projected component of the first inner source. -/
theorem firstSource_translation_pairing_polar {w : ℝ → ℝ} (hw : IsVortexProfile w)
    (L lam ε : ℝ) (c e₁ e₂ X : ℝ → ℝ³) (s : ℝ) {r : ℝ} (hr : 0 < r)
    (θ : ℝ) (j : Fin 2) :
    let y := EuclideanSpace.polar r θ
    let k := normalCurvature lam c e₁ e₂ s
    ⟪firstSource w L lam ε c e₁ e₂ X s y,
        fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ =
      (w r * deriv w r / r) * rotPlane (firstDrift L ε c e₁ e₂ X s (ε • y)) j -
      (deriv w r * ⟪k, y⟫_ℝ / r) * deriv w r * (!₂[Real.cos θ,Real.sin θ] : ℝ²) j := by
  let y := EuclideanSpace.polar r θ
  let k := normalCurvature lam c e₁ e₂ s
  have hn : ‖y‖ = r := (EuclideanSpace.norm_polar r θ).trans (abs_of_pos hr)
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  have hW : vortex w y = (w r : ℂ) * Complex.exp (θ * Complex.I) :=
    GLSolvability.vortex_polar w hr θ
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hwC : (w r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw.pos hr).ne'
  have hcoord : (y 0 : ℂ) + (y 1 : ℂ) * Complex.I = (r : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [vortex,ite_eq_right hy,hn] at hW
    have H := (div_eq_iff hrC).mp hW
    apply mul_left_cancel₀ hwC
    rw [H]
    ring
  change ⟪firstSource w L lam ε c e₁ e₂ X s y,_⟫_ℝ = _
  rw [firstSource,hn,hcoord,inner_sub_left,drift_translation_pairing_polar hw hr]
  have hc : ((deriv w r * ⟪k,y⟫_ℝ / r^2 : ℝ) : ℂ) * ((r : ℂ) * Complex.exp (θ*Complex.I)) =
      ((deriv w r * ⟪k,y⟫_ℝ / r : ℝ) : ℂ) * Complex.exp (θ*Complex.I) := by
    push_cast
    field_simp
  rw [show normalCurvature lam c e₁ e₂ s = k from rfl,hc]
  have H := curvature_translation_pairing_polar hw hr θ (deriv w r * ⟪k,y⟫_ℝ / r) j
  rw [neg_mul,inner_neg_left] at H
  rw [show ⟪((deriv w r * ⟪k,y⟫_ℝ / r : ℝ) : ℂ) * Complex.exp (θ*Complex.I),
      fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ =
      (deriv w r * ⟪k,y⟫_ℝ / r) * deriv w r * (!₂[Real.cos θ,Real.sin θ] : ℝ²) j by
        linarith only [H] ]
  rfl

/-- The normal-frame components are bounded in terms of the ambient norm. -/
theorem norm_normalComponents_le {lam : ℝ} {c e₁ e₂ : ℝ → ℝ³}
    (hf : IsFramedCurve lam c e₁ e₂) (s : ℝ) (x : ℝ³) :
    ‖normalComponents e₁ e₂ s x‖ ≤ 2 * ‖x‖ := by
  have H := (orthonormal_iff_ite.mp (hf.orthonormal s))
  have h₀ : ‖e₁ s‖ = 1 := by
    have H₀ : ⟪e₁ s,e₁ s⟫_ℝ = 1 := by simpa using H 0 0
    rw [real_inner_self_eq_norm_sq] at H₀
    nlinarith [norm_nonneg (e₁ s)]
  have h₁ : ‖e₂ s‖ = 1 := by
    have H₁ : ⟪e₂ s,e₂ s⟫_ℝ = 1 := by simpa using H 1 1
    rw [real_inner_self_eq_norm_sq] at H₁
    nlinarith [norm_nonneg (e₂ s)]
  have H₀ := abs_real_inner_le_norm x (e₁ s)
  have H₁ := abs_real_inner_le_norm x (e₂ s)
  rw [h₀,mul_one] at H₀
  rw [h₁,mul_one] at H₁
  apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
  rw [← pow_two ‖normalComponents e₁ e₂ s x‖, ← pow_two (2 * ‖x‖), EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [normalComponents,Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs]
  nlinarith [pow_le_pow_left₀ (abs_nonneg _) H₀ 2,pow_le_pow_left₀ (abs_nonneg _) H₁ 2,
    sq_nonneg ‖x‖]

/-- The order-zero estimate for the normal Biot–Savart remainder after
rescaling to the inner variable. -/
theorem projection_remainder_pointwise {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N : ℕ} {C ρ₀ L : ℝ} {K : Set P} {lam : P → ℝ} {γ e₁ e₂ : ℝ → P → ℝ³}
    (hC : 0 ≤ C)
    (h : IsTubeSymbol N C ρ₀ 1 1 K fun s v z ↦
      loopBiotSavart L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) -
        biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z)
    (s : ℝ) {v : P} (hv : v ∈ K) (hf : IsFramedCurve (lam v) (γ · v) (e₁ · v) (e₂ · v))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ Real.exp (-1)) (y : ℝ²)
    (hy : y ≠ 0) (hρ : ε * ‖y‖ < ρ₀) :
    ‖normalComponents (e₁ · v) (e₂ · v) s
      (loopBiotSavart L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s (ε • y)) -
        biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s (ε • y))‖ ≤
      4 * C * ε * |Real.log ε| * (‖y‖ * (1+|Real.log ‖y‖|)) := by
  let z := ε • y
  have hn : ‖z‖ = ε * ‖y‖ := by rw [show z = ε • y from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have H := h.bound 0 0 (Nat.zero_le _) s v hv z (by rw [hn]; positivity) (by rw [hn]; exact hρ)
  have Hb : ‖loopBiotSavart L (γ · v) (tubePoint (γ · v) (e₁ · v) (e₂ · v) s z) -
        biotSavartMain L (lam v) (γ · v) (e₁ · v) (e₂ · v) s z‖ ≤
      C * (ε * ‖y‖ * (1+|Real.log (ε*‖y‖)|)) := by
    simpa [hn,mul_assoc] using H
  refine (norm_normalComponents_le hf s _).trans ?_
  calc
    _ ≤ 2 * (C * (ε * ‖y‖ * (1+|Real.log (ε*‖y‖)|))) :=
      mul_le_mul_of_nonneg_left Hb (by norm_num)
    _ ≤ 2 * (C * (2 * ε * |Real.log ε| * (‖y‖ * (1+|Real.log ‖y‖|)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (projection_scaled_log_bound hε hy₀ hε₁) hC) (by norm_num)
    _ = _ := by ring

/-- Formula for scalar disc integrals in the polar coordinates used by the
translation projections. -/
theorem projection_integral_ball_polar {R : ℝ} (hR : 0 ≤ R) {f : ℝ² → ℝ}
    (hf : IntegrableOn f (Metric.ball 0 R)) :
    (∫ y in Metric.ball 0 R, f y) =
      ∫ r in (0:ℝ)..R, ∫ θ in -Real.pi..Real.pi, r * f (EuclideanSpace.polar r θ) := by
  let F (r : ℝ) := ∫ θ in -Real.pi..Real.pi, r * f (EuclideanSpace.polar r θ)
  change _ = ∫ r in (0:ℝ)..R, F r
  rw [← integral_indicator Metric.isOpen_ball.measurableSet,
    EuclideanSpace.integral_eq_integral_polar_iterated (hf.integrable_indicator Metric.isOpen_ball.measurableSet)]
  have he : (∫ r in Ioi (0:ℝ), ∫ θ in Ioo (-Real.pi) Real.pi,
      r • (Metric.ball (0 : ℝ²) R).indicator f !₂[r * Real.cos θ,r * Real.sin θ]) =
        ∫ r in Ioi (0:ℝ), (Iio R).indicator F r := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ ?_)
    have hr₀ : 0 < r := hr
    have H (θ : ℝ) : EuclideanSpace.polar r θ ∈ Metric.ball 0 R ↔ r < R := by
      rw [Metric.mem_ball,dist_zero_right,EuclideanSpace.norm_polar,abs_of_pos hr₀]
    by_cases h : r < R
    · rw [indicator_of_mem h]
      unfold F
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ _
      change r * (Metric.ball (0 : ℝ²) R).indicator f (EuclideanSpace.polar r θ) = _
      rw [indicator_of_mem ((H θ).2 h)]
    · rw [indicator_of_notMem h]
      calc
        _ = ∫ _θ in Ioo (-Real.pi) Real.pi, (0:ℝ) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro θ _
          change r * (Metric.ball (0 : ℝ²) R).indicator f (EuclideanSpace.polar r θ) = 0
          rw [indicator_of_notMem (fun hy ↦ h ((H θ).1 hy)),mul_zero]
        _ = _ := integral_zero _ _
  rw [he,integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,
    show (Iio R ∩ Ioi (0:ℝ)) = Ioo 0 R from by ext r; simp [and_comm],
    intervalIntegral.integral_of_le hR,integral_Ioc_eq_integral_Ioo]

/-- A spatially constant drift contributes exactly the boundary profile factor
times its rotated value. -/
theorem translationMoment_constant_drift {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {R : ℝ} (hR : 0 ≤ R) (a : ℝ²) :
    translationMoment w R (fun y ↦ Complex.I * fderiv ℝ (vortex w) y a) =
      (Real.pi * w R ^ 2) • rotPlane a := by
  have H (j : Fin 2) :
      (∫ y in Metric.ball (0 : ℝ²) R,
        ⟪Complex.I * fderiv ℝ (vortex w) y a,
          fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ) =
        (Real.pi * w R ^ 2) * rotPlane a j := by
    let f (y : ℝ²) := ⟪Complex.I * fderiv ℝ (vortex w) y a,
        fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ
    have Hc := hw.contDiff_vortex.continuous_fderiv_apply (by simp)
    have hc : Continuous f :=
      (continuous_const.mul (Hc.comp (continuous_id.prodMk continuous_const))).inner
        (Hc.comp (continuous_id.prodMk continuous_const))
    have hi : IntegrableOn f (Metric.ball 0 R) :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) R)).mono_set
        Metric.ball_subset_closedBall
    change (∫ y in Metric.ball (0 : ℝ²) R, f y) = _
    rw [projection_integral_ball_polar hR hi,intervalIntegral.integral_of_le hR]
    have he (r : ℝ) (hr : r ∈ Ioc 0 R) :
        (∫ θ in -Real.pi..Real.pi, r * f (EuclideanSpace.polar r θ)) =
          (2 * Real.pi * rotPlane a j) * (w r * deriv w r) := by
      have hp (θ : ℝ) : r * f (EuclideanSpace.polar r θ) =
          w r * deriv w r * rotPlane a j := by
        unfold f
        rw [drift_translation_pairing_polar hw hr.1]
        change r * ((w r * deriv w r / r) * rotPlane a j) = _
        field_simp [hr.1.ne']
      simp_rw [hp]
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc he,integral_const_mul,
      ← intervalIntegral.integral_of_le hR,projection_radial_mass hw hR]
    ring
  ext j
  fin_cases j
  · exact H 0
  · exact H 1

/-- The part of the projected source depending on the assigned velocity
cancels the velocity term in the curve defect. -/
theorem projection_error_eq_zero_velocity {w : ℝ → ℝ} (hw : IsVortexProfile w)
    {L lam ε R : ℝ} (hR : 0 ≤ R) {c e₁ e₂ : ℝ → ℝ³} (X : ℝ → ℝ³) (s : ℝ)
    (hi : ∀ j : Fin 2, IntegrableOn (fun y ↦
      ⟪firstSource w L lam ε c e₁ e₂ 0 s y,
        fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ) (Metric.ball 0 R)) :
    translationMoment w R (firstSource w L lam ε c e₁ e₂ X s) -
      (Real.pi * w R ^ 2) • rotPlane (curveDefect w L lam ε R c e₁ e₂ X s) =
    translationMoment w R (firstSource w L lam ε c e₁ e₂ 0 s) -
      (Real.pi * w R ^ 2) • rotPlane (curveDefect w L lam ε R c e₁ e₂ 0 s) := by
  let d := -|Real.log ε| • normalComponents e₁ e₂ s (X s)
  let H (y : ℝ²) := Complex.I * fderiv ℝ (vortex w) y d
  let F := firstSource w L lam ε c e₁ e₂ 0 s
  have hd : normalComponents e₁ e₂ s ((0 : ℝ → ℝ³) s) = 0 := by
    ext j
    fin_cases j <;> simp [normalComponents]
  have hD (z : ℝ²) : firstDrift L ε c e₁ e₂ X s z = d + firstDrift L ε c e₁ e₂ 0 s z := by
    simp only [firstDrift,d,hd,smul_zero,zero_add]
  have hF : firstSource w L lam ε c e₁ e₂ X s = fun y ↦ H y + F y := by
    funext y
    have hh := hD (ε • y)
    simp only [firstSource,H,F,hh,map_add,mul_add]
    ring
  have hI (j : Fin 2) : IntegrableOn (fun y ↦
      ⟪H y, fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ) (Metric.ball 0 R) := by
    have Hc := hw.contDiff_vortex.continuous_fderiv_apply (by simp)
    have hc : Continuous (fun y ↦
        ⟪H y, fderiv ℝ (vortex w) y (EuclideanSpace.single j 1)⟫_ℝ) :=
      (continuous_const.mul (Hc.comp (continuous_id.prodMk continuous_const))).inner
        (Hc.comp (continuous_id.prodMk continuous_const))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) R)).mono_set
      Metric.ball_subset_closedBall
  have hm : translationMoment w R (fun y ↦ H y + F y) =
      translationMoment w R H + translationMoment w R F := by
    ext j
    fin_cases j
    · change (∫ y in Metric.ball 0 R,
        ⟪H y + F y, fderiv ℝ (vortex w) y (EuclideanSpace.single 0 1)⟫_ℝ) = _
      simp_rw [inner_add_left]
      exact integral_add (hI 0) (hi 0)
    · change (∫ y in Metric.ball 0 R,
        ⟪H y + F y, fderiv ℝ (vortex w) y (EuclideanSpace.single 1 1)⟫_ℝ) = _
      simp_rw [inner_add_left]
      exact integral_add (hI 1) (hi 1)
  have hc : curveDefect w L lam ε R c e₁ e₂ X s =
      d + curveDefect w L lam ε R c e₁ e₂ 0 s := by
    simp only [curveDefect,hd,smul_zero,zero_add,d]
    abel
  have hrot (x y : ℝ²) : rotPlane (x+y) = rotPlane x + rotPlane y := by
    ext j
    fin_cases j <;> simp [rotPlane,add_comm]
  rw [hF,hm,show translationMoment w R H = _ from translationMoment_constant_drift hw hR d,
    hc,hrot,smul_add]
  abel

def projectionBound (N : ℕ) (C : ℝ) (M : ℕ → ℝ) : ℝ :=
  ‖(innerSL ℝ : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ)‖ * (2:ℝ)^N * C *
    (∑ i ∈ Finset.range (N+1), |M i|) * 2

theorem projectionBound_nonneg {N : ℕ} {C : ℝ} (hC : 0 ≤ C) (M : ℕ → ℝ) :
    0 ≤ projectionBound N C M := by unfold projectionBound; positivity

theorem continuous_normalComponents (e₁ e₂ : ℝ → ℝ³) (s : ℝ) :
    Continuous (normalComponents e₁ e₂ s) := by
  unfold normalComponents
  fun_prop

/-- The order-one tube bound survives pairing with a bounded smooth frame
component, for all parameter derivatives within the requested order. -/
theorem projection_component_bound {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {N : ℕ} {C ρ₀ : ℝ} {M : ℕ → ℝ} {K : Set P} {e : ℝ → P → ℝ³}
    {f : ℝ → P → ℝ² → ℝ³} (hC : 0 ≤ C) (hK : UniqueDiffOn ℝ K)
    (hf : IsTubeSymbol N C ρ₀ 1 1 K f) (he : IsBoundedFamily N M K e) :
    ∀ {n : ℕ}, n ≤ N → ∀ {s : ℝ} {v : P}, v ∈ K →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ Real.exp (-1) → ∀ y : ℝ², y ≠ 0 → ε*‖y‖ < ρ₀ →
      ‖iteratedFDerivWithin ℝ n (fun p : ℝ × P ↦ ⟪f p.1 p.2 (ε • y),e p.1 p.2⟫_ℝ)
        (univ ×ˢ K) (s,v)‖ ≤ projectionBound N C M * ε * |Real.log ε| * (‖y‖ * (1+|Real.log ‖y‖|)) := by
  let A := ∑ i ∈ Finset.range (N+1), |M i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let I : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ := innerSL ℝ
  intro n hn s v hv ε hε hε₁ y hy hyρ
  let S : Set (ℝ × P) := univ ×ˢ K
  let z := ε • y
  have hz : ‖z‖ = ε * ‖y‖ := by rw [show z = ε • y from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
  have hy₀ : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hz₀ : 0 < ‖z‖ := by rw [hz]; positivity
  have hzρ : ‖z‖ < ρ₀ := hz.trans_lt hyρ
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod hK
  have hp : (s,v) ∈ S := ⟨mem_univ _,hv⟩
  have hfcont : ContDiffOn ℝ ∞ (fun p : ℝ × P ↦ f p.1 p.2 z) S :=
    hf.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun p hp ↦ ⟨hp,hz₀,hzρ⟩)
  let W := ‖z‖ * (1+|Real.log ‖z‖|)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hfb (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun p : ℝ × P ↦ f p.1 p.2 z) S (s,v)‖ ≤ C*W := by
    have H := hf.bound i 0 (by simpa using hi.trans hn) s v hv z hz₀ hzρ
    let Q := continuousMultilinearCurryFin0 ℝ ℝ² ℝ³
    have hc : Q ∘ (fun p : ℝ × P ↦ iteratedFDeriv ℝ 0 (f p.1 p.2) z) =
        (fun p : ℝ × P ↦ f p.1 p.2 z) := by
      funext p
      simp only [Function.comp_apply,Q,continuousMultilinearCurryFin0_apply,iteratedFDeriv_zero_apply]
    have hnorm := Q.norm_iteratedFDerivWithin_comp_left
      (fun p : ℝ × P ↦ iteratedFDeriv ℝ 0 (f p.1 p.2) z) hS hp i
    rw [hc] at hnorm
    rw [hnorm]
    simpa [S,W,mul_assoc] using H
  have heb (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i (uncurry e) S (s,v)‖ ≤ A :=
    ((he.bound i (hi.trans hn) (s,v) hp).trans (le_abs_self _)).trans
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (M j)) (Finset.mem_range.mpr (by omega)))
  have Hb := PhaseKernel.bilinear_iterated_bound I hS hp (hfcont.of_le (by simp))
    (he.smooth.of_le (by simp)) (mul_nonneg hC hW) hA hfb heb
  refine Hb.trans ?_
  have hpow : (2:ℝ)^n ≤ (2:ℝ)^N := pow_le_pow_right₀ (by norm_num) hn
  have hlog := projection_scaled_log_bound hε hy₀ hε₁
  rw [← hz] at hlog
  calc
    _ ≤ ‖I‖ * (2:ℝ)^N * (C*W) * A := by gcongr
    _ ≤ ‖I‖ * (2:ℝ)^N * (C * (2*ε*|Real.log ε| *(‖y‖*(1+|Real.log ‖y‖|)))) * A := by
      gcongr
    _ = _ := by dsimp [projectionBound,I,A]; ring

end GPFilament
