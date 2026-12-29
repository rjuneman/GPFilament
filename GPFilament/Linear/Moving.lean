/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingEnergy

/-! # The moving form and its exact derivative -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace GPFilament

open Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- L4: the operator represents the form. -/
theorem movingForm_eq_operator {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
    Integrable (movingDensity c (V · t) (Y · t) (θ · t) h k) ∧ Integrable (fun x ↦ ⟪movingOperator c (V · t) (Y · t) (θ · t) h x, k x⟫_ℝ) ∧
      movingForm c (V · t) (Y · t) (θ · t) h k = ∫ x, ⟪movingOperator c (V · t) (Y · t) (θ · t) h x, k x⟫_ℝ := by
  exact operator_identity hT H ht hh (firstOrder hk)

/-- L4: the derivative of the form along a smooth path (`linear-eq-exactderivative`). -/
theorem movingForm_deriv {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev T h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (rateDensity c T V Y θ t (h · t)) ∧
      HasDerivWithinAt (fun t ↦ movingForm c (V · t) (Y · t) (θ · t) (h · t) (h · t))
        (formRate c T V Y θ t (h · t) + 2 * movingForm c (V · t) (Y · t) (θ · t) (h · t) (movingDeriv T Y θ h · t)) (Icc 0 T) t := by
  let q (x : ℝ³) (r : ℝ) := movingDensity c (V · r) (Y · r) (θ · r) (h · r) (h · r) x
  let E := eulerianRate c T V Y θ h
  let R := rateDensity c T V Y θ t (h · t)
  let M := movingDensity c (V · t) (Y · t) (θ · t) (h · t) (movingDeriv T Y θ h · t)
  let Q (x : ℝ³) := ∑ i, dx i (fun x ↦ Y x t i * q x t) x
  have hq (r : ℝ) (hr : r ∈ Icc 0 T) : Integrable (q · r) :=
    (movingForm_eq_operator hT H hr (slab_smooth_slice hT hh hr) (slab_smooth_slice hT hh hr)).1
  have hE := eulerianRate_envelope (c := c) hT H hh
  have hdiff := hasDerivIntegral hE hq (fun x r hr ↦ density_time_deriv hT H hh x hr) ht
  have hf := firstOrder (slab_smooth_slice hT hh ht)
  have hg := movingDeriv_firstOrder hT H ht hh
  have hMi : Integrable M := density_integrable (bounded_slice H.field ht) (bounded_velocity H ht)
    (bounded_phase H ht) hf.value hg.value hf.gradient hg.gradient
  have hQi : Integrable Q ∧ (∫ x, Q x) = 0 := density_flux_integral hT H hh ht
  have he (x : ℝ³) : E x t = R x + 2 * M x - Q x := rate_balance hT H hh ht x
  have hRi : Integrable R := by
    have hr : R = fun x ↦ E x t - 2 * M x + Q x := funext fun x ↦ by linarith [he x]
    rw [hr]
    exact (((hE.integrable ht).sub (hMi.const_mul 2)).add hQi.1)
  have hv : (∫ x, E x t) = (∫ x, R x) + 2 * ∫ x, M x := by
    simp_rw [he]
    have hsum : Integrable (fun x ↦ R x + 2 * M x) := hRi.add (hMi.const_mul 2)
    rw [integral_sub hsum hQi.1,integral_add hRi (hMi.const_mul 2),integral_const_mul,hQi.2,sub_zero]
  refine ⟨hRi,?_⟩
  change HasDerivWithinAt (fun t ↦ ∫ x, q x t) ((∫ x, R x) + 2 * ∫ x, M x) _ _
  rw [← hv]
  exact hdiff

/-- L4: the form along the linearised equation, with its forcing. -/
theorem moving_energy {c T : ℝ} (hc : 0 < c) (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {F Φ : ℝ³ → ℝ → ℂ} (hF : IsSlabSobolev T F) (hΦ : IsSlabSobolev T Φ)
    (hs : IsSchrodingerSolution c T (fun x t ↦ 1 - 2 * ‖V x t‖ ^ 2) (fun x t ↦ -V x t ^ 2) F Φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t ↦ movingForm c (V · t) (Y · t) (θ · t) (Φ · t) (Φ · t))
        (formRate c T V Y θ t (Φ · t) - 2 / c * movingForm c (V · t) (Y · t) (θ · t) (Φ · t) (fun x ↦ Complex.I * F x t)) (Icc 0 T) t ∧
      HasDerivWithinAt (fun t ↦ ∫ x, ‖Φ x t‖ ^ 2)
        (2 / c * (movingForm c (V · t) (Y · t) (θ · t) (Φ · t) (fun x ↦ Complex.I * Φ x t) + ∫ x, ⟪F x t, Complex.I * Φ x t⟫_ℝ)) (Icc 0 T) t := by
  let A := movingOperator c (V · t) (Y · t) (θ · t) (Φ · t)
  let u := (movingDeriv T Y θ Φ · t)
  let X := transport (Y · t) (θ · t) (Φ · t)
  let B := movingForm c (V · t) (Y · t) (θ · t) (Φ · t)
  let Ifield (x : ℝ³) := Complex.I * F x t
  let Ipath (x : ℝ³) := Complex.I * Φ x t
  have hP := slab_smooth_slice hT hΦ ht
  have hu := movingDeriv_firstOrder hT H ht hΦ
  have hX := mass_transport_zero hT H ht hP
  have hA (x : ℝ³) : Complex.I * c * u x = A x + F x t := equation_moving hs ht x
  have hBU := (operator_identity (c := c) hT H ht hP hu).2.2
  have hBF := (operator_identity (c := c) hT H ht hP
    ((firstOrder (slab_smooth_slice hT hF ht)).const_mul Complex.I)).2
  have hBP := (operator_identity (c := c) hT H ht hP ((firstOrder hP).const_mul Complex.I)).2
  have hwork : B u = -(1/c) * B Ifield := by
    rw [show B u = ∫ x, ⟪A x,u x⟫_ℝ from hBU, show B Ifield = ∫ x, ⟪A x,Ifield x⟫_ℝ from hBF.2]
    have he (x : ℝ³) := work_pair hc (hA x)
    simp_rw [he]
    rw [integral_const_mul]
  have hcoef : formRate c T V Y θ t (Φ · t) - 2/c * B Ifield =
      formRate c T V Y θ t (Φ · t) + 2 * B u := by rw [hwork]; ring
  refine ⟨?_,?_⟩
  · change HasDerivWithinAt _ (formRate c T V Y θ t (Φ · t) - 2/c * B Ifield) _ _
    rw [hcoef]
    exact (movingForm_deriv hT H hΦ ht).2
  · have hmu : Integrable (fun x ↦ ⟪Φ x t,u x⟫_ℝ) := l1_inner (l2 hP) hu.value
    have hFΦ : Integrable (fun x ↦ ⟪F x t,Ipath x⟫_ℝ) :=
      l1_inner (l2 (slab_smooth_slice hT hF ht)) ((l2 hP).const_mul Complex.I)
    have he (x : ℝ³) : ⟪Φ x t,dt T Φ x t⟫_ℝ = ⟪Φ x t,u x⟫_ℝ - ⟪Φ x t,X x⟫_ℝ := by
      change _ = ⟪Φ x t,dt T Φ x t + X x⟫_ℝ - _
      rw [inner_add_right,add_sub_cancel_right]
    have hL : (∫ x, 2 * ⟪Φ x t,dt T Φ x t⟫_ℝ) = 2/c * (B Ipath + ∫ x, ⟪F x t,Ipath x⟫_ℝ) := by
      rw [integral_const_mul]
      simp_rw [he]
      rw [integral_sub hmu hX.1,hX.2,sub_zero]
      have eq (x : ℝ³) := mass_pair hc (hA x) (Φ x t)
      simp_rw [eq]
      rw [integral_const_mul,integral_add hBP.1 hFΦ,← hBP.2]
      ring
    change HasDerivWithinAt _ (2/c * (B Ipath + ∫ x, ⟪F x t,Ipath x⟫_ℝ)) _ _
    rw [← hL]
    exact mass_time_deriv hT hΦ ht

end GPFilament
