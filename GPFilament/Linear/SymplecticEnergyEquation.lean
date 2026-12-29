/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.Lift
public import GPFilament.Linear.Moving
import all GPFilament.Linear.LiftIdentities
import GPFilament.Analysis.Sobolev
import all GPFilament.Analysis.SchrodingerCauchy

/-! # The symplectic pairing along the moving equation -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.SymplecticEnergy

open Moving LiftIdentities Schrodinger Sobolev
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem lift_slab {K : ℝ} {B : FilamentData} (H : IsMovingTube K B)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    IsSlabSobolev B.T (fun x t ↦ B.lift t a x) :=
  (lift_smooth H (show ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s)
    (univ ×ˢ Icc 0 B.T) from (ha.comp contDiff_fst).contDiffOn) (fun _ _ ↦ hp)).2.1

theorem pairing_deriv {c T : ℝ} (hc : 0 < c) (hT : 0 < T)
    {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {k h F : ℝ³ → ℝ → ℂ} (hk : IsSlabSobolev T k) (hh : IsSlabSobolev T h)
    (hF : IsSlabSobolev T F)
    (heq : IsSchrodingerSolution c T (fun x t ↦ 1-2*‖V x t‖^2) (fun x t ↦ -V x t^2) F h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ x, ⟪Complex.I * k x r,h x r⟫_ℝ)
      ((c * (∫ x, ⟪Complex.I * movingDeriv T Y θ k x t,h x t⟫_ℝ) -
        movingForm c (V · t) (Y · t) (θ · t) (k · t) (h · t) -
        (∫ x, ⟪k x t,F x t⟫_ℝ))/c) (Icc 0 T) t := by
  let J (x : ℝ³) (r : ℝ) := Complex.I * k x r
  have hJ : IsSlabSobolev T J :=
    (slab_products hT (scale_bounded T Complex.I) hk hk).1
  have hdt {f : ℝ³ → ℝ → ℂ} (hf : IsSlabSobolev T f) :
      Envelope T 2 (dt T f) :=
    (slab_envelope hT (time_sobolev hT hf)).congr (fun x _ hs ↦ time_eq hT hf.1 hs x)
  have hJr (r : ℝ) (hr : r ∈ Icc 0 T) := slab_smooth_slice hT hJ hr
  have hhr (r : ℝ) (hr : r ∈ Icc 0 T) := slab_smooth_slice hT hh hr
  have hd := hasDerivIntegral (((hdt hJ).inner (slab_envelope hT hh)).add
    ((slab_envelope hT hJ).inner (hdt hh)))
    (fun r hr ↦ l1_inner (l2 (hJr r hr)) (l2 (hhr r hr)))
    (fun x r hr ↦ by
      have ha := time_deriv hT hJ.1 hr x
      have hb := time_deriv hT hh.1 hr x
      simpa only [dt, time_eq hT hJ.1 hr, time_eq hT hh.1 hr, add_comm] using ha.inner ℝ hb) ht
  apply hd.congr_deriv
  let X := transport (Y · t) (θ · t)
  let A := movingOperator c (V · t) (Y · t) (θ · t) (h · t)
  have hJt := hJr t ht
  have hht := hhr t ht
  have hkt := slab_smooth_slice hT hk ht
  have hFt := slab_smooth_slice hT hF ht
  have hDJ (x : ℝ³) : dt T J x t + X (J · t) x = Complex.I * movingDeriv T Y θ k x t := by
    change movingDeriv T Y θ J x t = _
    have hd' := ((time_deriv hT hk.1 ht x).const_mul Complex.I).derivWithin
      (uniqueDiffOn_Icc hT _ ht)
    rw [time_eq hT hk.1 ht] at hd'
    change derivWithin (J x) (Icc 0 T) t = _ at hd'
    have hdx := ((hkt.1.differentiable (by simp) x).hasFDerivAt.const_mul Complex.I).fderiv
    change fderiv ℝ (J · t) x = _ at hdx
    rw [movingDeriv,hd']
    unfold movingDeriv transport
    rw [hdx]
    simp only [J,smul_apply,smul_eq_mul]
    ring
  have hD (x : ℝ³) : c * ⟪J x t,movingDeriv T Y θ h x t⟫_ℝ =
      -⟪A x,k x t⟫_ℝ - ⟪F x t,k x t⟫_ℝ := by
    have H := mass_pair hc (equation_moving (Y := Y) (θ := θ) heq ht x) (J x t)
    have hJ' : Complex.I * J x t = -k x t := by
      change Complex.I * (Complex.I * k x t) = _
      rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]
    rw [hJ',inner_neg_right,inner_neg_right] at H
    rw [H]
    field_simp [hc.ne']
    ring
  have hX := transport_skew hT H ht hJt hht
  have hiJ' : Integrable (fun x ↦ ⟪dt T J x t,h x t⟫_ℝ) :=
    (hdt hJ |>.inner (slab_envelope hT hh)).integrable ht
  have hih' : Integrable (fun x ↦ ⟪J x t,dt T h x t⟫_ℝ) :=
    ((slab_envelope hT hJ).inner (hdt hh)).integrable ht
  have hXJ := l1_inner (transport_firstOrder hT H ht hJt).value (l2 hht)
  have hXh := l1_inner (l2 hJt) (transport_firstOrder hT H ht hht).value
  have hA := movingForm_eq_operator (c := c) hT H ht hht hkt
  have hForce := l1_inner (l2 hFt) (l2 hkt)
  have hM : (∫ x, ⟪Complex.I * movingDeriv T Y θ k x t,h x t⟫_ℝ) =
      (∫ x, ⟪dt T J x t,h x t⟫_ℝ) + (∫ x, ⟪X (J · t) x,h x t⟫_ℝ) := by
    simp_rw [← hDJ,inner_add_left]
    exact integral_add hiJ' hXJ
  have hOp : c * ((∫ x, ⟪J x t,dt T h x t⟫_ℝ) + (∫ x, ⟪J x t,X (h · t) x⟫_ℝ)) =
      -movingForm c (V · t) (Y · t) (θ · t) (h · t) (k · t) -
        (∫ x, ⟪F x t,k x t⟫_ℝ) := by
    rw [← integral_add hih' hXh, ← integral_const_mul, hA.2.2]
    simp_rw [← inner_add_right]
    change (∫ x, c * ⟪J x t,movingDeriv T Y θ h x t⟫_ℝ) = _
    simp_rw [hD]
    have hAi : Integrable (fun x ↦ -⟪A x,k x t⟫_ℝ) := hA.2.1.neg
    rw [integral_sub hAi hForce,integral_neg]
  rw [integral_add hiJ' hih', hM, form_symm c (V · t) (Y · t) (θ · t) (k · t) (h · t),
    show (∫ x, ⟪k x t,F x t⟫_ℝ) = ∫ x, ⟪F x t,k x t⟫_ℝ by simp_rw [real_inner_comm (k _ _)],
    eq_div_iff hc.ne']
  change (∫ x, ⟪J x t,X (h · t) x⟫_ℝ) = -(∫ x, ⟪X (J · t) x,h x t⟫_ℝ) at hX
  rw [hX] at hOp
  linear_combination hOp

end GPFilament.SymplecticEnergy

end
