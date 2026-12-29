/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftIdentitiesPointwise
public import GPFilament.Linear.LiftIdentitiesCommutator
public import GPFilament.Linear.LiftIdentitiesSlab
import all GPFilament.Analysis.RoughSlab
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Exact identities for the lifts -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace GPFilament

open Moving LiftIdentities

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem add_space_deriv {f g : ℝ³ → ℂ} {x : ℝ³}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
  (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv

private theorem form_symm (c : ℝ) (V : ℝ³ → ℂ) (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (f g : ℝ³ → ℂ) :
    movingForm c V Y θ f g = movingForm c V Y θ g f := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [movingDensity, real_inner_comm (f x) (g x),
    real_inner_comm (fderiv ℝ f x _) (fderiv ℝ g x _)]
  ring

private theorem form_add_left {c : ℝ} {V : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} {θ : ℝ³ → ℝ}
    (hV : Bounded V) (hY : ∀ i, Bounded (fun x ↦ Y x i)) (hθ : Bounded θ)
    {f g u : ℝ³ → ℂ} (hf : FirstOrder f) (hg : FirstOrder g) (hu : FirstOrder u) :
    movingForm c V Y θ (fun x ↦ f x + g x) u =
      movingForm c V Y θ f u + movingForm c V Y θ g u := by
  have he (x : ℝ³) : movingDensity c V Y θ (fun x ↦ f x + g x) u x =
      movingDensity c V Y θ f u x + movingDensity c V Y θ g u x := by
    simp only [movingDensity, add_space_deriv (hf.smooth.differentiable (by simp) x)
      (hg.smooth.differentiable (by simp) x), FunLike.coe_add, Pi.add_apply,
      inner_add_left, inner_add_right, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  unfold movingForm
  simp_rw [he]
  exact integral_add (density_integrable hV hY hθ hf.value hu.value hf.gradient hu.gradient)
    (density_integrable hV hY hθ hg.value hu.value hg.gradient hu.gradient)

private theorem form_add_right {c : ℝ} {V : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} {θ : ℝ³ → ℝ}
    (hV : Bounded V) (hY : ∀ i, Bounded (fun x ↦ Y x i)) (hθ : Bounded θ)
    {f g u : ℝ³ → ℂ} (hf : FirstOrder f) (hg : FirstOrder g) (hu : FirstOrder u) :
    movingForm c V Y θ u (fun x ↦ f x + g x) =
      movingForm c V Y θ u f + movingForm c V Y θ u g := by
  rw [form_symm c V Y θ u, form_add_left hV hY hθ hf hg hu,
    form_symm c V Y θ f u, form_symm c V Y θ g u]

private theorem transport_add {Y : ℝ³ → ℝ³} {θ : ℝ³ → ℝ} {f g : ℝ³ → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : ℝ³) :
    transport Y θ (fun y ↦ f y + g y) x = transport Y θ f x + transport Y θ g x := by
  simp only [transport, add_space_deriv (hf x) (hg x), FunLike.coe_add, Pi.add_apply]
  ring

private theorem transport_skew {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {t : ℝ} (ht : t ∈ Icc 0 T)
    {f u : ℝ³ → ℂ} (hf : IsSobolevSmooth f) (hu : IsSobolevSmooth u) :
    (∫ x, ⟪f x,transport (Y · t) (θ · t) u x⟫_ℝ) =
      -(∫ x, ⟪transport (Y · t) (θ · t) f x,u x⟫_ℝ) := by
  let X := transport (Y · t) (θ · t)
  have hfu := slab_smooth_slice hT
    (slab_add hT (Rough.constant_slab hT hf) (Rough.constant_slab hT hu)) ht
  have hsum := (mass_transport_zero hT H ht hfu).2
  change (∫ x, ⟪f x + u x,X (fun y ↦ f y + u y) x⟫_ℝ) = 0 at hsum
  simp_rw [show ∀ x, X (fun y ↦ f y + u y) x = X f x + X u x from
    transport_add (hf.1.differentiable (by simp)) (hu.1.differentiable (by simp)),
    inner_add_left, inner_add_right] at hsum
  have hff := mass_transport_zero hT H ht hf
  have huu := mass_transport_zero hT H ht hu
  have hfuI := l1_inner (l2 hf) (transport_firstOrder hT H ht hu).value
  have hufI := l1_inner (l2 hu) (transport_firstOrder hT H ht hf).value
  have hsplit := integral_add (hff.1.add hfuI) (hufI.add huu.1)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add hff.1 hfuI, integral_add hufI huu.1, hff.2, huu.2] at hsum
  rw [show (fun x ↦ ⟪X f x,u x⟫_ℝ) = fun x ↦ ⟪u x,X f x⟫_ℝ from
    funext fun _ ↦ real_inner_comm _ _]
  linarith

/-- L10: the coefficient derivative of the form, polarised, on a smooth path `h` and a fixed field `u`. -/
theorem formRate_polar {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev T h)
    {t : ℝ} (ht : t ∈ Icc 0 T) {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :
    let 𝔥 : ℝ³ → ℝ → ℂ := fun x t ↦ movingOperator c (V · t) (Y · t) (θ · t) (h · t) x
    IsSlabSobolev T 𝔥 ∧ (formRate c T V Y θ t (fun x ↦ h x t + u x) - formRate c T V Y θ t (h · t) - formRate c T V Y θ t u) / 2 =
      (∫ x, ⟪movingDeriv T Y θ 𝔥 x t, u x⟫_ℝ) - movingForm c (V · t) (Y · t) (θ · t) (movingDeriv T Y θ h · t) u := by
  let A (x : ℝ³) (r : ℝ) := movingOperator c (V · r) (Y · r) (θ · r) (h · r) x
  have hA : IsSlabSobolev T A := operator_sobolev hT H hh
  refine ⟨hA,?_⟩
  let U (x : ℝ³) (_ : ℝ) := u x
  have hU : IsSlabSobolev T U := Rough.constant_slab hT hu
  have hPlus : IsSlabSobolev T (fun x r ↦ h x r + U x r) := slab_add hT hh hU
  let B (r : ℝ) := movingForm c (V · r) (Y · r) (θ · r)
  let Dh (x : ℝ³) := movingDeriv T Y θ h x t
  let Xu := transport (Y · t) (θ · t) u
  let R := (formRate c T V Y θ t (fun x ↦ h x t + u x) -
    formRate c T V Y θ t (h · t) - formRate c T V Y θ t u) / 2
  have hDh := movingDeriv_firstOrder hT H ht hh
  have hXu := transport_firstOrder hT H ht hu
  have hmove (x : ℝ³) : movingDeriv T Y θ (fun x r ↦ h x r + U x r) x t = Dh x + Xu x := by
    have Ht := ((time_deriv hT hh.1 ht x).add (hasDerivWithinAt_const t (Icc 0 T) (u x))).derivWithin
      (uniqueDiffOn_Icc hT t ht)
    change derivWithin (fun r ↦ h x r + U x r) (Icc 0 T) t = _ at Ht
    rw [add_zero, time_eq hT hh.1 ht] at Ht
    simp only [movingDeriv, Ht, Dh, Xu, U]
    rw [transport_add ((slab_smooth_slice hT hh ht).1.differentiable (by simp))
      (hu.1.differentiable (by simp))]
    ring
  -- Polarise the three diagonal derivatives before identifying the operator derivative.
  have hdiag := (((movingForm_deriv (c := c) hT H hPlus ht).2.sub
    (movingForm_deriv (c := c) hT H hh ht).2).sub (movingForm_deriv (c := c) hT H hU ht).2).div_const 2
  have hleft : HasDerivWithinAt (fun r ↦ B r (h · r) u)
      (R + B t Dh u + B t (h · t) Xu) (Icc 0 T) t := by
    refine (hdiag.congr_of_mem ?_ ht).congr_deriv ?_
    · intro r hr
      have hV := bounded_slice H.field hr
      have hY := bounded_velocity H hr
      have hθ := bounded_phase H hr
      have hrh := firstOrder (slab_smooth_slice hT hh hr)
      have hru := firstOrder hu
      change B r (h · r) u = (B r (fun x ↦ h x r + u x) (fun x ↦ h x r + u x) -
        B r (h · r) (h · r) - B r u u) / 2
      rw [show B r (fun x ↦ h x r + u x) (fun x ↦ h x r + u x) =
          B r (h · r) (h · r) + B r (h · r) u + (B r u (h · r) + B r u u) by
        exact (form_add_left hV hY hθ hrh hru (hrh.add hru)).trans
          (congrArg₂ (· + ·) (form_add_right hV hY hθ hrh hru hrh)
            (form_add_right hV hY hθ hrh hru hru))]
      rw [show B r u (h · r) = B r (h · r) u from form_symm ..]
      ring
    · have hV := bounded_slice H.field ht
      have hY := bounded_velocity H ht
      have hθ := bounded_phase H ht
      have hft := firstOrder (slab_smooth_slice hT hh ht)
      have hut := firstOrder hu
      have hUmove : (movingDeriv T Y θ U · t) = Xu := by
        funext x
        simp [movingDeriv, Xu, U]
      rw [show (movingDeriv T Y θ (fun x r ↦ h x r + U x r) · t) = fun x ↦ Dh x + Xu x from
        funext hmove, hUmove]
      change (_ + 2 * B t (fun x ↦ h x t + u x) (fun x ↦ Dh x + Xu x) -
        (_ + 2 * B t (h · t) Dh) - (_ + 2 * B t u Xu)) / 2 = _
      rw [show B t (fun x ↦ h x t + u x) (fun x ↦ Dh x + Xu x) =
          B t (h · t) Dh + B t (h · t) Xu + (B t u Dh + B t u Xu) by
        exact (form_add_left hV hY hθ hft hut (hDh.add hXu)).trans
          (congrArg₂ (· + ·) (form_add_right hV hY hθ hDh hXu hft)
            (form_add_right hV hY hθ hDh hXu hut))]
      rw [show B t u Dh = B t Dh u from form_symm ..]
      dsimp only [R, U]
      ring
  have hrightInt : HasDerivWithinAt (fun r ↦ ∫ x, ⟪A x r,u x⟫_ℝ)
      (∫ x, ⟪derivWithin (A x) (Icc 0 T) t,u x⟫_ℝ) (Icc 0 T) t := by
    have hdt := (slab_envelope hT (time_sobolev hT hA)).congr (fun x _ hs ↦ time_eq hT hA.1 hs x)
    refine hasDerivIntegral (hdt.inner (slab_envelope hT hU)) (fun r hr ↦
      l1_inner (l2 (slab_smooth_slice hT hA hr)) (l2 hu)) (fun x r hr ↦ ?_) ht
    have d := time_deriv hT hA.1 hr x
    rw [time_eq hT hA.1 hr] at d
    simpa only [inner_zero_right, zero_add, U] using d.inner ℝ (hasDerivWithinAt_const r (Icc 0 T) (u x))
  have hright := hrightInt.congr_of_mem (fun r hr ↦
    (movingForm_eq_operator hT H hr (slab_smooth_slice hT hh hr) hu).2.2) ht
  have huniq := uniqueDiffOn_Icc hT t ht
  have heq := (hleft.derivWithin huniq).symm.trans (hright.derivWithin huniq)
  have hAx := slab_smooth_slice hT hA ht
  have hX := transport_skew hT H ht hAx hu
  have hBX : B t (h · t) Xu = ∫ x, ⟪A x t,Xu x⟫_ℝ :=
    (operator_identity hT H ht (slab_smooth_slice hT hh ht) hXu).2.2
  have hi := l1_inner (l2 (slab_smooth_slice hT (time_sobolev hT hA) ht)) (l2 hu)
  simp_rw [time_eq hT hA.1 ht] at hi
  have hj := l1_inner (transport_firstOrder hT H ht hAx).value (l2 hu)
  change R = (∫ x, ⟪movingDeriv T Y θ A x t,u x⟫_ℝ) - B t Dh u
  simp_rw [movingDeriv, inner_add_left]
  rw [integral_add hi hj]
  rw [hBX, hX] at heq
  linarith

end GPFilament
