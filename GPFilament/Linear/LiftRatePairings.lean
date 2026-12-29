/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateSlab
import all GPFilament.Linear.LiftIdentities
import GPFilament.Linear.MovingOperator

/-! # The Jacobi and connection pairings in the diagonal coefficient rate -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "U" => ℝ³ → ℝ → ℂ

/-- The connection pairing of the lift with its material derivative. -/
def connection (B : FilamentData) (a : ℝ → ℝ²) (t : ℝ) : ℝ :=
  ∫ x, ⟪Complex.I * (B.c : ℂ) * timeLift B a x t,B.lift t a x⟫_ℝ

theorem moving_inner_deriv {T : ℝ} (hT : 0 < T) {V : U} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {f h : U} (hf : IsSlabSobolev T f) (hh : IsSlabSobolev T h)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ x, ⟪f x r,h x r⟫_ℝ)
      ((∫ x, ⟪movingDeriv T Y θ f x t,h x t⟫_ℝ) +
        ∫ x, ⟪f x t,movingDeriv T Y θ h x t⟫_ℝ) (Icc 0 T) t := by
  have heF := slab_envelope hT hf
  have heH := slab_envelope hT hh
  have heFt := slab_envelope hT (time_sobolev hT hf)
  have heHt := slab_envelope hT (time_sobolev hT hh)
  have hD := hasDerivIntegral ((heFt.inner heH).add (heF.inner heHt))
    (fun r hr ↦ (heF.inner heH).integrable hr)
    (fun x r hr ↦ by
      simpa only [add_comm] using (time_deriv hT hf.1 hr x).inner ℝ (time_deriv hT hh.1 hr x)) ht
  have hfs := slab_smooth_slice hT hf ht
  have hhs := slab_smooth_slice hT hh ht
  have hXF := l1_inner (transport_firstOrder hT H ht hfs).value (l2 hhs)
  have hXH := l1_inner (l2 hfs) (transport_firstOrder hT H ht hhs).value
  have hF := (heFt.inner heH).integrable ht
  have hH := (heF.inner heHt).integrable ht
  refine hD.congr_deriv ?_
  simp_rw [movingDeriv,← time_eq hT hf.1 ht,← time_eq hT hh.1 ht,inner_add_left,inner_add_right]
  rw [integral_add hF hH,integral_add hF hXF,integral_add hH hXH,transport_skew hT H ht hfs hhs]
  ring

/-- The diagonal identity with the connection differentiated along the slab. -/
theorem lift_rate_diagonal_identity {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    let J := LiftStatic.jacobiSource B a
    let Z := timeLift B a
    let C (r : ℝ) := ∫ x, ⟪Complex.I * (B.c : ℂ) * Z x r,B.lift r a x⟫_ℝ
    formRate B.c B.T B.V B.Y B.θ t (B.lift t a) =
      (∫ x, ⟪movingDeriv B.T B.Y B.θ J x t,B.lift t a x⟫_ℝ) -
        (∫ x, ⟪J x t,Z x t⟫_ℝ) + derivWithin C (Icc 0 B.T) t := by
  intro J Z C
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  let h (x : ℝ³) (r : ℝ) := B.lift r a x
  let z : ℂ := Complex.I * (B.c : ℂ)
  let W (x : ℝ³) (r : ℝ) := z * Z x r
  have hh : IsSlabSobolev B.T h := lift_slab Ht ha hp
  have hZ : IsSlabSobolev B.T Z := timeLift_slab Ht ha hp
  have hJ : IsSlabSobolev B.T J := jacobiSource_slab H ht ha hp
  have hW : IsSlabSobolev B.T W := slab_const_mul hT z hZ
  have hhs := slab_smooth_slice hT hh ht
  have hZs := slab_smooth_slice hT hZ ht
  have hDj := movingDeriv_firstOrder hT Ht.data ht hJ
  have hDw := movingDeriv_firstOrder hT Ht.data ht hW
  have hDi := l1_inner hDj.value (l2 hhs)
  have hWi := l1_inner hDw.value (l2 hhs)
  have hz0 (x : ℝ³) : ⟪z * Z x t,Z x t⟫_ℝ = 0 := by
    simp only [Moving.real_inner_complex,z,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have hC : derivWithin C (Icc 0 B.T) t = ∫ x, ⟪movingDeriv B.T B.Y B.θ W x t,h x t⟫_ℝ := by
    have hc := (moving_inner_deriv hT Ht.data hW hh ht).derivWithin (uniqueDiffOn_Icc hT t ht)
    change derivWithin C (Icc 0 B.T) t = (∫ x, ⟪movingDeriv B.T B.Y B.θ W x t,h x t⟫_ℝ) +
      (∫ x, ⟪z * Z x t,Z x t⟫_ℝ) at hc
    simpa only [hz0,integral_zero,add_zero] using hc
  have he (x : ℝ³) : movingDeriv B.T B.Y B.θ (liftOperator B a) x t =
      movingDeriv B.T B.Y B.θ J x t + movingDeriv B.T B.Y B.θ W x t := by
    rw [movingDeriv_liftOperator_eq H ha hp ht x,movingDeriv_const_mul hT hZ z ht x]
  have hf := formRate_diagonal (c := B.c) hT Ht.data hh ht
  change _ = (∫ x, ⟪movingDeriv B.T B.Y B.θ (liftOperator B a) x t,h x t⟫_ℝ) -
    movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (Z · t) (h · t) at hf
  have hop := (movingForm_eq_operator (c := B.c) hT Ht.data ht hhs hZs).2.2
  have hb : movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (Z · t) (h · t) =
      ∫ x, ⟪J x t,Z x t⟫_ℝ := by
    rw [form_symm B.c _ _ _,hop]
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      change ⟪liftOperator B a x t,Z x t⟫_ℝ = _
      rw [show liftOperator B a x t = J x t + z * Z x t from LiftStatic.lift_operator_eq Ht ha hp x,
        inner_add_left,hz0,add_zero]
  rw [hb] at hf
  simp_rw [he,inner_add_left] at hf
  rw [integral_add hDi hWi,← hC] at hf
  linarith only [hf]

end GPFilament.LiftRate

end
