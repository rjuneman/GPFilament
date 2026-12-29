/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftStaticJacobi
public import GPFilament.Linear.LiftIdentities
import GPFilament.Linear.Lift

/-! # Exact polarisation identities for the coefficient rate on a lift -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem formRate_double {c T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} {t : ℝ} {h : ℝ³ → ℂ} (hh : Differentiable ℝ h) :
    formRate c T V Y θ t (fun x ↦ h x + h x) = 4 * formRate c T V Y θ t h := by
  unfold formRate
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he (v : ℝ³) : fderiv ℝ (fun z ↦ h z + h z) x v =
      (2 : ℝ) • fderiv ℝ h x v := by
    rw [show fderiv ℝ (fun z ↦ h z + h z) x = fderiv ℝ h x + fderiv ℝ h x from
      ((hh x).hasFDerivAt.add (hh x).hasFDerivAt).fderiv]
    simp only [FunLike.coe_add, Pi.add_apply, two_smul]
  have hi : Complex.I * ((2 : ℝ) • h x) = (2 : ℝ) • (Complex.I * h x) :=
    by simp only [two_smul, mul_add]
  simp only [rateDensity,he,← two_smul ℝ (h x),hi,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Fin.sum_univ_three]
  ring

/-- The diagonal coefficient rate is the first operator pairing minus the rate of the test lift. -/
theorem formRate_diagonal {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev T h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let A (x : ℝ³) (r : ℝ) :=
      movingOperator c (V · r) (Y · r) (θ · r) (h · r) x
    let Z := fun x ↦ movingDeriv T Y θ h x t
    formRate c T V Y θ t (h · t) =
      (∫ x, ⟪movingDeriv T Y θ A x t,h x t⟫_ℝ) -
        movingForm c (V · t) (Y · t) (θ · t) Z (h · t) := by
  have hslice := Moving.slab_smooth_slice hT hh ht
  have h := (formRate_polar (c := c) hT H hh ht hslice).2
  rw [formRate_double (hslice.1.differentiable (by simp))] at h
  linarith only [h]

/-- The derivative of the lift with the longitudinal coefficient held fixed. -/
def timeLift (B : FilamentData) (a : ℝ → ℝ²) : ℝ³ → ℝ → ℂ :=
  movingDeriv B.T B.Y B.θ (fun x t ↦ B.lift t a x)

/-- The lift operator on the slab, split into its Jacobi source and transport term. -/
def liftOperator (B : FilamentData) (a : ℝ → ℝ²) : ℝ³ → ℝ → ℂ :=
  fun x t ↦ movingOperator B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) x

/-- The lift operator can be differentiated in its split form, including at the endpoints. -/
theorem movingDeriv_liftOperator {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (x : ℝ³) :
    movingDeriv B.T B.Y B.θ (liftOperator B a) x t =
      movingDeriv B.T B.Y B.θ
        (fun z r ↦ LiftStatic.jacobiSource B a z r + Complex.I * (B.c : ℂ) * timeLift B a z r) x t := by
  have he (z : ℝ³) (r : ℝ) (hr : r ∈ Icc 0 B.T) :=
    LiftStatic.lift_operator_eq (H r hr) ha hp z
  have hs : (liftOperator B a · t) =
      fun z ↦ LiftStatic.jacobiSource B a z t + Complex.I * (B.c : ℂ) * timeLift B a z t :=
    funext fun z ↦ he z t ht
  unfold movingDeriv
  change derivWithin (liftOperator B a x) (Icc 0 B.T) t + _ = _
  have hh : derivWithin (liftOperator B a x) (Icc 0 B.T) t =
      derivWithin (fun r ↦ LiftStatic.jacobiSource B a x r +
        Complex.I * (B.c : ℂ) * timeLift B a x r) (Icc 0 B.T) t :=
    derivWithin_congr (fun r hr ↦ he x r hr) (he x t ht)
  rw [hh,hs]

/-- The polarised coefficient rate in terms of the differentiated Jacobi operator. -/
theorem lift_rate_polar {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) {u : ℝ³ → ℂ} (hu : IsSobolevSmooth u) :
    let 𝔯 := formRate B.c B.T B.V B.Y B.θ t
    let Z := fun x ↦ timeLift B a x t
    (𝔯 (fun x ↦ B.lift t a x + u x) - 𝔯 (B.lift t a) - 𝔯 u) / 2 =
      (∫ x, ⟪movingDeriv B.T B.Y B.θ
        (fun z r ↦ LiftStatic.jacobiSource B a z r + Complex.I * (B.c : ℂ) * timeLift B a z r)
        x t,u x⟫_ℝ) - movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) Z u := by
  intro 𝔯 Z
  have Ht := H t ht
  have ha' : ContDiffOn ℝ ∞ (uncurry fun s (_ : ℝ) ↦ a s) (univ ×ˢ Icc 0 B.T) :=
    (ha.comp contDiff_fst).contDiffOn
  have hh := (lift_smooth Ht.toIsMovingTube ha' (fun _ _ ↦ hp)).2.1
  have h := (formRate_polar (c := B.c) Ht.toIsMovingTube.positive.2.1 Ht.data hh ht hu).2
  change _ / 2 = (∫ x, ⟪movingDeriv B.T B.Y B.θ (liftOperator B a) x t,u x⟫_ℝ) - _ at h
  rw [h]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ congrArg (fun z : ℂ ↦ ⟪z,u x⟫_ℝ) (movingDeriv_liftOperator H ha hp ht x)

end GPFilament.LiftRate

end
