/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinatePathRates
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Time differentiation of Fourier matrix actions -/

@[expose] public noncomputable section

open Function Set Filter
open scoped ContDiff ENNReal

namespace GPFilament.OpMatrix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Matrix action at one frequency is a bounded bilinear map of the matrix and bounded input. -/
def evaluateAction (n : ℤ) : OpMatrix E →L[ℂ] lp (fun _ : ℤ ↦ E) ∞ →L[ℂ] E :=
  LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun w ↦ A.apply w n
          map_add' := fun u v ↦ by
            change (∑' j, A j (n-j) (u (n-j) + v (n-j))) = A.apply u n + A.apply v n
            simp_rw [map_add]
            exact (summable_action A (lp.norm_apply_le_norm ENNReal.top_ne_zero u) n).of_norm.tsum_add
              (summable_action A (lp.norm_apply_le_norm ENNReal.top_ne_zero v) n).of_norm
          map_smul' := fun c w ↦ by
            change (∑' j, A j (n-j) (c • w (n-j))) = c • A.apply w n
            simp_rw [map_smul]
            exact (summable_action A (lp.norm_apply_le_norm ENNReal.top_ne_zero w) n).of_norm.tsum_const_smul c }
      map_add' := fun A B ↦ by
        ext w
        exact congrFun (add_action A B (lp.norm_apply_le_norm ENNReal.top_ne_zero w)) n
      map_smul' := fun c A ↦ by
        ext w
        change (∑' j, (c • A j (n-j)) (w (n-j))) = c • A.apply w n
        change (∑' j, c • A j (n-j) (w (n-j))) = c • A.apply w n
        exact (summable_action A (lp.norm_apply_le_norm ENNReal.top_ne_zero w) n).of_norm.tsum_const_smul c }
    1 fun A w ↦ by
      rw [one_mul]
      exact apply_bound A (lp.norm_apply_le_norm ENNReal.top_ne_zero w) n

end GPFilament.OpMatrix

namespace GPFilament.Coordinate

open KernelFourier FieldRecovery

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "Mat" => OpMatrix ℂ³

variable {L T : ℝ} [Fact (0 < L)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Fourier coefficients of a continuous circle field are bounded by its sup norm. -/
def boundedFourier : C(AddCircle L, E) →L[ℂ] lp (fun _ : ℤ ↦ E) ∞ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨AddCircle.fourierCoeff u, memℓp_infty ⟨‖u‖,by
          rintro _ ⟨n,rfl⟩
          exact norm_coefficient_le n u⟩⟩
      map_add' := fun u v ↦ lp.ext (funext fun n ↦ (coefficient n).map_add u v)
      map_smul' := fun c u ↦ lp.ext (funext fun n ↦ (coefficient n).map_smul c u) }
    1 fun u ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ norm_coefficient_le n u

/-- Complexify the two normal coordinates and the tangential coordinate. -/
def complexTripleCLM : (ℝ² × ℝ) →L[ℝ] ℂ³ :=
  (show (ℝ² × ℝ) →ₗ[ℝ] ℂ³ from
    { toFun := fun p ↦ complexTriple p.1 p.2
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [complexTriple]
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i <;> simp [complexTriple,Complex.real_smul] }).toContinuousLinearMap

def directionFourier : Path L (ℝ² × ℝ) →L[ℝ] lp (fun _ : ℤ ↦ ℂ³) ∞ :=
  (boundedFourier (L := L) (E := ℂ³)).restrictScalars ℝ ∘L
    ContinuousLinearMap.compLeftContinuous ℝ _ complexTripleCLM

theorem directionFourier_coeff {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (β : ℝ) (n : ℤ) :
    directionFourier (toCircle L fun s ↦ (y s,β)) n = directionCoeff L y β n := by
  have h : IsSmoothPeriodic L (fun s ↦ (y s,β)) :=
    ⟨hy.smooth.prodMk contDiff_const,fun s ↦ Prod.ext (hy.periodic s) rfl⟩
  let e := ContinuousLinearMap.compLeftContinuous ℝ (AddCircle L) complexTripleCLM
  have he : e (toCircle L fun s ↦ (y s,β)) = toCircle L fun s ↦ complexTriple (y s) β := by
    symm
    apply toCircle_of_pointwise
    intro s
    change complexTripleCLM (toCircle L (fun s ↦ (y s,β)) (s : AddCircle L)) = _
    rw [toCircle_apply h.smooth.continuous h.periodic]
    rfl
  change AddCircle.fourierCoeff (e (toCircle L fun s ↦ (y s,β))) n = _
  rw [he,directionCoeff_eq_coefficient hy]

/-- The derivative of the direction path in the sup norm, including the endpoints. -/
theorem directionPath_deriv (hT : 0 < T) {y : ℝ → ℝ → ℝ²} {β : ℝ → ℝ}
    (hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (y · t) L) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ toCircle L fun s ↦ (y s τ,β τ))
      (toCircle L fun s ↦ (derivWithin (y s) (Icc 0 T) t,derivWithin β (Icc 0 T) t)) (Icc 0 T) t := by
  have hβ : ContDiffOn ℝ ∞ β (Icc 0 T) :=
    hy.snd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun τ hτ ↦ show ((0 : ℝ),τ) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hτ⟩)
  have hβ' := hβ.derivWithin (m := ∞) (uniqueDiffOn_Icc hT) (by simp)
  let v (τ : ℝ) := toCircle L fun s ↦ (derivWithin (y s) (Icc 0 T) τ,derivWithin β (Icc 0 T) τ)
  have hv (s τ : ℝ) (hτ : τ ∈ Icc 0 T) : v τ (s : AddCircle L) =
      (derivWithin (y s) (Icc 0 T) τ,derivWithin β (Icc 0 T) τ) := by
    have h := timeSlice_derivative_smooth hT hy.fst hp hτ
    exact toCircle_apply (h.smooth.continuous.prodMk continuous_const)
      (fun s ↦ Prod.ext (h.periodic s) rfl) s
  apply hasDerivWithinAt_of_evaluations ht
  · have hy' := (spatialSlice_time_rate_contDiffOn hT hy.fst hp 0).continuousOn
    simp only [iteratedDeriv_zero] at hy'
    have h' := (hy'.prodMk (hβ'.continuousOn.comp continuous_snd.continuousOn
      (fun p hp' ↦ (show p ∈ univ ×ˢ Icc 0 T from hp').2))).comp continuous_swap.continuousOn
        (fun p hp' ↦ ⟨mem_univ _,(show p ∈ Icc 0 T ×ˢ Icc 0 L from hp').1⟩)
    exact h'.congr (fun p hp' ↦ hv p.2 p.1 hp'.1)
  · intro s τ hτ
    rw [hv s τ hτ]
    have hs (ξ : ℝ) (hξ : ξ ∈ Icc 0 T) :
        toCircle L (fun x ↦ (y x ξ,β ξ)) (s : AddCircle L) = (y s ξ,β ξ) := by
      have h : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (y x ξ,β ξ)) univ := hy.comp
        (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun x _ ↦ show (x,ξ) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hξ⟩)
      exact toCircle_apply (contDiffOn_univ.mp h).continuous
        (fun x ↦ Prod.ext (hp ξ hξ x) rfl) s
    have hy' := spatialSlice_time_derivative hT hy.fst hp hτ 0 s
    simp only [iteratedDeriv_zero] at hy'
    exact (hy'.prodMk ((hβ τ hτ).differentiableWithinAt (by simp)).hasDerivWithinAt).congr
      (fun ξ hξ ↦ hs ξ hξ) (hs τ hτ)

/-- The product rule for time-dependent Fourier matrices acting on direction paths. -/
theorem matrixDirection_deriv (hT : 0 < T) {y : ℝ → ℝ → ℝ²} {β : ℝ → ℝ} {M : ℝ → Mat}
    {D : Mat} {t : ℝ} (ht : t ∈ Icc 0 T)
    (hM : HasDerivWithinAt M D (Icc 0 T) t)
    (hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (y p.1 p.2,β p.2)) (univ ×ˢ Icc 0 T))
    (hp : ∀ t ∈ Icc 0 T, Periodic (y · t) L) (n : ℤ) :
    HasDerivWithinAt (fun τ ↦ (M τ).apply (directionCoeff L (y · τ) (β τ)) n)
      ((M t).apply (directionCoeff L (fun s ↦ derivWithin (y s) (Icc 0 T) t)
        (derivWithin β (Icc 0 T) t)) n + D.apply (directionCoeff L (y · t) (β t)) n) (Icc 0 T) t := by
  let A : Mat →L[ℝ] lp (fun _ : ℤ ↦ ℂ³) ∞ →L[ℝ] ℂ³ :=
    LinearMap.mkContinuous₂
      { toFun := fun A ↦ ((OpMatrix.evaluateAction n) A).restrictScalars ℝ |>.toLinearMap
        map_add' := fun A B ↦ by
          apply LinearMap.ext
          intro w
          exact DFunLike.congr_fun ((OpMatrix.evaluateAction n).map_add A B) w
        map_smul' := fun c A ↦ by
          apply LinearMap.ext
          intro w
          exact DFunLike.congr_fun (((OpMatrix.evaluateAction n).restrictScalars ℝ).map_smul c A) w }
      1 (fun A w ↦ by
        rw [one_mul]
        exact OpMatrix.apply_bound A (lp.norm_apply_le_norm ENNReal.top_ne_zero w) n)
  let v τ := toCircle L fun s ↦ (y s τ,β τ)
  let v' := toCircle L fun s ↦ (derivWithin (y s) (Icc 0 T) t,derivWithin β (Icc 0 T) t)
  have hv : HasDerivWithinAt v v' (Icc 0 T) t := directionPath_deriv hT hy hp ht
  have h := A.hasDerivWithinAt_of_bilinear hM (directionFourier.hasFDerivAt.comp_hasDerivWithinAt t hv)
  have hf (τ : ℝ) (hτ : τ ∈ Icc 0 T) : ⇑(directionFourier (v τ)) = directionCoeff L (y · τ) (β τ) := by
    have hs : ContDiffOn ℝ ∞ (y · τ) univ := hy.fst.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun x _ ↦ show (x,τ) ∈ univ ×ˢ Icc 0 T from ⟨mem_univ _,hτ⟩)
    exact funext (directionFourier_coeff ⟨contDiffOn_univ.mp hs,hp τ hτ⟩ _)
  have hg : ⇑(directionFourier v') = directionCoeff L (fun s ↦ derivWithin (y s) (Icc 0 T) t)
      (derivWithin β (Icc 0 T) t) :=
    funext (directionFourier_coeff (timeSlice_derivative_smooth hT hy.fst hp ht) _)
  refine (h.congr (fun τ hτ ↦ ?_) ?_).congr_deriv ?_
  · exact congrArg (fun V ↦ (M τ).apply V n) (hf τ hτ).symm
  · exact congrArg (fun V ↦ (M t).apply V n) (hf t ht).symm
  · exact congrArg₂ (· + ·) (congrArg (fun V ↦ (M t).apply V n) hg)
      (congrArg (fun V ↦ D.apply V n) (hf t ht))

end GPFilament.Coordinate
