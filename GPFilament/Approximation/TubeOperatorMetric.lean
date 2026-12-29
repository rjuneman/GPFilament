/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.TubeOperatorExpansion
public import GPFilament.Approximation.TubeOperatorData

@[expose] public noncomputable section

open Set Function Metric EuclideanSpace
open scoped ContDiff InnerProductSpace Matrix Real BigOperators

namespace GPFilament.TubeOperator

open PhaseKernel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {K : Set (ℝ × P)} {a : ℝ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
variable {v : ℝ × P} {lam ε : ℝ}

theorem rotate_smul_apply (c : ℝ) (y : ℝ²) (j : Fin 2) :
    rotate (c • y) j = c * rotate y j := by
  fin_cases j <;> simp [rotate,PiLp.smul_apply,mul_neg]

theorem rotate_twice (y : ℝ²) (j : Fin 2) : rotate (rotate y) j = -y j := by
  fin_cases j <;> simp [rotate]

theorem rotate_derivative (j : Fin 2) (y z : ℝ²) :
    fderiv ℝ (fun x : ℝ² ↦ rotate x j) y z = rotate z j := by
  fin_cases j
  · change fderiv ℝ (fun x : ℝ² ↦ -(EuclideanSpace.proj (1:Fin 2)) x) y z = -z 1
    rw [show (fun x : ℝ² ↦ -(EuclideanSpace.proj (1:Fin 2)) x) =
      ⇑(-(EuclideanSpace.proj (1:Fin 2))) by rfl,ContinuousLinearMap.fderiv]
    rfl
  · change fderiv ℝ (EuclideanSpace.proj (0:Fin 2)) y z = z 0
    rw [ContinuousLinearMap.fderiv]
    rfl

theorem omega_sample (s : ℝ) :
    omega (sample a K γ e₁ e₂ (s,v)) = frameConnection (e₁ · v) (e₂ · v) s := rfl

theorem omega_derivative (hs : IsFramedCurve lam (γ · v) (e₁ · v) (e₂ · v)) (s : ℝ) :
    HasDerivAt (frameConnection (e₁ · v) (e₂ · v))
      (omegaSlope (sample a K γ e₁ e₂ (s,v))) s := by
  have H := HasDerivAt.inner ℝ
    (((Field.smooth_deriv hs.smooth_fst).differentiable (by simp) s).hasDerivAt)
    ((hs.smooth_snd.differentiable (by simp) s).hasDerivAt)
  unfold frameConnection omegaSlope
  change HasDerivAt (fun x ↦ ⟪deriv (e₁ · v) x,e₂ x v⟫_ℝ)
    (⟪deriv (deriv (e₁ · v)) s,e₂ s v⟫_ℝ +
      ⟪deriv (e₁ · v) s,deriv (e₂ · v) s⟫_ℝ) s
  simpa only [add_comm] using H

theorem curvature_sample (hs : IsFramedCurve lam (γ · v) (e₁ · v) (e₂ · v)) (s : ℝ) (j : Fin 2) :
    curvature (sample a K γ e₁ e₂ (s,v)) j = normalCurvature lam (γ · v) (e₁ · v) (e₂ · v) s j := by
  unfold curvature
  change ⟪deriv (deriv (γ · v)) s, ![e₁ s v,e₂ s v] j⟫_ℝ / ‖deriv (γ · v) s‖^2 = _
  rw [hs.speed]
  fin_cases j <;> rfl

theorem curvature_derivative (hs : IsFramedCurve lam (γ · v) (e₁ · v) (e₂ · v))
    (s : ℝ) (j : Fin 2) :
    HasDerivAt (fun x ↦ curvature (sample a K γ e₁ e₂ (x,v)) j)
      (curvatureSlope (sample a K γ e₁ e₂ (s,v)) j) s := by
  have ha := ((Field.smooth_deriv (Field.smooth_deriv hs.smooth)).differentiable (by simp) s).hasDerivAt
  have he (f : ℝ → ℝ³) (hf : ContDiff ℝ ∞ f) :=
    ((hf.differentiable (by simp) s).hasDerivAt)
  have heq : (fun x ↦ curvature (sample a K γ e₁ e₂ (x,v)) j) =
      fun x ↦ ⟪deriv (deriv (γ · v)) x, ![e₁ x v,e₂ x v] j⟫_ℝ / lam^2 := by
    funext x
    unfold curvature
    change ⟪deriv (deriv (γ · v)) x, ![e₁ x v,e₂ x v] j⟫_ℝ /
      ‖deriv (γ · v) x‖^2 = _
    rw [hs.speed]
  rw [heq]
  unfold curvatureSlope
  change HasDerivAt _ (_ / ‖deriv (γ · v) s‖^2) s
  rw [hs.speed]
  fin_cases j
  · change HasDerivAt (fun x ↦ ⟪deriv (deriv (γ · v)) x,e₁ x v⟫_ℝ / lam^2)
      ((⟪deriv (deriv (deriv (γ · v))) s,e₁ s v⟫_ℝ +
        ⟪deriv (deriv (γ · v)) s,deriv (e₁ · v) s⟫_ℝ) / lam^2) s
    rw [add_comm]
    exact (HasDerivAt.inner ℝ ha (he _ hs.smooth_fst)).div_const _
  · change HasDerivAt (fun x ↦ ⟪deriv (deriv (γ · v)) x,e₂ x v⟫_ℝ / lam^2)
      ((⟪deriv (deriv (deriv (γ · v))) s,e₂ s v⟫_ℝ +
        ⟪deriv (deriv (γ · v)) s,deriv (e₂ · v) s⟫_ℝ) / lam^2) s
    rw [add_comm]
    exact (HasDerivAt.inner ℝ ha (he _ hs.smooth_snd)).div_const _

def metricAt (lam ε : ℝ) (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (y : ℝ²) : ℝ :=
  lam * tubeFactor lam c e₁ e₂ s (ε • y)

theorem metric_sample (hs : IsFramedCurve lam (γ · v) (e₁ · v) (e₂ · v)) (s : ℝ) (y : ℝ²) :
    metricAt lam ε (γ · v) (e₁ · v) (e₂ · v) s y = lam * factor (sample a K γ e₁ e₂ (s,v)) (ε • y) := by
  unfold metricAt tubeFactor factor
  congr 2
  simp only [PiLp.inner_apply,Real.inner_apply,curvature_sample hs]

theorem metric_inv_eq (hs : IsFramedCurve lam (γ · v) (e₁ · v) (e₂ · v)) (s : ℝ) (y : ℝ²) :
    (metricAt lam ε (γ · v) (e₁ · v) (e₂ · v) s y)⁻¹ =
      invMetric (sample a K γ e₁ e₂ (s,v)) (ε • y) := by
  rw [metric_sample (a := a) (K := K) hs]
  unfold invMetric
  change _ = (‖deriv (γ · v) s‖ * _)⁻¹
  rw [hs.speed]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem metric_smooth (hs : IsFramedCurve lam (γ · v) (e₁ · v) (e₂ · v)) :
    ContDiff ℝ ∞ (uncurry (metricAt lam ε (γ · v) (e₁ · v) (e₂ · v))) := by
  have hC : ContDiff ℝ ∞ (deriv (deriv (γ · v))) := Field.smooth_deriv (Field.smooth_deriv hs.smooth)
  have h₁ := hs.smooth_fst
  have h₂ := hs.smooth_snd
  have hκ (j : Fin 2) : ContDiff ℝ ∞ (fun s ↦ normalCurvature lam (γ · v) (e₁ · v) (e₂ · v) s j) := by
    fin_cases j
    · exact (hC.inner ℝ h₁).div_const _
    · exact (hC.inner ℝ h₂).div_const _
  unfold metricAt tubeFactor uncurry
  simp only [PiLp.inner_apply,Real.inner_apply]
  apply contDiff_const.mul
  apply contDiff_const.sub
  apply ContDiff.sum
  intro j _
  exact ((hκ j).comp contDiff_fst).mul (by fun_prop)

theorem horizontal_metricInv (hs : IsFramedCurve lam (γ · v) (e₁ · v) (e₂ · v))
    (s : ℝ) (y : ℝ²) (hh : 0 < factor (sample a K γ e₁ e₂ (s,v)) (ε • y)) :
    horizontal (frameConnection (e₁ · v) (e₂ · v))
      (fun x z ↦ (metricAt lam ε (γ · v) (e₁ · v) (e₂ · v) x z)⁻¹) s y =
        invMetricHorizontal (sample a K γ e₁ e₂ (s,v)) (ε • y) := by
  let u := sample a K γ e₁ e₂ (s,v)
  let H := metricAt lam ε (γ · v) (e₁ · v) (e₂ · v)
  have hH : H s y ≠ 0 := by
    change metricAt lam ε (γ · v) (e₁ · v) (e₂ · v) s y ≠ 0
    rw [metric_sample (a := a) (K := K) hs]
    exact (mul_pos hs.pos hh).ne'
  have he (x : ℝ) (z : ℝ²) : H x z =
      lam * (1 - ∑ j : Fin 2, curvature (sample a K γ e₁ e₂ (x,v)) j * (ε • z) j) :=
    metric_sample hs x z
  have ha : HasDerivAt (H · y)
      (lam * (0 - ∑ j : Fin 2, curvatureSlope u j * (ε • y) j)) s := by
    simp_rw [he]
    exact ((hasDerivAt_const _ (1:ℝ)).sub
      (HasDerivAt.fun_sum fun j _ ↦ (curvature_derivative (a := a) (K := K) hs s j).mul_const _)).const_mul _
  let L : ℝ² →L[ℝ] ℝ := ∑ l : Fin 2, (curvature u l * ε) • (EuclideanSpace.proj l)
  have hLapply (w : ℝ²) : L w = ∑ l : Fin 2, curvature u l * ε * w l := by
    change (ContinuousLinearMap.apply ℝ ℝ w) L = _
    rw [show L = ∑ l : Fin 2, (curvature u l * ε) • (EuclideanSpace.proj l) from rfl,map_sum]
    rfl
  have heL (w : ℝ²) : H s w = lam * (1 - L w) := by
    rw [he,hLapply]
    simp only [u,PiLp.smul_apply,smul_eq_mul,mul_assoc]
  have hn : HasFDerivAt (H s) (lam • ((0 : ℝ² →L[ℝ] ℝ) - L)) y := by
    rw [show H s = fun w ↦ lam * (1 - L w) from funext heL]
    exact ((hasFDerivAt_const (1:ℝ) y).sub L.hasFDerivAt).const_mul _
  have hNs (j : Fin 2) : normal j (fun x z ↦ (H x z)⁻¹) s y =
      (-((H s y)^2)⁻¹) * (lam * (0 - curvature u j * ε)) := by
    unfold normal SymbolCalculus.normalOp
    have H' := (hasFDerivAt_inv hH).comp y hn
    change HasFDerivAt (fun w ↦ (H s w)⁻¹) _ y at H'
    rw [H'.fderiv]
    change lam * (0 - L (single j 1)) * (-(H s y ^ 2)⁻¹) = _
    rw [hLapply]
    simp only [PiLp.single_apply]
    have hL : (∑ l : Fin 2, curvature u l * ε * (if l = j then 1 else 0)) = curvature u j * ε := by
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [hL]
    ring
  change horizontal _ (fun x z ↦ (H x z)⁻¹) s y = _
  unfold horizontal spatial
  have ha' := (ha.inv hH).deriv
  change deriv (fun x ↦ (H x y)⁻¹) s = _ at ha'
  change deriv (fun x ↦ (H x y)⁻¹) s + _ = _
  rw [ha']
  simp_rw [hNs]
  unfold invMetricHorizontal
  change _ = invMetric u (ε • y)^2 * ‖tangent u‖ * _
  have hInv : (H s y)⁻¹ = invMetric u (ε • y) := metric_inv_eq hs s y
  have hSpeed : ‖tangent u‖ = lam := hs.speed s
  rw [← hInv,hSpeed]
  simp only [Fin.sum_univ_two,alongVector,← omega_sample (a := a) (K := K) (γ := γ) (v := v),
    PiLp.smul_apply,smul_eq_mul,rotate_smul_apply,div_eq_mul_inv,inv_pow]
  ring

theorem horizontal_alongVector (hs : IsFramedCurve lam (γ · v) (e₁ · v) (e₂ · v))
    (s : ℝ) (y : ℝ²) (j : Fin 2) :
    horizontal (frameConnection (e₁ · v) (e₂ · v))
      (alongVector (frameConnection (e₁ · v) (e₂ · v)) j) s y =
      -omegaSlope (sample a K γ e₁ e₂ (s,v)) * rotate y j -
        omega (sample a K γ e₁ e₂ (s,v))^2 * y j := by
  let conn := frameConnection (e₁ · v) (e₂ · v)
  have ha : HasDerivAt (fun x ↦ alongVector conn j x y)
      (-omegaSlope (sample a K γ e₁ e₂ (s,v)) * rotate y j) s :=
    ((omega_derivative (a := a) (K := K) hs s).neg.mul_const _)
  have hc : Differentiable ℝ (fun y : ℝ² ↦ rotate y j) := by
    fin_cases j <;> simp [rotate] <;> fun_prop
  have hn (l : Fin 2) : normal l (alongVector conn j) s y = -conn s * rotate (single l 1) j := by
    unfold normal SymbolCalculus.normalOp alongVector
    rw [fderiv_const_mul (hc y),smul_apply,rotate_derivative]
    rfl
  change horizontal conn (alongVector conn j) s y = _
  unfold horizontal spatial
  rw [ha.deriv]
  simp_rw [hn]
  fin_cases j <;> simp [alongVector,rotate,PiLp.single_apply,omega_sample] <;> ring

end GPFilament.TubeOperator
