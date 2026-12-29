/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingOperator

/-! # Spatial differentiation of the transport -/

@[expose] public noncomputable section

open MeasureTheory Set Function InnerProductSpace
open scoped ContDiff

namespace GPFilament.Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

theorem dx_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ³ → E}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 3) (x : ℝ³) :
    dx i (fun x ↦ f x + g x) x = dx i f x + dx i g x := by
  unfold dx
  rw [fderiv_fun_add (hf x) (hg x)]
  rfl

theorem dx_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι)
    {f : ι → ℝ³ → E} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (j : Fin 3) (x : ℝ³) :
    dx j (fun x ↦ ∑ i ∈ s, f i x) x = ∑ i ∈ s, dx j (f i) x := by
  have hd := HasFDerivAt.fun_sum (u := s) (fun i hi ↦ (hf i hi x).hasFDerivAt)
  unfold dx
  rw [hd.fderiv]
  exact map_sum (ContinuousLinearMap.apply ℝ E (e j)) _ _

theorem smooth_div {Y : ℝ³ → ℝ³} (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (fieldDivergence Y) := by
  rw [div_eq_sum (hY.differentiable (by simp))]
  exact ContDiff.sum (fun j _ ↦ smooth_dx
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff.comp hY) j)

theorem bounded_second_real {T t : ℝ} (hT : 0 < T) {a : ℝ³ → ℝ → ℂ}
    (ha : IsSlabBounded T a) (ht : t ∈ Icc 0 T) (i j : Fin 3) :
    Bounded (dx i (dx j (fun x ↦ (a x t).re))) := by
  rw [dx_re ((smooth_at_time ha.1 ht).differentiable (by simp)),
    dx_re ((smooth_dx (smooth_at_time ha.1 ht) j).differentiable (by simp)),
    ← space_eq hT ha.1 j ht]
  exact (partial_bounded_slice hT (dir_bounded hT ha (e j,0)) i ht).map Complex.reCLM

theorem bounded_div {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) : Bounded (fieldDivergence (Y · t)) := by
  rw [div_eq_sum ((smooth_velocity H ht).differentiable (by simp))]
  exact Bounded.sum _ (fun i _ ↦ bounded_dx_velocity hT H ht i i)

theorem bounded_dx_div {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) (j : Fin 3) :
    Bounded (dx j (fieldDivergence (Y · t))) := by
  rw [div_eq_sum ((smooth_velocity H ht).differentiable (by simp))]
  have he (x : ℝ³) := dx_sum Finset.univ (f := fun i ↦ dx i (fun x ↦ Y x t i))
    (fun i _ ↦ (smooth_dx (Complex.reCLM.contDiff.comp (smooth_at_time (H.velocity i).1 ht)) i).differentiable
      (by simp)) j x
  rw [funext he]
  exact Bounded.sum _ (fun i _ ↦ bounded_second_real hT (H.velocity i) ht j i)

theorem bounded_dx_phase {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) (i : Fin 3) :
    Bounded (dx i (θ · t)) := by
  change Bounded (dx i (fun x ↦ (↑(θ x t) : ℂ).re))
  rw [dx_re ((smooth_at_time H.phase.1 ht).differentiable (by simp))]
  exact (partial_bounded_slice hT H.phase i ht).map Complex.reCLM

/-- The order-zero coefficient of the skew transport. -/
def transportWeight (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (x : ℝ³) : ℂ :=
  ((fieldDivergence Y x / 2 : ℝ) : ℂ) - Complex.I * θ x

theorem transport_eq_sum (Y : ℝ³ → ℝ³) (θ : ℝ³ → ℝ) (h : ℝ³ → ℂ) :
    transport Y θ h = fun x ↦ (∑ i, (Y x i : ℂ) * dx i h x) + transportWeight Y θ x * h x := by
  funext x
  unfold transport transportWeight
  rw [along_eq_sum (fderiv ℝ h x) (Y x)]
  simp only [dx, Complex.real_smul,sub_mul,mul_assoc]
  abel

theorem transportWeight_smooth {Y : ℝ³ → ℝ³} {θ : ℝ³ → ℝ} (hY : ContDiff ℝ ∞ Y) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (transportWeight Y θ) :=
  (Complex.ofRealCLM.contDiff.comp ((smooth_div hY).div_const 2)).sub
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ))

theorem dx_weight {Y : ℝ³ → ℝ³} {θ : ℝ³ → ℝ} (hY : ContDiff ℝ ∞ Y) (hθ : ContDiff ℝ ∞ θ)
    (i : Fin 3) (x : ℝ³) : dx i (transportWeight Y θ) x =
      ((dx i (fieldDivergence Y) x / 2 : ℝ) : ℂ) - Complex.I * (dx i θ x : ℝ) := by
  have hd := (smooth_div hY).differentiable (by simp)
  have ht := hθ.differentiable (by simp)
  have he : dx i (fun x ↦ fieldDivergence Y x / 2) x = dx i (fieldDivergence Y) x / 2 := by
    simp only [div_eq_mul_inv]
    rw [dx_mul hd (differentiable_const _)]
    simp [dx]
  unfold transportWeight
  have hd₂ := ((smooth_div hY).div_const 2).differentiable (by simp)
  have h₁ : DifferentiableAt ℝ (fun x ↦ ((fieldDivergence Y x / 2 : ℝ) : ℂ)) x :=
    (Complex.ofRealCLM.differentiable.comp hd₂) x
  have h₂ : DifferentiableAt ℝ (fun x ↦ Complex.I * (θ x : ℂ)) x :=
    ((Complex.ofRealCLM.differentiable.comp ht).const_mul Complex.I) x
  change (fderiv ℝ ((fun x ↦ ((fieldDivergence Y x / 2 : ℝ) : ℂ)) -
    (fun x ↦ Complex.I * (θ x : ℂ))) x) (e i) = _
  rw [fderiv_sub h₁ h₂]
  change dx i (fun x ↦ ((fieldDivergence Y x / 2 : ℝ) : ℂ)) x -
    dx i (fun x ↦ Complex.I * (θ x : ℂ)) x = _
  have hθc : Differentiable ℝ (fun x ↦ (θ x : ℂ)) := Complex.ofRealCLM.differentiable.comp ht
  rw [dx_I hθc,dx_ofReal hd₂,dx_ofReal ht]
  simp only [he]

theorem dx_transport {Y : ℝ³ → ℝ³} {θ : ℝ³ → ℝ} {h : ℝ³ → ℂ}
    (hY : ContDiff ℝ ∞ Y) (hθ : ContDiff ℝ ∞ θ) (hh : ContDiff ℝ ∞ h) (i : Fin 3) (x : ℝ³) :
    dx i (transport Y θ h) x =
      (∑ j, ((Y x j : ℂ) * dx i (dx j h) x + (dx i (fun x ↦ Y x j) x : ℝ) * dx j h x)) +
      (transportWeight Y θ x * dx i h x + dx i (transportWeight Y θ) x * h x) := by
  let a (j : Fin 3) (x : ℝ³) : ℂ := (Y x j : ℝ)
  have ha (j : Fin 3) : Differentiable ℝ (fun x ↦ Y x j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiable.comp (hY.differentiable (by simp))
  have hac (j : Fin 3) : Differentiable ℝ (a j) := Complex.ofRealCLM.differentiable.comp (ha j)
  have hP (j : Fin 3) : Differentiable ℝ (fun x ↦ (Y x j : ℂ) * dx j h x) :=
    (hac j).mul ((smooth_dx hh j).differentiable (by simp))
  have hW := (transportWeight_smooth hY hθ).differentiable (by simp)
  have hs : Differentiable ℝ (fun x ↦ ∑ j, (Y x j : ℂ) * dx j h x) :=
    Differentiable.fun_sum (fun j _ ↦ hP j)
  have hw : Differentiable ℝ (fun x ↦ transportWeight Y θ x * h x) := hW.mul (hh.differentiable (by simp))
  rw [transport_eq_sum,dx_add hs hw,
    dx_sum _ (fun j _ ↦ hP j), dx_mul hW (hh.differentiable (by simp))]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [dx_mul (hac j) ((smooth_dx hh j).differentiable (by simp))]
  change (_ + dx i (fun x ↦ (Y x j : ℂ)) x * _) = _
  rw [dx_ofReal (ha j)]

namespace FirstOrder

theorem add {f g : ℝ³ → ℂ} (hf : FirstOrder f) (hg : FirstOrder g) : FirstOrder (fun x ↦ f x + g x) := by
  refine ⟨hf.smooth.add hg.smooth,hf.value.add hg.value,fun i ↦ ?_⟩
  have he := dx_add (hf.smooth.differentiable (by simp)) (hg.smooth.differentiable (by simp)) i
  rw [funext he]
  exact (hf.gradient i).add (hg.gradient i)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ³ → ℂ} (hf : ∀ i ∈ s, FirstOrder (f i)) :
    FirstOrder (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨ContDiff.sum (fun i hi ↦ (hf i hi).smooth),
    memLp_finsetSum _ (fun i hi ↦ (hf i hi).value),fun j ↦ ?_⟩
  rw [funext (dx_sum s (fun i hi ↦ (hf i hi).smooth.differentiable (by simp)) j)]
  exact memLp_finsetSum _ (fun i hi ↦ (hf i hi).gradient j)

theorem mulBounded {a f : ℝ³ → ℂ} (hf : FirstOrder f) (ha : ContDiff ℝ ∞ a)
    (ha₀ : Bounded a) (ha₁ : ∀ i, Bounded (dx i a)) : FirstOrder (fun x ↦ a x * f x) := by
  refine ⟨ha.mul hf.smooth,ha₀.mulL2 hf.value,fun i ↦ ?_⟩
  rw [funext (dx_mul (ha.differentiable (by simp)) (hf.smooth.differentiable (by simp)) i)]
  exact (ha₀.mulL2 (hf.gradient i)).add ((ha₁ i).mulL2 hf.value)

theorem const_mul {f : ℝ³ → ℂ} (hf : FirstOrder f) (a : ℂ) : FirstOrder (fun x ↦ a * f x) :=
  hf.mulBounded contDiff_const (Bounded.const a) (fun i ↦ by
    change Bounded (fun x ↦ fderiv ℝ (fun _ : ℝ³ ↦ a) x (e i))
    simp only [fderiv_const_apply]
    exact Bounded.const (0 : ℂ))

end FirstOrder

private theorem weight_bounded {d θ : ℝ³ → ℝ} (hd : Bounded d) (hθ : Bounded θ) :
    Bounded (fun x ↦ ((d x / 2 : ℝ) : ℂ) - Complex.I * θ x) := by
  have h₁ := hd.map ((ContinuousLinearMap.mul ℝ ℂ (1/2)).comp Complex.ofRealCLM)
  have h₂ := hθ.map ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM)
  convert h₁.add h₂.neg using 1
  funext x
  simp [sub_eq_add_neg,div_eq_mul_inv,mul_comm]

theorem transport_firstOrder {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) : FirstOrder (transport (Y · t) (θ · t) h) := by
  have hY := smooth_velocity H ht
  have hθ := smooth_phase H ht
  have ha (j : Fin 3) : ContDiff ℝ ∞ (fun x ↦ ((Y x t j : ℝ) : ℂ)) :=
    smooth_at_time (f := fun x t ↦ ((Y x t j : ℝ) : ℂ)) (H.velocity j).1 ht
  have hd (j : Fin 3) : Differentiable ℝ (fun x ↦ Y x t j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiable.comp (hY.differentiable (by simp))
  have hw (i : Fin 3) : Bounded (dx i (transportWeight (Y · t) (θ · t))) := by
    rw [funext (dx_weight hY hθ i)]
    exact weight_bounded (bounded_dx_div hT H ht i) (bounded_dx_phase hT H ht i)
  have h₁ (j : Fin 3) : FirstOrder (fun x ↦ (Y x t j : ℝ) * (dx j h x : ℂ)) := by
    refine (firstOrder (partial_sobolev hh j)).mulBounded (ha j)
      ((bounded_velocity H ht j).map Complex.ofRealCLM) (fun i ↦ ?_)
    rw [dx_ofReal (hd j)]
    exact (bounded_dx_velocity hT H ht i j).map Complex.ofRealCLM
  rw [transport_eq_sum]
  exact (FirstOrder.sum _ (fun j _ ↦ h₁ j)).add ((firstOrder hh).mulBounded
    (transportWeight_smooth hY hθ) (weight_bounded (bounded_div hT H ht) (bounded_phase H ht)) hw)

theorem movingDeriv_firstOrder {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T)
    {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev T h) : FirstOrder (movingDeriv T Y θ h · t) := by
  have he : (movingDeriv T Y θ h · t) = fun x ↦ time T h x t + transport (Y · t) (θ · t) (h · t) x := by
    funext x
    rw [time_eq hT hh.1 ht x]
    rfl
  rw [he]
  exact (firstOrder (slab_smooth_slice hT (time_sobolev hT hh) ht)).add
    (transport_firstOrder hT H ht (slab_smooth_slice hT hh ht))


end GPFilament.Moving
