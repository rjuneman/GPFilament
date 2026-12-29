/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The operator represented by the moving form -/

@[expose] public noncomputable section

open MeasureTheory Set Function InnerProductSpace
open scoped ContDiff Laplacian

namespace GPFilament.Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
local notation "slab" T => Set.prod (Set.univ : Set ℝ³) (Icc (0 : ℝ) T)

/-- Taking a spatial slice of a smooth slab function is smooth. -/
theorem smooth_at_time {T t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → ℝ → E} (hf : ContDiffOn ℝ ∞ (uncurry f) (slab T)) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (f · t) :=
  contDiffOn_univ.mp (hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun x _ ↦ ⟨mem_univ x,ht⟩))

theorem smooth_dx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ³ → E}
    (hf : ContDiff ℝ ∞ f) (i : Fin 3) : ContDiff ℝ ∞ (dx i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dx_re {f : ℝ³ → ℂ} (hf : Differentiable ℝ f) (i : Fin 3) :
    dx i (fun x ↦ (f x).re) = fun x ↦ (dx i f x).re := by
  funext x
  exact congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (e i))
    (Complex.reCLM.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv

theorem dx_ofReal {f : ℝ³ → ℝ} (hf : Differentiable ℝ f) (i : Fin 3) :
    dx i (fun x ↦ (f x : ℂ)) = fun x ↦ ((dx i f x : ℝ) : ℂ) := by
  funext x
  exact congrArg (fun A : ℝ³ →L[ℝ] ℂ ↦ A (e i))
    (Complex.ofRealCLM.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv

theorem dx_coord {Y : ℝ³ → ℝ³} (hY : Differentiable ℝ Y) (i j : Fin 3) (x : ℝ³) :
    dx i (fun x ↦ Y x j) x = fderiv ℝ Y x (e i) j :=
  congrArg (fun A : ℝ³ →L[ℝ] ℝ ↦ A (e i)) ((PiLp.proj _ _ j).hasFDerivAt.comp x
    (hY x).hasFDerivAt).fderiv

theorem smooth_velocity {T t : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (Y · t) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  exact Complex.reCLM.contDiff.comp (smooth_at_time (H.velocity i).1 ht)

theorem smooth_phase {T t : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) : ContDiff ℝ ∞ (θ · t) :=
  Complex.reCLM.contDiff.comp (smooth_at_time H.phase.1 ht)

theorem bounded_velocity {T t : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) (i : Fin 3) : Bounded (fun x ↦ Y x t i) :=
  (bounded_slice (H.velocity i) ht).map Complex.reCLM

theorem bounded_dx_velocity {T t : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) (i j : Fin 3) :
    Bounded (dx i (fun x ↦ Y x t j)) := by
  change Bounded (dx i (fun x ↦ (↑(Y x t j) : ℂ).re))
  rw [dx_re ((smooth_at_time (H.velocity j).1 ht).differentiable (by simp))]
  exact (partial_bounded_slice hT (H.velocity j) i ht).map Complex.reCLM

theorem bounded_phase {T t : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ}
    (H : IsMovingData T V Y θ) (ht : t ∈ Icc 0 T) : Bounded (θ · t) :=
  (bounded_slice H.phase ht).map Complex.reCLM

theorem div_eq_sum {Y : ℝ³ → ℝ³} (hY : Differentiable ℝ Y) :
    fieldDivergence Y = fun x ↦ ∑ i, dx i (fun y ↦ Y y i) x := by
  funext x
  simp only [fieldDivergence,dx_coord hY]

theorem dx_inner {f g : ℝ³ → ℂ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) (x : ℝ³) : dx i (fun y ↦ ⟪f y,g y⟫_ℝ) x =
      ⟪f x,dx i g x⟫_ℝ + ⟪dx i f x,g x⟫_ℝ :=
  fderiv_inner_apply ℝ (hf x) (hg x) (e i)

theorem dx_mul {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f g : ℝ³ → E}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 3) (x : ℝ³) :
    dx i (fun y ↦ f y * g y) x = f x * dx i g x + dx i f x * g x := by
  have h := (hf x).hasFDerivAt.mul' (hg x).hasFDerivAt
  change HasFDerivAt (fun y ↦ f y * g y) _ x at h
  rw [dx, h.fderiv]
  rfl

theorem dx_I {f : ℝ³ → ℂ} (hf : Differentiable ℝ f) (i : Fin 3) (x : ℝ³) :
    dx i (fun y ↦ Complex.I * f y) x = Complex.I * dx i f x := by
  rw [dx_mul (differentiable_const _) hf]
  simp [dx]

theorem l1_mul {f g : ℝ³ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x ↦ f x * g x) :=
  memLp_one_iff_integrable.mp (hf.fun_mul hg)

theorem along_l2 {Y : ℝ³ → ℝ³} (hy : ∀ i, Bounded (fun x ↦ Y x i)) {f : ℝ³ → ℂ}
    (hf : ∀ i, MemLp (dx i f) 2 volume) : MemLp (fun x ↦ fderiv ℝ f x (Y x)) 2 volume := by
  have he (x : ℝ³) : fderiv ℝ f x (Y x) = ∑ i, Y x i • dx i f x :=
    along_eq_sum (fderiv ℝ f x) (Y x)
  simp_rw [he]
  apply memLp_finsetSum
  intro i _
  simpa only [Complex.real_smul,Complex.ofRealCLM_apply] using ((hy i).map Complex.ofRealCLM).mulL2 (hf i)

/-- A smooth field whose value and first derivatives are square integrable. -/
structure FirstOrder (f : ℝ³ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : MemLp f 2 volume
  gradient (i : Fin 3) : MemLp (dx i f) 2 volume

theorem firstOrder {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) : FirstOrder f :=
  ⟨hf.1,l2 hf,fun i ↦ l2 (partial_sobolev hf i)⟩

/-- The polarised density is integrable as soon as the fields and their gradients lie in `L²`. -/
theorem density_integrable {c : ℝ} {V : ℝ³ → ℂ} {Y : ℝ³ → ℝ³} {θ : ℝ³ → ℝ} {h k : ℝ³ → ℂ}
    (hV : Bounded V) (hY : ∀ i, Bounded (fun x ↦ Y x i)) (hθ : Bounded θ)
    (hh : MemLp h 2 volume) (hk : MemLp k 2 volume)
    (hdh : ∀ i, MemLp (dx i h) 2 volume) (hdk : ∀ i, MemLp (dx i k) 2 volume) :
    Integrable (movingDensity c V Y θ h k) := by
  have hkin : Integrable (fun x ↦ ∑ i, ⟪dx i h x,dx i k x⟫_ℝ) :=
    integrable_finsetSum _ (fun i _ ↦ l1_inner (hdh i) (hdk i))
  have hap := (hV.norm_sq.add (Bounded.const (-1 : ℝ))).mulL1 (l1_inner hh hk)
  have hr := (l1_mul (hV.innerL2 hh) (hV.innerL2 hk)).const_mul 2
  have hcur := ((l1_inner (hh.const_mul Complex.I) (along_l2 hY hdk)).add
    (l1_inner (hk.const_mul Complex.I) (along_l2 hY hdh))).const_mul (c/2)
  have hph := (hθ.mulL1 (l1_inner hh hk)).const_mul c
  unfold movingDensity
  exact (((hkin.add hap).add hr).sub hcur).add (by simpa only [mul_assoc] using hph)

/-- The two differential operators in the form differ by derivatives of integrable fluxes. -/
theorem operator_identity {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {t : ℝ} (ht : t ∈ Icc 0 T) {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : FirstOrder k) :
    Integrable (movingDensity c (V · t) (Y · t) (θ · t) h k) ∧
      Integrable (fun x ↦ ⟪movingOperator c (V · t) (Y · t) (θ · t) h x,k x⟫_ℝ) ∧
      movingForm c (V · t) (Y · t) (θ · t) h k =
        ∫ x, ⟪movingOperator c (V · t) (Y · t) (θ · t) h x,k x⟫_ℝ := by
  let y (i : Fin 3) (x : ℝ³) := Y x t i
  let p (x : ℝ³) := ⟪Complex.I * h x,k x⟫_ℝ
  let a (i : Fin 3) (x : ℝ³) := ⟪dx i h x,k x⟫_ℝ
  have hy (i : Fin 3) : Differentiable ℝ (y i) := by
    change Differentiable ℝ (fun x ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i) (Y x t))
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
      (smooth_velocity H ht)).differentiable (by simp)
  have hbs : ∀ i, Bounded (y i) := bounded_velocity H ht
  have hdy : ∀ i, Bounded (dx i (y i)) := fun i ↦ bounded_dx_velocity hT H ht i i
  have hd := density_integrable (c := c) (bounded_slice H.field ht) hbs (bounded_phase H ht)
    (l2 hh) hk.value (fun i ↦ l2 (partial_sobolev hh i)) hk.gradient
  have dh := hh.1.differentiable (by simp)
  have dk := hk.smooth.differentiable (by simp)
  have hI : Differentiable ℝ (fun x ↦ Complex.I * h x) := (differentiable_const _).mul dh
  have hp : Differentiable ℝ p := hI.inner ℝ dk
  have dI := fun i x ↦ dx_I dh i x
  have Dp (i : Fin 3) (x : ℝ³) : dx i p x =
      ⟪Complex.I * h x,dx i k x⟫_ℝ + ⟪Complex.I * dx i h x,k x⟫_ℝ := by
    change dx i (fun x ↦ ⟪Complex.I * h x,k x⟫_ℝ) x = _
    rw [dx_inner hI dk, dI]
  have Da (i : Fin 3) (x : ℝ³) : dx i (a i) x =
      ⟪dx i h x,dx i k x⟫_ℝ + ⟪dx i (dx i h) x,k x⟫_ℝ :=
    dx_inner ((smooth_dx hh.1 i).differentiable (by simp)) dk i x
  have Dyp (i : Fin 3) (x : ℝ³) : dx i (fun x ↦ y i x * p x) x =
      y i x * dx i p x + dx i (y i) x * p x := dx_mul (hy i) hp i x
  have hpi : Integrable p := l1_inner ((l2 hh).const_mul _) hk.value
  have hi (i : Fin 3) : Integrable (dx i (a i)) := by
    change Integrable (fun x ↦ dx i (a i) x)
    simp_rw [Da]
    exact (l1_inner (l2 (partial_sobolev hh i)) (hk.gradient i)).add
      (l1_inner (l2 (partial_sobolev (partial_sobolev hh i) i)) hk.value)
  have hj (i : Fin 3) : Integrable (dx i (fun x ↦ y i x * p x)) := by
    change Integrable (fun x ↦ dx i (fun x ↦ y i x * p x) x)
    simp_rw [Dyp,Dp]
    exact ((hbs i).mulL1 ((l1_inner ((l2 hh).const_mul _) (hk.gradient i)).add
      (l1_inner ((l2 (partial_sobolev hh i)).const_mul _) hk.value))).add ((hdy i).mulL1 hpi)
  have ha0 (i : Fin 3) : ∫ x, dx i (a i) x = 0 :=
    integral_partial_zero (((smooth_dx hh.1 i).differentiable (by simp)).inner ℝ dk) i
      (l1_inner (l2 (partial_sobolev hh i)) hk.value) (hi i)
  have hp0 (i : Fin 3) : ∫ x, dx i (fun x ↦ y i x * p x) x = 0 :=
    integral_partial_zero ((hy i).mul hp) i ((hbs i).mulL1 hpi) (hj i)
  have hflux (x : ℝ³) : ⟪movingOperator c (V · t) (Y · t) (θ · t) h x,k x⟫_ℝ =
      movingDensity c (V · t) (Y · t) (θ · t) h k x - (∑ i, dx i (a i) x) +
        c/2 * ∑ i, dx i (fun x ↦ y i x * p x) x := by
    have hAh : fderiv ℝ h x (Y x t) = ∑ i, y i x • dx i h x :=
      along_eq_sum (fderiv ℝ h x) (Y x t)
    have hAk : fderiv ℝ k x (Y x t) = ∑ i, y i x • dx i k x :=
      along_eq_sum (fderiv ℝ k x) (Y x t)
    simp only [Da,Dyp,Dp]
    simp only [movingOperator,transport,movingDensity,p,laplacian_eq_sum hh.1,
      div_eq_sum ((smooth_velocity H ht).differentiable (by simp)),hAh,hAk,y,dx,Fin.sum_univ_three]
    simp only [real_inner_complex,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.neg_re,Complex.neg_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,Complex.smul_re,Complex.smul_im]
    ring
  refine ⟨hd, ?_, ?_⟩
  · simp_rw [hflux]
    exact (hd.sub (integrable_finsetSum _ (fun i _ ↦ hi i))).add
      ((integrable_finsetSum _ (fun i _ ↦ hj i)).const_mul (c/2))
  · unfold movingForm
    simp_rw [hflux]
    let b := movingDensity c (V · t) (Y · t) (θ · t) h k
    let A (x : ℝ³) := ∑ i, dx i (a i) x
    let P (x : ℝ³) := ∑ i, dx i (fun x ↦ y i x * p x) x
    have hAi : Integrable A := integrable_finsetSum _ (fun i _ ↦ hi i)
    have hPi : Integrable P := integrable_finsetSum _ (fun i _ ↦ hj i)
    change (∫ x, b x) = ∫ x, (b - A) x + c/2 * P x
    rw [integral_add (hd.sub hAi) (hPi.const_mul (c/2))]
    change (∫ x, b x) = (∫ x, b x - A x) + ∫ x, c/2 * P x
    rw [integral_sub hd hAi,integral_const_mul]
    dsimp only [A,P]
    rw [
      integral_finsetSum _ (fun i _ ↦ hi i),integral_finsetSum _ (fun i _ ↦ hj i)]
    simp [b,ha0,hp0]

end GPFilament.Moving
