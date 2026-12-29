/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Geometry.Chart
public import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import GPFilament.Analysis.TimeExtension
import GPFilament.Analysis.TimeExtensionWeights

/-! # Spatial and time derivatives in periodic normal coordinates -/

@[expose] public section

open MeasureTheory Filter Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace Laplacian Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation:74 v:74 " ×ₑ " v':75 => WithLp.toLp 2 (WithLp.ofLp v ⨯₃ WithLp.ofLp v')

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {L T lam ρ : ℝ} {c e₁ e₂ : ℝ → ℝ³} {γ E₁ E₂ : ℝ → ℝ → ℝ³}

private def J (z : ℝ²) : ℝ² := !₂[-z 1, z 0]

private theorem tubeLinear_normal (c e₁ e₂ : ℝ → ℝ³) (s : ℝ) (z w : ℝ²) :
    tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s) (0, w) =
      w 0 • e₁ s + w 1 • e₂ s := by simp [tubeLinear_apply]

private theorem tubeLinear_horizontal (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²) :
    tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)
        (1, -frameConnection e₁ e₂ s • J z) =
      (lam * tubeFactor lam c e₁ e₂ s z) • framedTangent lam c s := by
  rw [tubeLinear_apply, one_smul, h.tubeVelocity]
  change _ + (-frameConnection e₁ e₂ s * -z 1) • e₁ s +
    (-frameConnection e₁ e₂ s * z 0) • e₂ s = _
  module

private theorem tubeLinear_surjective (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) (z : ℝ²)
    (hh : 0 < tubeFactor lam c e₁ e₂ s z) :
    Surjective (tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)) := by
  let D := tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)
  let A := lam * tubeFactor lam c e₁ e₂ s z
  have ha : A ≠ 0 := (mul_pos h.pos hh).ne'
  intro v
  let w : ℝ² := !₂[⟪v, e₁ s⟫_ℝ, ⟪v, e₂ s⟫_ℝ]
  refine ⟨(A⁻¹ * ⟪v, framedTangent lam c s⟫_ℝ) • (1, -frameConnection e₁ e₂ s • J z) + (0,w), ?_⟩
  change D (_ + _) = _
  rw [map_add, map_smul]
  dsimp only [D]
  rw [tubeLinear_horizontal h, tubeLinear_normal c e₁ e₂, smul_smul]
  change ((A⁻¹ * _) * A) • _ + _ = _
  rw [mul_comm _ A, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, ← add_assoc]
  exact h.expand s v

private theorem fderiv_inl {g : ℝ → ℝ² → F} {s : ℝ} {z : ℝ²}
    {D : (ℝ × ℝ²) →L[ℝ] F} (hg : HasFDerivAt (uncurry g) D (s,z)) :
    deriv (g · z) s = D (1,0) := by
  have h : HasDerivAt (fun u : ℝ ↦ (u,z)) (1,0) s :=
    HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s z)
  exact (hg.comp_hasDerivAt_of_eq s h rfl).deriv

private theorem fderiv_inr {g : ℝ → ℝ² → F} {s : ℝ} {z : ℝ²}
    {D : (ℝ × ℝ²) →L[ℝ] F} (hg : HasFDerivAt (uncurry g) D (s,z)) (w : ℝ²) :
    fderiv ℝ (g s) z w = D (0,w) := by
  have hf : HasFDerivAt (fun w : ℝ² ↦ (s,w)) (ContinuousLinearMap.inr ℝ ℝ ℝ²) z :=
    hasFDerivAt_prodMk_right s z
  exact congrArg (fun l : ℝ² →L[ℝ] F ↦ l w) (hg.comp z hf).fderiv

private theorem horizontal_chain {g : ℝ → ℝ² → F} {s : ℝ} {z : ℝ²}
    {D : (ℝ × ℝ²) →L[ℝ] F} (hg : HasFDerivAt (uncurry g) D (s,z)) :
    horizontalDeriv e₁ e₂ g s z = D (1, -frameConnection e₁ e₂ s • J z) := by
  rw [horizontalDeriv, fderiv_inl hg, angularDeriv, fderiv_inr hg]
  change D (1,0) - frameConnection e₁ e₂ s • D (0,J z) = _
  rw [← map_smul, ← map_sub]
  congr 1
  exact Prod.ext (by simp) (by simp [neg_smul])

/-- The gradient in tube coordinates. -/
theorem fderiv_tube (h : IsFramedCurve lam c e₁ e₂) {s : ℝ} {z : ℝ²}
    (hh : 0 < tubeFactor lam c e₁ e₂ s z) {f : ℝ³ → F} {g : ℝ → ℝ² → F}
    (hf : DifferentiableAt ℝ f (tubePoint c e₁ e₂ s z))
    (hg : ∀ᶠ p in 𝓝 (s, z), f (tubePoint c e₁ e₂ p.1 p.2) = g p.1 p.2) (v : ℝ³) :
    fderiv ℝ f (tubePoint c e₁ e₂ s z) v =
      ((lam * tubeFactor lam c e₁ e₂ s z)⁻¹ * ⟪v, lam⁻¹ • deriv c s⟫_ℝ) • horizontalDeriv e₁ e₂ g s z
        + fderiv ℝ (g s) z !₂[⟪v, e₁ s⟫_ℝ, ⟪v, e₂ s⟫_ℝ] := by
  let d := fderiv ℝ f (tubePoint c e₁ e₂ s z)
  have he : f ∘ uncurry (tubePoint c e₁ e₂) =ᶠ[𝓝 (s,z)] uncurry g := hg
  have hc := (hf.hasFDerivAt.comp (s,z) (h.hasFDerivAt_tubePoint s z)).congr_of_eventuallyEq he.symm
  have hs : horizontalDeriv e₁ e₂ g s z =
      d ((lam * tubeFactor lam c e₁ e₂ s z) • framedTangent lam c s) :=
    (horizontal_chain (e₁ := e₁) (e₂ := e₂) hc).trans
      (congrArg d (tubeLinear_horizontal h s z))
  let w : ℝ² := !₂[⟪v, e₁ s⟫_ℝ, ⟪v, e₂ s⟫_ℝ]
  have hz : fderiv ℝ (g s) z w = d (w 0 • e₁ s + w 1 • e₂ s) :=
    (fderiv_inr hc w).trans (congrArg d (tubeLinear_normal c e₁ e₂ s z w))
  have hp := mul_pos h.pos hh
  change d v = ((lam * tubeFactor lam c e₁ e₂ s z)⁻¹ * ⟪v, framedTangent lam c s⟫_ℝ) •
    horizontalDeriv e₁ e₂ g s z + fderiv ℝ (g s) z w
  rw [hs, hz, ← map_smul, ← map_add, smul_smul, show
    ((lam * tubeFactor lam c e₁ e₂ s z)⁻¹ * ⟪v, framedTangent lam c s⟫_ℝ) *
      (lam * tubeFactor lam c e₁ e₂ s z) = ⟪v, framedTangent lam c s⟫_ℝ by
        rw [mul_comm _ (lam * tubeFactor lam c e₁ e₂ s z), ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]]
  congr 1
  simpa [w, add_assoc] using (h.expand s v).symm

private theorem tangent_deriv (h : IsFramedCurve lam c e₁ e₂) (s : ℝ) :
    deriv (framedTangent lam c) s = lam • (normalCurvature lam c e₁ e₂ s 0 • e₁ s +
      normalCurvature lam c e₁ e₂ s 1 • e₂ s) := by
  have hd := (h.smooth.deriv' (n := ∞)).differentiable (by simp)
  have he := deriv_inner_of_const hd hd (k := lam ^ 2)
    (fun u ↦ by rw [real_inner_self_eq_norm_sq, h.speed]) s
  rw [real_inner_comm (deriv (deriv c) s) (deriv c s)] at he
  have hz : ⟪deriv (deriv c) s, framedTangent lam c s⟫_ℝ = 0 := by
    rw [framedTangent, real_inner_smul_right]
    have : ⟪deriv (deriv c) s, deriv c s⟫_ℝ = 0 := by linarith
    rw [this, mul_zero]
  have hv := h.expand s (deriv (deriv c) s)
  rw [hz, zero_smul, zero_add] at hv
  have ht : deriv (framedTangent lam c) s = lam⁻¹ • deriv (deriv c) s :=
    ((hd s).hasDerivAt.const_smul lam⁻¹).deriv
  rw [ht, ← hv, smul_add, smul_add,
    smul_smul, smul_smul, smul_smul, smul_smul]
  simp only [normalCurvature, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2 <;> field_simp [h.pos.ne']

private theorem hessian_diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    iteratedFDeriv ℝ 2 f x ![v,v] = fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v := by
  have hh := (hf.differentiableAt_iteratedFDeriv (m := 1) (by norm_num))
  simpa [iteratedFDeriv_one_apply] using hh.iteratedFDeriv_succ_apply_left' (m := ![v,v])

/-- The Laplacian in tube coordinates. -/
theorem laplacian_tube (h : IsFramedCurve lam c e₁ e₂) {s : ℝ} {z : ℝ²}
    (hh : 0 < tubeFactor lam c e₁ e₂ s z) {f : ℝ³ → F} {g : ℝ → ℝ² → F}
    (hf : ContDiffAt ℝ 2 f (tubePoint c e₁ e₂ s z))
    (hg : ∀ᶠ p in 𝓝 (s, z), f (tubePoint c e₁ e₂ p.1 p.2) = g p.1 p.2) :
    (Δ f) (tubePoint c e₁ e₂ s z) =
      (Δ (g s)) z - (tubeFactor lam c e₁ e₂ s z)⁻¹ • fderiv ℝ (g s) z (normalCurvature lam c e₁ e₂ s)
        + (lam * tubeFactor lam c e₁ e₂ s z)⁻¹ • horizontalDeriv e₁ e₂
            (fun s z ↦ (lam * tubeFactor lam c e₁ e₂ s z)⁻¹ • horizontalDeriv e₁ e₂ g s z) s z := by
  let X := uncurry (tubePoint c e₁ e₂)
  let x := X (s,z)
  have hfx : ContDiffAt ℝ 2 f x := hf
  let B := tubeLinear (deriv c s + z 0 • deriv e₁ s + z 1 • deriv e₂ s) (e₁ s) (e₂ s)
  let τ := framedTangent lam c
  let κ := normalCurvature lam c e₁ e₂
  let H := tubeFactor lam c e₁ e₂
  let A (u : ℝ) (w : ℝ²) := lam * H u w
  let K (u : ℝ) (w : ℝ²) := (A u w)⁻¹ • horizontalDeriv e₁ e₂ g u w
  let d := fderiv ℝ f
  let M := fderiv ℝ d x
  have hX : HasFDerivAt X B (s,z) := h.hasFDerivAt_tubePoint s z
  have hd : HasFDerivAt d M x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have he : f ∘ X =ᶠ[𝓝 (s,z)] uncurry g := hg
  have hp := (hX.continuousAt.eventually (hf.eventually (by simp))).and he.eventuallyEq_nhds
  have hG : ContDiffAt ℝ 2 (uncurry g) (s,z) := by
    have H₀ : ContDiff ℝ 2 X := by
      exact ((h.smooth.of_le (by simp)).comp contDiff_fst).add
        (((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_snd).smul
          ((h.smooth_fst.of_le (by simp)).comp contDiff_fst)) |>.add
        (((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_snd).smul
          ((h.smooth_snd.of_le (by simp)).comp contDiff_fst))
    exact (hf.comp (s,z) H₀.contDiffAt).congr_of_eventuallyEq he.symm
  have hgz : ContDiffAt ℝ 2 (g s) z :=
    hG.comp z (contDiff_prodMk_right s).contDiffAt
  have hpos : ∀ᶠ p in 𝓝 (s,z), 0 < H p.1 p.2 := by
    have hk : Continuous κ := by
      have hcc := ((h.smooth.deriv' (n := ∞)).deriv' (n := ∞)).continuous
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact (hcc.inner h.smooth_fst.continuous).div_const _
        · exact (hcc.inner h.smooth_snd.continuous).div_const _)
    have hH : Continuous (uncurry H) :=
      continuous_const.sub ((hk.comp continuous_fst).inner continuous_snd)
    exact hH.continuousAt.eventually (lt_mem_nhds hh)
  have hτ : Differentiable ℝ τ :=
    ((h.smooth.deriv' (n := ∞)).const_smul _).differentiable (by simp)
  -- The scaled horizontal derivative is the spatial derivative in the unit tangent direction.
  have hK : (fun p ↦ d (X p) (τ p.1)) =ᶠ[𝓝 (s,z)] uncurry K := by
    filter_upwards [hp, hpos] with p hp hpos
    have hv := fderiv_tube h hpos (hp.1.differentiableAt (by simp)) hp.2 (τ p.1)
    change d (X p) (τ p.1) = (A p.1 p.2)⁻¹ • horizontalDeriv e₁ e₂ g p.1 p.2
    change d (X p) (τ p.1) = ((A p.1 p.2)⁻¹ * ⟪τ p.1, τ p.1⟫_ℝ) • _ +
      fderiv ℝ (g p.1) p.2 _ at hv
    have hz : (!₂[(0 : ℝ),0] : ℝ²) = 0 := by ext i; fin_cases i <;> rfl
    simpa [τ, h.inner_tangent_fst, h.inner_tangent_snd, real_inner_self_eq_norm_sq,
      h.norm_tangent, hz] using hv
  have hHor : horizontalDeriv e₁ e₂ K s z =
      d x (deriv τ s) + A s z • M (τ s) (τ s) := by
    have ht := ((hτ s).hasDerivAt.hasFDerivAt.comp (s,z) hasFDerivAt_fst)
    have hK' := ((hd.comp (s,z) hX).clm_apply ht).congr_of_eventuallyEq hK.symm
    have hv := horizontal_chain (e₁ := e₁) (e₂ := e₂) hK'
    have hw : horizontalDeriv e₁ e₂ K s z =
        d x (deriv τ s) + M (B (1, -frameConnection e₁ e₂ s • J z)) (τ s) := by
      simpa [d, x, ContinuousLinearMap.flip_apply] using hv
    rw [show B (1, -frameConnection e₁ e₂ s • J z) = A s z • τ s from
      tubeLinear_horizontal h s z, map_smul] at hw
    exact hw
  have hNormal (w : ℝ²) :
      fderiv ℝ (g s) z w = d x (w 0 • e₁ s + w 1 • e₂ s) :=
    (fderiv_inr ((hf.differentiableAt (by simp)).hasFDerivAt.comp (s,z) hX
      |>.congr_of_eventuallyEq he.symm) w).trans (congrArg (d x) (tubeLinear_normal c e₁ e₂ s z w))
  -- In each fixed normal plane the chart is affine, so the Hessian pulls back directly.
  have hN₂ (w : ℝ²) :
      iteratedFDeriv ℝ 2 (g s) z ![w,w] =
        iteratedFDeriv ℝ 2 f x ![w 0 • e₁ s + w 1 • e₂ s, w 0 • e₁ s + w 1 • e₂ s] := by
    let N := w 0 • e₁ s + w 1 • e₂ s
    have hew : (fun y ↦ fderiv ℝ (g s) y w) =ᶠ[𝓝 z] fun y ↦ d (X (s,y)) N := by
      have hh' : Tendsto (fun y : ℝ² ↦ (s,y)) (𝓝 z) (𝓝 (s,z)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [hh'.eventually hp] with y hy
      exact (fderiv_inr ((hy.1.differentiableAt (by simp)).hasFDerivAt.comp (s,y)
        (h.hasFDerivAt_tubePoint s y) |>.congr_of_eventuallyEq hy.2.symm) w).trans
          (congrArg (d (X (s,y))) (tubeLinear_normal c e₁ e₂ s y w))
    have hslice := hX.comp z (hasFDerivAt_prodMk_right s z)
    have hleft := ((hd.comp z hslice).clm_apply (hasFDerivAt_const N z)).congr_of_eventuallyEq hew
    have hright := hd.clm_apply (hasFDerivAt_const N x)
    rw [hessian_diagonal hgz w, hessian_diagonal hfx N, hleft.fderiv, hright.fderiv]
    have hBN : B (0,w) = N := tubeLinear_normal c e₁ e₂ s z w
    simp [ContinuousLinearMap.flip_apply, hBN]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (h.basis s),
    laplacian_eq_iteratedFDeriv_orthonormalBasis (g s) (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [h.basis_coe, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, hN₂]
  simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, Matrix.vecHead, Matrix.vecTail]
  change iteratedFDeriv ℝ 2 f x ![τ s, τ s] + iteratedFDeriv ℝ 2 f x ![e₁ s, e₁ s] +
    iteratedFDeriv ℝ 2 f x ![e₂ s, e₂ s] = _
  rw [hessian_diagonal hfx (τ s), show fderiv ℝ (fun y ↦ fderiv ℝ f y (τ s)) x (τ s) =
      M (τ s) (τ s) from by
        rw [(hd.clm_apply (hasFDerivAt_const (τ s) x)).fderiv]
        simp [ContinuousLinearMap.flip_apply]]
  let n₁ := iteratedFDeriv ℝ 2 f x ![e₁ s, e₁ s]
  let n₂ := iteratedFDeriv ℝ 2 f x ![e₂ s, e₂ s]
  suffices (M (τ s)) (τ s) + n₁ + n₂ = n₁ + n₂ - (H s z)⁻¹ • fderiv ℝ (g s) z (κ s) +
      (A s z)⁻¹ • horizontalDeriv e₁ e₂ K s z by
    simpa [A, H, K, κ, n₁, n₂] using this
  have hτderiv : deriv τ s = lam • (κ s 0 • e₁ s + κ s 1 • e₂ s) := tangent_deriv h s
  rw [hHor, hτderiv, map_smul, ← hNormal, smul_add, smul_smul, smul_smul,
    inv_mul_cancel₀ (mul_pos h.pos hh).ne', one_smul]
  have hA : (A s z)⁻¹ * lam = (H s z)⁻¹ := by
    rw [show A s z = lam * H s z from rfl, mul_inv, mul_right_comm, inv_mul_cancel₀ h.pos.ne', one_mul]
  rw [hA]
  abel

private theorem framedSlice (h : IsConstantSpeedFamily L T γ)
    (he : IsOrientedNormalFrame L T γ E₁ E₂) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsFramedCurve (speed γ t) (γ · t) (E₁ · t) (E₂ · t) :=
  ⟨norm_pos_iff.mpr (h.embedded.deriv_ne_zero t ht 0), contDiff_slice h.embedded.smooth ht,
    contDiff_slice he.smooth.1 ht, contDiff_slice he.smooth.2 ht, h.norm_deriv t ht,
    he.orthonormal t ht, fun s ↦ by rw [he.cross_eq t ht s, h.norm_deriv t ht s]⟩

private theorem extendTime (hT : 0 < T) {G : ℝ → ℝ → ℝ³}
    (hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ Icc 0 T)) :
    ∃ G' : ℝ → ℝ → ℝ³, ContDiff ℝ ∞ (uncurry G') ∧
      ∀ s t, t ∈ Icc 0 T → G' s t = G s t := by
  obtain ⟨a, ha⟩ := Prelim.exists_isExtensionWeight
  let η := T / 2
  have hη : 0 < η := half_pos hT
  let χ (x : ℝ) := 1 - Real.smoothTransition ((x - η / 2) / (η / 2))
  have hχ : Prelim.IsEndCutoff η χ := by
    refine ⟨contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)), ?_, ?_⟩
    · intro x hx
      exact sub_eq_self.2 (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (half_pos hη).le))
    · intro x hx
      exact sub_eq_zero.2 (Real.smoothTransition.one_of_one_le
        ((one_le_div (half_pos hη)).2 (by linarith))).symm
  let G' (s t : ℝ) := Prelim.timeExtend a χ 0 T (G s) t
  refine ⟨G', (ha.contDiff_timeExtend hη (by dsimp [η]; linarith) hχ
    (contDiffOn_time_first hG)).comp (contDiff_snd.prodMk contDiff_fst), ?_⟩
  exact fun s t ht ↦ (Prelim.timeExtend_eq hη hχ (G s)).1 t ht

/-- The coordinates are smooth functions of space and time, including the ends of the time interval. -/
theorem exists_smooth_tube_coordinates (h : IsConstantSpeedFamily L T γ) (hL : 0 < L) (hT : 0 < T)
    (he : IsOrientedNormalFrame L T γ E₁ E₂) (hρ : IsUniformTubeRadius L T γ ρ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (s₀ : ℝ) {z₀ : ℝ²} (hz₀ : ‖z₀‖ < ρ) :
    ∃ V : Set (ℝ³ × ℝ), IsOpen V ∧ (tubePoint (γ · t₀) (E₁ · t₀) (E₂ · t₀) s₀ z₀, t₀) ∈ V ∧
      ∃ (S : ℝ³ × ℝ → ℝ) (Z : ℝ³ × ℝ → ℝ²),
        ContDiffOn ℝ ∞ S (V ∩ univ ×ˢ Icc 0 T) ∧ ContDiffOn ℝ ∞ Z (V ∩ univ ×ˢ Icc 0 T) ∧
        S (tubePoint (γ · t₀) (E₁ · t₀) (E₂ · t₀) s₀ z₀, t₀) = s₀ ∧
        Z (tubePoint (γ · t₀) (E₁ · t₀) (E₂ · t₀) s₀ z₀, t₀) = z₀ ∧
        ∀ p ∈ V ∩ univ ×ˢ Icc 0 T,
          ‖Z p‖ < ρ ∧ tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) (S p) (Z p) = p.1 := by
  obtain ⟨c', hc', hc⟩ := extendTime hT h.embedded.smooth
  obtain ⟨e₁', he₁', he₁⟩ := extendTime hT he.smooth.1
  obtain ⟨e₂', he₂', he₂⟩ := extendTime hT he.smooth.2
  let X (p : (ℝ × ℝ²) × ℝ) := (tubePoint (c' · p.2) (e₁' · p.2) (e₂' · p.2) p.1.1 p.1.2, p.2)
  have hext (p : (ℝ × ℝ²) × ℝ) (hp : p.2 ∈ Icc 0 T) :
      X p = (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 p.1.2, p.2) := by
    simp [X, tubePoint, hc _ _ hp, he₁ _ _ hp, he₂ _ _ hp]
  have hX : ContDiff ℝ ∞ X := by
    have H (G : ℝ → ℝ → ℝ³) (hG : ContDiff ℝ ∞ (uncurry G)) :
        ContDiff ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ G p.1.1 p.2) :=
      hG.comp (contDiff_fst.fst.prodMk contDiff_snd)
    have H' (i : Fin 2) : ContDiff ℝ ∞ (fun p : (ℝ × ℝ²) × ℝ ↦ p.1.2 i) :=
      ((EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp contDiff_fst.snd)
    exact (((H c' hc').add ((H' 0).smul (H e₁' he₁'))).add
      ((H' 1).smul (H e₂' he₂'))).prodMk contDiff_snd
  let a := ((s₀,z₀),t₀)
  let D := fderiv ℝ X a
  have hD : HasFDerivAt X D a := (hX.differentiable (by simp) a).hasFDerivAt
  have hf := framedSlice h he ht₀
  have hh := tubeFactor_pos hf hL (h.embedded.periodic t₀ ht₀)
    ((isUniformTubeRadius_iff hT.le).1 hρ t₀ ht₀) s₀ hz₀
  let B := tubeLinear (deriv (γ · t₀) s₀ + z₀ 0 • deriv (E₁ · t₀) s₀ +
    z₀ 1 • deriv (E₂ · t₀) s₀) (E₁ s₀ t₀) (E₂ s₀ t₀)
  have hB (w : ℝ × ℝ²) : D (w, 0) = (B w, 0) := by
    have h₁ := hD.comp (s₀,z₀) (hasFDerivAt_prodMk_left (s₀,z₀) t₀)
    have h₂ := (hf.hasFDerivAt_tubePoint s₀ z₀).prodMk
      (hasFDerivAt_const (s₀,z₀) (c := t₀))
    have heq : X ∘ (fun p : ℝ × ℝ² ↦ (p,t₀)) =
        fun p ↦ (tubePoint (γ · t₀) (E₁ · t₀) (E₂ · t₀) p.1 p.2, t₀) :=
      funext fun p ↦ hext (p,t₀) ht₀
    rw [heq] at h₁
    exact congrArg (fun l : (ℝ × ℝ²) →L[ℝ] (ℝ³ × ℝ) ↦ l w) (h₁.fderiv.symm.trans h₂.fderiv)
  have htD (q : (ℝ × ℝ²) × ℝ) : (D q).2 = q.2 :=
    congrArg (fun l : ((ℝ × ℝ²) × ℝ) →L[ℝ] ℝ ↦ l q)
      (hD.snd.fderiv.symm.trans hasFDerivAt_snd.fderiv)
  have hs : Surjective D := by
    intro q
    obtain ⟨w, hw⟩ := tubeLinear_surjective hf s₀ z₀ hh (q.1 - (D (0,q.2)).1)
    refine ⟨(w,0) + (0,q.2), ?_⟩
    rw [map_add, hB]
    exact Prod.ext (by change B w + _ = _; rw [hw]; abel)
      (by change 0 + (D (0,q.2)).2 = _; rw [htD, zero_add])
  have hi : Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
      (by simp [Module.finrank_prod])).2 hs
  let A := (LinearEquiv.ofBijective D.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have hXA : HasFDerivAt X (A : ((ℝ × ℝ²) × ℝ) →L[ℝ] (ℝ³ × ℝ)) a := hD
  let e := (hX.contDiffAt (x := a)).toOpenPartialHomeomorph X hXA (by simp)
  have ha : a ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  -- Shrink the inverse chart to points with invertible derivative inside the normal radius.
  let U := (fderiv ℝ X) ⁻¹' range ((↑) : (((ℝ × ℝ²) × ℝ) ≃L[ℝ] (ℝ³ × ℝ)) → _) ∩
    {q : (ℝ × ℝ²) × ℝ | ‖q.1.2‖ < ρ}
  have hU : IsOpen U := (ContinuousLinearEquiv.isOpen.preimage
    (hX.fderiv_right (m := 0) (by simp)).continuous).inter
    (isOpen_lt continuous_fst.snd.norm continuous_const)
  let V := e.target ∩ e.symm ⁻¹' U
  have ha' : e.symm (X a) = a := e.left_inv ha
  have hVa : X a ∈ V := ⟨e.map_source ha, by
    change e.symm (X a) ∈ U
    rw [ha']
    exact ⟨⟨A,rfl⟩, hz₀⟩⟩
  have hInv : ContDiffOn ℝ ∞ e.symm V := by
    intro p hp
    obtain ⟨A', hA'⟩ := hp.2.1
    have hd' : HasFDerivAt X (A' : ((ℝ × ℝ²) × ℝ) →L[ℝ] (ℝ³ × ℝ)) (e.symm p) := by
      rw [hA']
      exact (hX.differentiable (by simp) _).hasFDerivAt
    exact (e.contDiffAt_symm hp.1 hd' hX.contDiffAt).contDiffWithinAt
  have hx := hext a ht₀
  refine ⟨V, e.isOpen_inter_preimage_symm hU, hx ▸ hVa,
    fun p ↦ (e.symm p).1.1, fun p ↦ (e.symm p).1.2,
    hInv.fst.fst.mono inter_subset_left, hInv.fst.snd.mono inter_subset_left, ?_, ?_, ?_⟩
  · exact congrArg (fun p : (ℝ × ℝ²) × ℝ ↦ p.1.1) (hx ▸ ha')
  · exact congrArg (fun p : (ℝ × ℝ²) × ℝ ↦ p.1.2) (hx ▸ ha')
  · intro p hp
    have hqp : X (e.symm p) = p := e.right_inv hp.1.1
    have htime : (e.symm p).2 = p.2 := congrArg Prod.snd hqp
    refine ⟨hp.1.2.2, ?_⟩
    have hsp := congrArg Prod.fst ((hext (e.symm p) (htime.symm ▸ hp.2.2)).symm.trans hqp)
    simpa only [htime] using hsp

private theorem time_slice_deriv {G : ℝ → ℝ → ℝ³}
    (hG : ContDiffOn ℝ ∞ (uncurry G) (univ ×ˢ Icc 0 T)) (s : ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (G s) (derivWithin (G s) (Icc 0 T) t) (Icc 0 T) t := by
  have H : ContDiffOn ℝ ∞ (G s) (Icc 0 T) :=
    hG.comp (contDiff_prodMk_right s).contDiffOn fun _ hu ↦ ⟨mem_univ _, hu⟩
  exact (H.differentiableOn (by simp) t ht).hasDerivWithinAt

/-- The time derivative at a fixed point of space, in tube coordinates. -/
theorem derivWithin_tube (h : IsConstantSpeedFamily L T γ) (hT : 0 < T)
    (he : IsOrientedNormalFrame L T γ E₁ E₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) {s : ℝ} {z : ℝ²}
    (hh : 0 < tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) s z)
    {f : ℝ³ → ℝ → F} {g : ℝ → ℝ² → ℝ → F}
    (hf : DifferentiableWithinAt ℝ (uncurry f) (univ ×ˢ Icc 0 T)
      (tubePoint (γ · t) (E₁ · t) (E₂ · t) s z, t))
    (hg : ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 T] ((s, z), t),
      f (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 p.1.2) p.2 = g p.1.1 p.1.2 p.2) :
    let γt := derivWithin (γ s) (Icc 0 T) t
    let 𝔠 := ⟪derivWithin (E₁ s) (Icc 0 T) t, E₂ s t⟫_ℝ
    let τ := (speed γ t)⁻¹ • deriv (γ · t) s
    derivWithin (f (tubePoint (γ · t) (E₁ · t) (E₂ · t) s z)) (Icc 0 T) t =
      derivWithin (g s z) (Icc 0 T) t - 𝔠 • angularDeriv (g s · t) z
        - fderiv ℝ (g s · t) z !₂[⟪γt, E₁ s t⟫_ℝ, ⟪γt, E₂ s t⟫_ℝ]
        - ((speed γ t * tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) s z)⁻¹ *
            ⟪γt + z 0 • derivWithin (E₁ s) (Icc 0 T) t + z 1 • derivWithin (E₂ s) (Icc 0 T) t, τ⟫_ℝ) •
          horizontalDeriv (E₁ · t) (E₂ · t) (fun s z ↦ g s z t) s z := by
  intro γt a τ
  let I := Icc 0 T
  let X (u : ℝ) := tubePoint (γ · u) (E₁ · u) (E₂ · u) s z
  let x := X t
  let u₁ := derivWithin (E₁ s) I t
  let u₂ := derivWithin (E₂ s) I t
  let v := γt + z 0 • u₁ + z 1 • u₂
  let D := fderivWithin ℝ (uncurry f) (univ ×ˢ I) (x,t)
  have hD : HasFDerivWithinAt (uncurry f) D (univ ×ˢ I) (x,t) := hf.hasFDerivWithinAt
  have hI : UniqueDiffWithinAt ℝ I t := uniqueDiffOn_Icc hT _ ht
  have h₁ := time_slice_deriv he.smooth.1 s ht
  have h₂ := time_slice_deriv he.smooth.2 s ht
  have hX : HasDerivWithinAt X v I t :=
    (((time_slice_deriv h.embedded.smooth s ht).add (h₁.const_smul (z 0))).add (h₂.const_smul (z 1)))
  have htD : derivWithin (f x) I t = D (0,1) :=
    (hD.comp_hasDerivWithinAt t ((hasDerivAt_const t x).hasDerivWithinAt.prodMk
      (hasDerivAt_id t).hasDerivWithinAt) (fun _ hu ↦ ⟨mem_univ _, hu⟩)).derivWithin hI
  have htemp : Tendsto (fun u : ℝ ↦ ((s,z),u)) (𝓝[I] t) (𝓝[univ ×ˢ I] ((s,z),t)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (fun _ hu ↦ ⟨mem_univ _, hu⟩)
  have hmove : derivWithin (g s z) I t = D (v,1) := by
    have hG := hD.comp_hasDerivWithinAt_of_eq t (hX.prodMk (hasDerivAt_id t).hasDerivWithinAt)
      (fun _ hu ↦ ⟨mem_univ _, hu⟩) rfl
    have hEq : (fun u ↦ f (X u) u) =ᶠ[𝓝[I] t] g s z := htemp.eventually hg
    exact (hG.congr_of_eventuallyEq_of_mem hEq.symm ht).derivWithin hI
  have hspace : HasFDerivAt (f · t) (D.comp (ContinuousLinearMap.inl ℝ ℝ³ ℝ)) x :=
    hD.comp_hasFDerivAt_of_eq x (hasFDerivAt_prodMk_left x t)
      (.of_forall fun y ↦ show (y,t) ∈ (univ : Set ℝ³) ×ˢ I from ⟨mem_univ _, ht⟩) rfl
  have hfixed : Tendsto (fun q : ℝ × ℝ² ↦ (q,t)) (𝓝 (s,z)) (𝓝[univ ×ˢ I] ((s,z),t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt,
      .of_forall fun _ ↦ ⟨mem_univ _, ht⟩⟩
  have hg' : ∀ᶠ p in 𝓝 (s,z),
      (f · t) (tubePoint (γ · t) (E₁ · t) (E₂ · t) p.1 p.2) = g p.1 p.2 t := hfixed.eventually hg
  have hgrad := fderiv_tube (framedSlice h he ht) hh (g := fun u w ↦ g u w t) hspace.differentiableAt hg' v
  rw [hspace.fderiv] at hgrad
  -- Differentiating orthonormality within the slab identifies the normal rotation.
  have hInner {b c : ℝ → ℝ³} {b' c' : ℝ³} (hb : HasDerivWithinAt b b' I t)
      (hc : HasDerivWithinAt c c' I t) {k : ℝ} (hk : EqOn (fun u ↦ ⟪b u, c u⟫_ℝ) (fun _ ↦ k) I) :
      ⟪b', c t⟫_ℝ + ⟪b t, c'⟫_ℝ = 0 := by
    have hd := (hb.inner ℝ hc).derivWithin hI
    rw [derivWithin_congr hk (hk ht)] at hd
    simp at hd
    linarith
  have hn₁ := hInner h₁ h₁ (k := 1) (fun u hu ↦ by
    change ⟪E₁ s u, E₁ s u⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, show ‖E₁ s u‖ = 1 from (he.orthonormal u hu s).norm_eq_one 0, one_pow])
  have hn₂ := hInner h₂ h₂ (k := 1) (fun u hu ↦ by
    change ⟪E₂ s u, E₂ s u⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, show ‖E₂ s u‖ = 1 from (he.orthonormal u hu s).norm_eq_one 1, one_pow])
  have hn₁₂ := hInner h₁ h₂ (k := 0)
    (fun u hu ↦ (he.orthonormal u hu s).inner_eq_zero (i := 0) (j := 1) (by decide))
  have hz₁ : ⟪u₁, E₁ s t⟫_ℝ = 0 := by
    change ⟪u₁, E₁ s t⟫_ℝ + ⟪E₁ s t, u₁⟫_ℝ = 0 at hn₁
    rw [real_inner_comm u₁ (E₁ s t)] at hn₁
    linarith
  have hz₂ : ⟪u₂, E₂ s t⟫_ℝ = 0 := by
    change ⟪u₂, E₂ s t⟫_ℝ + ⟪E₂ s t, u₂⟫_ℝ = 0 at hn₂
    rw [real_inner_comm u₂ (E₂ s t)] at hn₂
    linarith
  have hz₁₂ : ⟪u₂, E₁ s t⟫_ℝ = -a := by
    change a + ⟪E₁ s t, u₂⟫_ℝ = 0 at hn₁₂
    rw [real_inner_comm u₂ (E₁ s t)] at hn₁₂
    linarith
  have hN : (!₂[⟪v, E₁ s t⟫_ℝ, ⟪v, E₂ s t⟫_ℝ] : ℝ²) =
      a • J z + !₂[⟪γt, E₁ s t⟫_ℝ, ⟪γt, E₂ s t⟫_ℝ] := by
    have ha : ⟪u₁, E₂ s t⟫_ℝ = a := rfl
    ext i
    fin_cases i <;> simp [v, J, inner_add_left, real_inner_smul_left, hz₁, hz₂, hz₁₂, ha] <;> ring
  change D (v,0) = _ + fderiv ℝ (g s · t) z (!₂[⟪v, E₁ s t⟫_ℝ, ⟪v, E₂ s t⟫_ℝ]) at hgrad
  rw [hN, map_add, map_smul] at hgrad
  rw [htD, hmove]
  change D (0,1) = D (v,1) - _ - _ - _
  have hv : D (v,1) = D (v,0) + D (0,1) := by
    rw [← map_add]
    exact congrArg D (Prod.ext (by simp) (by simp))
  rw [hv, hgrad]
  change _ = _ - a • fderiv ℝ (g s · t) z (J z) - _ - _
  abel

end GPFilament

end
