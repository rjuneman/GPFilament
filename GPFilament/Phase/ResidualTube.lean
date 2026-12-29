/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Phase.Projection
public import GPFilament.Phase.SolidAngle
public import GPFilament.Geometry.Coordinates
public import GPFilament.Basic.Equation

@[expose] public noncomputable section

open MeasureTheory Set Function Filter InnerProductSpace
open scoped ContDiff InnerProductSpace Topology Laplacian Matrix

namespace GPFilament

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem residual_framedSlice {L T : ℝ} {γ E₁ E₂ : ℝ → ℝ → ℝ³}
    (h : IsConstantSpeedFamily L T γ) (he : IsOrientedNormalFrame L T γ E₁ E₂)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsFramedCurve (speed γ t) (γ · t) (E₁ · t) (E₂ · t) :=
  ⟨norm_pos_iff.mpr (h.embedded.deriv_ne_zero t ht 0), contDiff_slice h.embedded.smooth ht,
    contDiff_slice he.smooth.1 ht, contDiff_slice he.smooth.2 ht, h.norm_deriv t ht,
    he.orthonormal t ht, fun s ↦ by rw [he.cross_eq t ht s, h.norm_deriv t ht s]⟩

private theorem residual_laplacian_scale (a : ℝ) (f : ℝ² → ℂ) (z : ℝ²) :
    Δ (fun z ↦ f (a • z)) z = a ^ 2 • Δ f (a • z) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Finset.smul_sum]
  congr 1
  funext j
  simp only [iteratedFDeriv_two_apply]
  have H : fderiv ℝ (fun z ↦ f (a • z)) = a • (fun z ↦ fderiv ℝ f (a • z)) :=
    funext (fun z ↦ fderiv_comp_smul a)
  rw [H, fderiv_const_smul_field]
  simp only [Pi.smul_apply, fderiv_comp_smul]
  simp [smul_smul, pow_two]

private theorem residual_angular_scale (a : ℝ) (f : ℝ² → ℂ) (z : ℝ²) :
    angularDeriv (fun z ↦ f (a • z)) z = angularDeriv f (a • z) := by
  unfold angularDeriv
  rw [fderiv_comp_smul, smul_apply, ← map_smul]
  congr 1
  ext j
  fin_cases j <;> simp [mul_neg]

theorem residual_horizontal_scale (a : ℝ) (e₁ e₂ : ℝ → ℝ³) (f : ℝ → ℝ² → ℂ)
    (s : ℝ) (z : ℝ²) :
    horizontalDeriv e₁ e₂ (fun s z ↦ f s (a • z)) s z = horizontalDeriv e₁ e₂ f s (a • z) := by
  unfold horizontalDeriv
  rw [residual_angular_scale]

/-- The residual in the tube, for a function `g` of the parameter `s`, the inner variable `y = z / ε` and the time. -/
def tubeResidual (ε T : ℝ) (γ E₁ E₂ : ℝ → ℝ → ℝ³) (g : ℝ → ℝ² → ℝ → ℂ) (s : ℝ) (y : ℝ²) (t : ℝ) : ℂ :=
  let lam := speed γ t
  let h := fun σ y ↦ lam * tubeFactor lam (γ · t) (E₁ · t) (E₂ · t) σ (ε • y)
  let D := fun f : ℝ → ℝ² → ℂ ↦ horizontalDeriv (E₁ · t) (E₂ · t) f
  let X := derivWithin (γ s) (Icc 0 T) t
  let b := (h s y)⁻¹ * ⟪X + (ε * y 0) • derivWithin (E₁ s) (Icc 0 T) t + (ε * y 1) • derivWithin (E₂ s) (Icc 0 T) t, lam⁻¹ • deriv (γ · t) s⟫_ℝ
  (ε ^ 2 * |Real.log ε|) • (Complex.I * (derivWithin (g s y) (Icc 0 T) t - ⟪derivWithin (E₁ s) (Icc 0 T) t, E₂ s t⟫_ℝ • angularDeriv (g s · t) y
      - ε⁻¹ • fderiv ℝ (g s · t) y (normalComponents (E₁ · t) (E₂ · t) s X) - b • D (fun σ y ↦ g σ y t) s y))
    + (Δ (g s · t)) y - (ε * lam * (h s y)⁻¹) • fderiv ℝ (g s · t) y (normalCurvature lam (γ · t) (E₁ · t) (E₂ · t) s)
    + (ε ^ 2 * (h s y)⁻¹) • D (fun σ y ↦ (h σ y)⁻¹ • D (fun σ y ↦ g σ y t) σ y) s y + (1 - ‖g s y t‖ ^ 2) • g s y t

/-- The residual of a function on space, computed in the tube at the scale `ε`. The point may lie on the axis. -/
theorem gpResidual_tube {L T ε : ℝ} (_hL : 0 < L) (hT : 0 < T) (hε : 0 < ε) {γ E₁ E₂ : ℝ → ℝ → ℝ³} (h : IsConstantSpeedFamily L T γ)
    (he : IsOrientedNormalFrame L T γ E₁ E₂) {t : ℝ} (ht : t ∈ Icc 0 T) {s : ℝ} {y : ℝ²}
    (hh : 0 < tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) s (ε • y)) {u : ℝ³ → ℝ → ℂ} {g : ℝ → ℝ² → ℝ → ℂ}
    (hux : ContDiffAt ℝ 2 (u · t) (tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y)))
    (hut : DifferentiableWithinAt ℝ (uncurry u) (univ ×ˢ Icc 0 T) (tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y), t))
    (hu : ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 T] ((s, y), t), u (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 (ε • p.1.2)) p.2 = g p.1.1 p.1.2 p.2) :
    gpResidual ε T u (tubePoint (γ · t) (E₁ · t) (E₂ · t) s (ε • y)) t = tubeResidual ε T γ E₁ E₂ g s y t := by
  let a := ε⁻¹
  let z := ε • y
  let G (s : ℝ) (z : ℝ²) (t : ℝ) := g s (a • z) t
  have haz : a • z = y := by simp [a, z, smul_smul, hε.ne']
  have hmap : Tendsto (fun p : (ℝ × ℝ²) × ℝ ↦ ((p.1.1, a • p.1.2), p.2))
      (𝓝[univ ×ˢ Icc 0 T] ((s, z), t)) (𝓝[univ ×ˢ Icc 0 T] ((s, y), t)) := by
    have hc : Continuous (fun p : (ℝ × ℝ²) × ℝ ↦ ((p.1.1, a • p.1.2), p.2)) := by fun_prop
    have H := hc.continuousWithinAt (s := univ ×ˢ Icc 0 T) (x := ((s,z),t))
    simpa only [haz] using H.tendsto_nhdsWithin (t := univ ×ˢ Icc 0 T)
      (fun p hp ↦ ⟨mem_univ _, hp.2⟩)
  have hg : ∀ᶠ p : (ℝ × ℝ²) × ℝ in 𝓝[univ ×ˢ Icc 0 T] ((s, z), t),
      u (tubePoint (γ · p.2) (E₁ · p.2) (E₂ · p.2) p.1.1 p.1.2) p.2 = G p.1.1 p.1.2 p.2 := by
    filter_upwards [hmap.eventually hu] with p hp
    simpa [G, a, smul_smul, hε.ne'] using hp
  have hs : Tendsto (fun p : ℝ × ℝ² ↦ (p,t)) (𝓝 (s,z))
      (𝓝[univ ×ˢ Icc 0 T] ((s,z),t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt,
      Eventually.of_forall (fun _ ↦ ⟨mem_univ _, ht⟩)⟩
  have hgs := hs.eventually hg
  have hl := laplacian_tube (residual_framedSlice h he ht) hh hux (g := fun σ z ↦ G σ z t) hgs
  have hd := derivWithin_tube h hT he ht hh hut hg
  let H (s : ℝ) (y : ℝ²) := speed γ t * tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) s (ε • y)
  let D : (ℝ → ℝ² → ℂ) → ℝ → ℝ² → ℂ := horizontalDeriv (E₁ · t) (E₂ · t)
  have hD : D (fun σ z ↦
      (speed γ t * tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) σ z)⁻¹ •
        D (fun σ z ↦ G σ z t) σ z) s z =
      D (fun σ y ↦ (H σ y)⁻¹ • D (fun σ y ↦ g σ y t) σ y) s y := by
    have heq : (fun σ z ↦
      (speed γ t * tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) σ z)⁻¹ •
        D (fun σ z ↦ G σ z t) σ z) =
      fun σ z ↦ (H σ (a • z))⁻¹ • D (fun σ y ↦ g σ y t) σ (a • z) := by
      funext σ ζ
      dsimp [G, D, H]
      rw [residual_horizontal_scale a (E₁ · t) (E₂ · t) (fun σ y ↦ g σ y t) σ ζ]
      simp [a, smul_smul, hε.ne']
    rw [heq]
    change horizontalDeriv _ _ (fun σ z ↦ (H σ (a • z))⁻¹ • D (fun σ y ↦ g σ y t) σ (a • z)) s z = _
    rw [residual_horizontal_scale a (E₁ · t) (E₂ · t) (fun σ y ↦ (H σ y)⁻¹ • D (fun σ y ↦ g σ y t) σ y) s z, haz]
  have htube : u (tubePoint (γ · t) (E₁ · t) (E₂ · t) s z) t = g s y t := by
    have H := hgs.self_of_nhds
    simpa only [G, haz] using H
  have hLs := residual_laplacian_scale a (g s · t) z
  have hAs := residual_angular_scale a (g s · t) z
  have hHs := residual_horizontal_scale a (E₁ · t) (E₂ · t) (fun σ y ↦ g σ y t) s z
  have hFs := fderiv_comp_smul (f := (g s · t)) (x := z) a
  change Δ (fun y ↦ G s y t) z = _ at hLs
  change angularDeriv (fun y ↦ G s y t) z = _ at hAs
  change horizontalDeriv _ _ (fun σ y ↦ G σ y t) s z = _ at hHs
  change fderiv ℝ (fun y ↦ G s y t) z = _ at hFs
  rw [haz] at hLs hAs hHs hFs
  change _ = _ at hl hd
  rw [hLs, hFs] at hl
  change _ = _ - _ - _ -
    _ • horizontalDeriv (E₁ · t) (E₂ · t) (fun σ y ↦ G σ y t) s z at hd
  rw [hAs, hFs, hHs] at hd
  change _ = _ - _ + _ • D (fun σ z ↦ _ • D (fun σ z ↦ G σ z t) σ z) s z at hl
  rw [hD] at hl
  unfold gpResidual tubeResidual
  change _ + ε ^ 2 • (Δ (u · t)) (tubePoint (γ · t) (E₁ · t) (E₂ · t) s z) + _ = _
  rw [hl, hd, htube]
  simp only [G, haz, z, PiLp.smul_apply, smul_eq_mul, normalComponents, a,
    smul_apply, smul_sub, smul_add, smul_smul]
  have hsp := (residual_framedSlice h he ht).pos.ne'
  have h1 : ε ^ 2 * ε⁻¹ ^ 2 = 1 := by field_simp
  have h2 : ε ^ 2 * ((tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) s (ε • y))⁻¹ * ε⁻¹) =
      ε * speed γ t *
        (speed γ t * tubeFactor (speed γ t) (γ · t) (E₁ · t) (E₂ · t) s (ε • y))⁻¹ := by
    field_simp [hε.ne', hsp, hh.ne']
  rw [h1, one_smul, h2]
  change _ = _
  abel

end GPFilament
