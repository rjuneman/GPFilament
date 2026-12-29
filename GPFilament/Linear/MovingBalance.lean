/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.MovingTime
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The rate after removing the transport flux -/

@[expose] public noncomputable section

open MeasureTheory Set Function InnerProductSpace
open scoped ContDiff

namespace GPFilament.Moving

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)

set_option maxHeartbeats 1500000 in
/-- The Eulerian derivative differs from the rate along the motion by a divergence. -/
theorem rate_balance {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev T h) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ³) :
    eulerianRate c T V Y θ h x t = rateDensity c T V Y θ t (h · t) x +
      2 * movingDensity c (V · t) (Y · t) (θ · t) (h · t) (movingDeriv T Y θ h · t) x -
      ∑ i, dx i (fun x ↦ Y x t i * movingDensity c (V · t) (Y · t) (θ · t) (h · t) (h · t) x) x := by
  let z := (h · t)
  let b := movingDensity c (V · t) (Y · t) (θ · t) z z
  let u := (movingDeriv T Y θ h · t)
  have hY := smooth_velocity H ht
  have hθ := smooth_phase H ht
  have hz : ContDiff ℝ ∞ z := smooth_at_time hh.1 ht
  have hV := (smooth_at_time H.field.1 ht).differentiable (by simp)
  have hYd := hY.differentiable (by simp)
  have hb : Differentiable ℝ b := by
    change Differentiable ℝ (fun x ↦ movingDensity c (V · t) (Y · t) (θ · t) z z x)
    simp_rw [density_eq_diagonal,diagonal,real_inner_complex]
    have hz' := hz.differentiable (by simp)
    have hg (j : Fin 3) := (smooth_dx hz j).differentiable (by simp)
    have hθ' := hθ.differentiable (by simp)
    have hYj (j : Fin 3) : Differentiable ℝ (fun x ↦ Y x t j) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiable.comp hYd
    fun_prop (disch := assumption)
  have hU : u = fun x ↦ dt T h x t + transport (Y · t) (θ · t) z x := rfl
  have hdt : ContDiff ℝ ∞ (dt T h · t) := by
    rw [← funext (time_eq hT hh.1 ht)]
    exact smooth_at_time (time_sobolev hT hh).1 ht
  have hX := (transport_firstOrder hT H ht (slab_smooth_slice hT hh ht)).smooth.differentiable (by simp)
  have hdu (i : Fin 3) : dx i u x = dx i (dt T h · t) x + dx i (transport (Y · t) (θ · t) z) x := by
    rw [hU,dx_add (hdt.differentiable (by simp)) hX]
  have hdu' (i : Fin 3) : fderiv ℝ u x (e i) =
      dx i (dt T h · t) x + dx i (transport (Y · t) (θ · t) z) x := hdu i
  have hdflux (i : Fin 3) : dx i (fun x ↦ Y x t i * b x) x =
      Y x t i * dx i b x + dx i (fun x ↦ Y x t i) x * b x :=
    dx_mul ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiable.comp hYd) hb i x
  have hdb (i : Fin 3) : dx i b x = _ :=
    dx_diagonal (c := c) hV hYd (hθ.differentiable (by simp)) hz i x
  have hYa (i j : Fin 3) := dx_coord hYd i j x
  have hAV : fderiv ℝ (V · t) x (Y x t) = ∑ i, Y x t i • dx i (V · t) x := along_eq_sum _ _
  have hAh : fderiv ℝ z x (Y x t) = ∑ i, Y x t i • dx i z x := along_eq_sum _ _
  have hAu : fderiv ℝ u x (Y x t) = ∑ i, Y x t i • dx i u x := along_eq_sum _ _
  have hAY : fderiv ℝ z x (dt T Y x t) = ∑ i, dt T Y x t i • dx i z x := along_eq_sum _ _
  have h01 := dx_comm hz 1 0 x
  have h02 := dx_comm hz 2 0 x
  have h12 := dx_comm hz 2 1 x
  change eulerianRate c T V Y θ h x t = rateDensity c T V Y θ t z x +
    2 * movingDensity c (V · t) (Y · t) (θ · t) z u x - ∑ i, dx i (fun x ↦ Y x t i * b x) x
  simp only [hdflux,hdb,eulerianRate,rateDensity,movingDensity,backgroundDefect,← hYa,hAV,hAh,hAu,hAY]
  simp only [hdu,hdu']
  simp only [dx_transport hY hθ hz]
  simp only [dx_weight hY hθ]
  simp only [hU,transport_eq_sum,transportWeight]
  simp only [div_eq_sum hYd,show b x = diagonal c (V x t) (z x) (Y x t) (θ x t) (fun i ↦ dx i z x) from
    density_eq_diagonal c (V · t) (Y · t) (θ · t) z x]
  simp only [diagonal,diagonalRate,Fin.sum_univ_three,h01,h02,h12,← real_inner_self_eq_norm_sq]
  simp only [real_inner_complex,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.smul_re,Complex.smul_im,dx,z]
  ring

theorem density_flux_integral {c T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    {Y : ℝ³ → ℝ → ℝ³} {θ : ℝ³ → ℝ → ℝ} (H : IsMovingData T V Y θ)
    {h : ℝ³ → ℝ → ℂ} (hh : IsSlabSobolev T h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let b := movingDensity c (V · t) (Y · t) (θ · t) (h · t) (h · t)
    let q := fun x ↦ ∑ i, dx i (fun x ↦ Y x t i * b x) x
    Integrable q ∧ (∫ x, q x) = 0 := by
  intro b q
  have hs := firstOrder (slab_smooth_slice hT hh ht)
  have hy := bounded_velocity H ht
  have hbi := density_integrable (c := c) (bounded_slice H.field ht) hy (bounded_phase H ht)
    hs.value hs.value hs.gradient hs.gradient
  have hdb (i : Fin 3) := (density_dx_envelope (c := c) hT H hh i).integrable ht
  have hYd := (smooth_velocity H ht).differentiable (by simp)
  have hYj (i : Fin 3) : Differentiable ℝ (fun x ↦ Y x t i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiable.comp hYd
  have hb : Differentiable ℝ b := by
    change Differentiable ℝ (fun x ↦ movingDensity c (V · t) (Y · t) (θ · t) (h · t) (h · t) x)
    simp_rw [density_eq_diagonal,diagonal,real_inner_complex]
    have hV := (smooth_at_time H.field.1 ht).differentiable (by simp)
    have hθ := (smooth_phase H ht).differentiable (by simp)
    have hh₀ := hs.smooth.differentiable (by simp)
    have hd (i : Fin 3) := (smooth_dx hs.smooth i).differentiable (by simp)
    fun_prop (disch := assumption)
  have hi (i : Fin 3) : Integrable (dx i (fun x ↦ Y x t i * b x)) := by
    rw [funext (dx_mul (hYj i) hb i)]
    exact ((hy i).mulL1 (hdb i)).add ((bounded_dx_velocity hT H ht i i).mulL1 hbi)
  have hzero (i : Fin 3) : ∫ x, dx i (fun x ↦ Y x t i * b x) x = 0 :=
    integral_partial_zero ((hYj i).mul hb) i ((hy i).mulL1 hbi) (hi i)
  exact ⟨integrable_finsetSum _ (fun i _ ↦ hi i), by
    dsimp [q]
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    simp [hzero]⟩

end GPFilament.Moving
