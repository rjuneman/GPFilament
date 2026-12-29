/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundLogSlope
import GPFilament.Approximation.ModulationTime
import GPFilament.Linear.PhaseFormJets
import GPFilament.Phase.ResidualRadial

/-! # Exact phase and modulus slopes in the background frame -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem normal_slopes {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t)
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) (u : ℝ²) :
    let x := B.point t s y
    let a := B.normalVector t u s
    let Qμ := fderiv ℝ (fun z ↦ μ s z t) y u
    let QΘ := fderiv ℝ (fun z ↦ B.Θ s z t) y u
    modulusSlope (B.V · t) x a = logDeriv w ‖y‖ * (⟪y,u⟫_ℝ / ‖y‖) + Qμ.re ∧
      phaseSlope (B.V · t) x a = ⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖ ^ 2 + QΘ + Qμ.im := by
  intro x a Qμ QΘ
  have ht := h.scales.2.2.2
  have hV := ModulationTime.space_slice h.fieldSmooth ht
  have hY : y ≠ 0 := norm_pos_iff.mp
    ((div_pos (zero_lt_one.trans_le h.scales.2.1) (by norm_num)).trans hr)
  have he := chart_log_deriv (s := s) hw h hr hy 0 u
  have hComp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Q → E} (hf : DifferentiableAt ℝ f (s,y)) :
      fderiv ℝ f (s,y) (0,u) = fderiv ℝ (fun z ↦ f (s,z)) y u := by
    have H := hf.hasFDerivAt.comp y ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id y))
    change HasFDerivAt (fun z ↦ f (s,z)) _ y at H
    rw [H.fderiv]
    rfl
  have hΘ := ((tube_space_smooth ht h.tubeSmooth.1).contDiffAt
    ((isOpen_univ.prod isOpen_ball).mem_nhds
      (show (s,y) ∈ univ ×ˢ ball 0 _ from ⟨mem_univ _,mem_ball_zero_iff.mpr hy⟩))).differentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hm : IsOpen {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hμ := ((tube_space_smooth ht h.tubeSmooth.2.2).contDiffAt
    ((isOpen_univ.prod hm).mem_nhds
      (show (s,y) ∈ univ ×ˢ {z : ℝ² | _} from ⟨mem_univ _,hr,hy⟩))).differentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hChart : DifferentiableAt ℝ (fun p : Q ↦ B.V (B.point t p.1 p.2) t) (s,y) :=
    (hV.comp (Exterior.tubePoint_smooth (h.tubes t ht).framed)).differentiable (by simp) (s,y)
  rw [hComp hChart,hComp hΘ,hComp hμ, ← deriv_normal h.toIsMovingTube ht
    (hV.differentiable (by simp) x), vortex_log_deriv hw hY] at he
  constructor
  · rw [modulusSlope, ← PhaseForm.real_div,he]
    simp [Qμ]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_im]
  · rw [phaseSlope, ← PhaseForm.imag_div,he]
    simp [QΘ,Qμ]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

theorem axial_log {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t)
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    deriv (fun s ↦ B.V (B.point t s y) t) s / B.V (B.point t s y) t =
      Complex.I * Complex.ofReal (deriv (fun s ↦ B.Θ s y t) s) + deriv (fun s ↦ μ s y t) s := by
  have ht := h.scales.2.2.2
  have hV := ModulationTime.space_slice h.fieldSmooth ht
  have hComp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : Q → E} (hf : DifferentiableAt ℝ f (s,y)) :
      fderiv ℝ f (s,y) (1,0) = deriv (fun u ↦ f (u,y)) s := by
    have H := hf.hasFDerivAt.comp s ((hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _))
    change HasFDerivAt (fun u ↦ f (u,y)) _ s at H
    rw [deriv,H.fderiv]
    rfl
  have hΘ := ((tube_space_smooth ht h.tubeSmooth.1).contDiffAt
    ((isOpen_univ.prod isOpen_ball).mem_nhds
      (show (s,y) ∈ univ ×ˢ ball 0 _ from ⟨mem_univ _,mem_ball_zero_iff.mpr hy⟩))).differentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hm : IsOpen {z : ℝ² | B.r₁/2 < ‖z‖ ∧ ‖z‖ < 8*B.d/B.ε} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hμ := ((tube_space_smooth ht h.tubeSmooth.2.2).contDiffAt
    ((isOpen_univ.prod hm).mem_nhds
      (show (s,y) ∈ univ ×ˢ {z : ℝ² | _} from ⟨mem_univ _,hr,hy⟩))).differentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hChart : DifferentiableAt ℝ (fun p : Q ↦ B.V (B.point t p.1 p.2) t) (s,y) :=
    (hV.comp (Exterior.tubePoint_smooth (h.tubes t ht).framed)).differentiable (by simp) (s,y)
  simpa only [hComp hChart,hComp hΘ,hComp hμ,map_zero,zero_div,zero_add] using
    chart_log_deriv (s := s) hw h hr hy 1 0

theorem tangent_slopes {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t)
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    let x := B.point t s y
    let J := Exterior.quarterTurn y
    let H := tangentScale B t s y
    let A := frameConnection (B.e₁ · t) (B.e₂ · t) s
    let μs := deriv (fun z ↦ μ z y t) s
    let μJ := fderiv ℝ (fun z ↦ μ s z t) y J
    let Θs := deriv (fun z ↦ B.Θ z y t) s
    let ΘJ := fderiv ℝ (fun z ↦ B.Θ s z t) y J
    modulusSlope (B.V · t) x (B.tangent t s) = H⁻¹ * (μs.re - A * μJ.re) ∧
      phaseSlope (B.V · t) x (B.tangent t s) = H⁻¹ * (Θs + μs.im - A * (1 + ΘJ + μJ.im)) := by
  intro x J H A μs μJ Θs ΘJ
  have ht := h.scales.2.2.2
  have hV := ModulationTime.space_slice h.fieldSmooth ht
  have hScale := (tangentScale_bounds (s := s) h hy.le).1
  have hLog := deriv_tangent h.toIsMovingTube ht hScale (hV.differentiable (by simp) x)
  have hNormal := deriv_normal h.toIsMovingTube ht (hV.differentiable (by simp) x) J
  have hN := normal_slopes (s := s) hw h hr hy J
  have hj : ⟪y,J⟫_ℝ = 0 := residual_inner_rot y
  have hJ : ⟪J,J⟫_ℝ / ‖y‖ ^ 2 = 1 := by
    rw [real_inner_self_eq_norm_sq,show ‖J‖ = ‖y‖ from Exterior.norm_quarterTurn y,
      div_self (pow_ne_zero _ ((div_pos (zero_lt_one.trans_le h.scales.2.1)
        (by norm_num)).trans hr).ne')]
  have hA := axial_log (s := s) hw h hr hy
  have hT : fderiv ℝ (B.V · t) x (B.tangent t s) / B.V x t =
      (H⁻¹ : ℝ) • (deriv (fun z ↦ B.V (B.point t z y) t) s / B.V x t -
        A • (fderiv ℝ (B.V · t) x (B.normalVector t J s) / B.V x t)) := by
    rw [hLog,hNormal]
    simp only [Complex.real_smul,mul_div_assoc,sub_div,H,A,J]
  have hNR : (fderiv ℝ (B.V · t) x (B.normalVector t J s) / B.V x t).re = μJ.re := by
    rw [PhaseForm.real_div]
    change modulusSlope (B.V · t) x (B.normalVector t J s) = _
    simpa only [hj,zero_div,mul_zero,zero_add] using hN.1
  have hNI : (fderiv ℝ (B.V · t) x (B.normalVector t J s) / B.V x t).im =
      1 + ΘJ + μJ.im := by
    rw [PhaseForm.imag_div]
    change phaseSlope (B.V · t) x (B.normalVector t J s) = _
    simpa only [show Exterior.quarterTurn y = J from rfl,hJ] using hN.2
  constructor
  · rw [modulusSlope,← PhaseForm.real_div,hT]
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,
      zero_mul,sub_zero]
    rw [hNR,hA]
    simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,
      zero_mul,mul_zero,sub_zero,zero_add,μs]
  · rw [phaseSlope,← PhaseForm.imag_div,hT]
    simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,
      zero_mul,add_zero]
    rw [hNI,hA]
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      zero_mul,one_mul,zero_add,Θs,μs]

end GPFilament.LiftBackground
