/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundDirections
import GPFilament.Phase.ResidualRadial

/-! # The angular and radial contributions to the background slopes -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem vortex_log_deriv {w : ℝ → ℝ} (hw : IsVortexProfile w) {y : ℝ²} (hy : y ≠ 0)
    (u : ℝ²) :
    fderiv ℝ (GLSolvability.vortex w) y u / GLSolvability.vortex w y =
      (logDeriv w ‖y‖ * (⟪y,u⟫_ℝ / ‖y‖) : ℝ) +
        Complex.I * (⟪Exterior.quarterTurn y,u⟫_ℝ / ‖y‖ ^ 2 : ℝ) := by
  rw [← vortex_eq,residual_vortex_fderiv hw hy,residualAmplitude_fderiv hw hy u,
    residual_vortex_value w hy,residualAmplitude,logDeriv]
  rw [mul_div_mul_right _ _ (residual_unit_ne hy)]
  have hw₀ := hw.pos (norm_pos_iff.mpr hy)
  have he : (w ‖y‖ : ℂ) ≠ 0 := by exact_mod_cast hw₀.ne'
  simp only [Pi.div_apply,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  change _ = _ + Complex.I * (↑⟪rotPlane y,u⟫_ℝ / (↑‖y‖ : ℂ) ^ 2)
  have hn : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hy).ne'
  field_simp

def backgroundExponent (B : FilamentData) (μ : ℝ → ℝ² → ℝ → ℂ) (t : ℝ) (p : Q) : ℂ :=
  Complex.I * B.Θ p.1 p.2 t + μ p.1 p.2 t

theorem norm_field_at {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    ‖B.V (B.point t s y) t‖ = w ‖y‖ * Real.exp (μ s y t).re := by
  obtain ⟨hV,hv,_⟩ := h.tubeField t h.scales.2.2.2 s y (mem_ball_zero_iff.mpr hy)
  rw [hV,hv hr,norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,← vortex_eq,hw.norm_vortex]
  simp

theorem chart_log_deriv {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t s : ℝ} {y : ℝ²}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t)
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) (a : ℝ) (u : ℝ²) :
    fderiv ℝ (fun p : Q ↦ B.V (B.point t p.1 p.2) t) (s,y) (a,u) / B.V (B.point t s y) t =
      fderiv ℝ (GLSolvability.vortex w) y u / GLSolvability.vortex w y +
      Complex.I * (fderiv ℝ (fun p : Q ↦ B.Θ p.1 p.2 t) (s,y) (a,u) : ℂ) +
      fderiv ℝ (fun p : Q ↦ μ p.1 p.2 t) (s,y) (a,u) := by
  let U := (univ : Set ℝ) ×ˢ {z : ℝ² | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε}
  let p : Q := (s,y)
  let W (p : Q) := GLSolvability.vortex w p.2
  let F (p : Q) := B.V (B.point t p.1 p.2) t
  let Θ (p : Q) := B.Θ p.1 p.2 t
  let M (p : Q) := μ p.1 p.2 t
  let J : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let E (p : Q) := Complex.exp (backgroundExponent B μ t p)
  have ht := h.scales.2.2.2
  have hp : p ∈ U := ⟨mem_univ _,hr,hy⟩
  have hU : IsOpen U := isOpen_univ.prod
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hW := (hw.toGL.contDiff_vortex.differentiable (by simp) y).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℝ²).hasFDerivAt
  have hΘ : DifferentiableAt ℝ Θ p :=
    (((tube_space_smooth ht h.tubeSmooth.1).mono
      (show U ⊆ univ ×ˢ ball 0 (8 * B.d / B.ε) from fun _ hz ↦
        ⟨hz.1,mem_ball_zero_iff.mpr hz.2.2⟩)) p hp).contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp)
  have hμ : DifferentiableAt ℝ M p :=
    (tube_space_smooth ht h.tubeSmooth.2.2 p hp).contDiffAt (hU.mem_nhds hp) |>.differentiableAt (by simp)
  have hExp : HasFDerivAt (backgroundExponent B μ t)
      (J.comp (fderiv ℝ Θ p) + fderiv ℝ M p) p :=
    (J.hasFDerivAt.comp p hΘ.hasFDerivAt).add hμ.hasFDerivAt
  have hE := ((Complex.hasDerivAt_exp (backgroundExponent B μ t p)).hasFDerivAt.restrictScalars ℝ)
    |>.comp p hExp
  have hEq : F =ᶠ[𝓝 p] fun x ↦ W x * E x := by
    filter_upwards [hU.mem_nhds hp] with x hx
    obtain ⟨hh,hv,_⟩ := h.tubeField t ht x.1 x.2 (mem_ball_zero_iff.mpr hx.2.2)
    change B.V (B.point t x.1 x.2) t = _
    dsimp [W,E,backgroundExponent]
    rw [hh,hv hx.2.1,Complex.exp_add]
    ring
  have hD := ((hW.mul' hE).congr_of_eventuallyEq hEq).fderiv
  have hV : F p = W p * E p := hEq.eq_of_nhds
  have hWN : W p ≠ 0 := hw.toGL.vortex_ne_zero (norm_pos_iff.mp
    ((div_pos (zero_lt_one.trans_le h.scales.2.1) (by norm_num)).trans hr))
  change fderiv ℝ F p (a,u) / F p = _
  rw [hD,hV]
  change (W p * ((J (fderiv ℝ Θ p (a,u)) + fderiv ℝ M p (a,u)) * E p) +
    fderiv ℝ (GLSolvability.vortex w) y u * E p) / (W p * E p) = _
  have hJ (z : ℝ) : J z = Complex.I * (z : ℂ) := rfl
  rw [hJ]
  change _ = _ / W p + Complex.I * (fderiv ℝ Θ p (a,u) : ℂ) + fderiv ℝ M p (a,u)
  field_simp [show E p ≠ 0 from Complex.exp_ne_zero _,hWN]
  ring

end GPFilament.LiftBackground
