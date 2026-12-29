/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftBackgroundCore
import GPFilament.Linear.GaugeFieldPull
import GPFilament.Linear.PhaseFormJets

/-! # The background defect and its scalar components in material coordinates -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²

theorem tube_time_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T s : ℝ} {D : Set ℝ²} {y : ℝ²} (hy : y ∈ D)
    {f : ℝ → ℝ² → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (f s y) (Icc 0 T) :=
  hf.comp ((contDiff_const (c := (s,y))).prodMk contDiff_id).contDiffOn
    (fun _ hu ↦ ⟨⟨mem_univ _,hy⟩,hu⟩)

theorem tube_space_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} (ht : t ∈ Icc 0 T) {D : Set ℝ²}
    {f : ℝ → ℝ² → ℝ → E}
    (hf : ContDiffOn ℝ ∞ (fun p : Q × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((univ ×ˢ D) ×ˢ Icc 0 T)) :
    ContDiffOn ℝ ∞ (fun p : Q ↦ f p.1 p.2 t) (univ ×ˢ D) :=
  hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hp ↦ ⟨hp,ht⟩)

theorem material_defect {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t)
    (hg : IsGaugeBackground K B t) (s : ℝ) {y : ℝ²} (hy : ‖y‖ < 5 * B.d / B.ε) :
    backgroundDefect B.T B.V B.Y B.θ (B.point t s y) t =
      Complex.exp (Complex.I * B.Θ s y t) * derivWithin (B.v s y) (Icc 0 B.T) t := by
  let I := Icc 0 B.T
  let x := B.point t s y
  let J : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let E (u : ℝ) := Complex.exp (J (B.Θ s y u))
  have hT := h.positive.2.1
  have ht := h.scales.2.2.2
  have hb : y ∈ ball (0 : ℝ²) (8*B.d/B.ε) := mem_ball_zero_iff.mpr
    (hy.trans (div_lt_div_of_pos_right (by linarith [h.positive.2.2.2]) h.positive.2.2.1))
  have hθ := (tube_time_smooth (s := s) hb h.tubeSmooth.1 t ht).differentiableWithinAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hv := (tube_time_smooth (s := s) hb h.tubeSmooth.2.1 t ht).differentiableWithinAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  obtain ⟨hX,hGauge⟩ := hg.material t ht s y (mem_ball_zero_iff.mpr hy)
  have he : HasDerivWithinAt E (J (derivWithin (B.Θ s y) I t) * E t) I t :=
    ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivWithinAt t
      (J.hasFDerivAt.comp_hasDerivWithinAt t hθ.hasDerivWithinAt)
  have hEq : EqOn (fun u ↦ E u * B.v s y u) (fun u ↦ B.V (B.point u s y) u) I :=
    fun u hu ↦ ((h.tubeField u hu s y hb).1).symm
  have hD := ((he.mul hv.hasDerivWithinAt).congr (fun u hu ↦ (hEq hu).symm) (hEq ht).symm).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  have hM := (GaugeField.material_chain hT h.fieldSmooth ht hX).derivWithin
    (uniqueDiffOn_Icc hT t ht)
  unfold backgroundDefect
  rw [← hM, hD, hGauge, show B.V (B.point t s y) t = E t * B.v s y t from (hEq ht).symm]
  change J (derivWithin (B.Θ s y) I t) * E t * B.v s y t +
    E t * derivWithin (B.v s y) I t -
      Complex.I * Complex.ofReal (derivWithin (B.Θ s y) I t) * (E t * B.v s y t) = _
  have hJ (z : ℝ) : J z = Complex.I * (z : ℂ) := rfl
  simp only [E,hJ]
  ring

theorem material_log_defect {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ} (h : IsTubeBackground w K P B μ t)
    (hg : IsGaugeBackground K B t) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 5 * B.d / B.ε) :
    backgroundDefect B.T B.V B.Y B.θ (B.point t s y) t =
      B.V (B.point t s y) t * derivWithin (μ s y) (Icc 0 B.T) t := by
  let I := Icc 0 B.T
  let W := GLSolvability.vortex w y
  let m := derivWithin (μ s y) I t
  have hT := h.positive.2.1
  have ht := h.scales.2.2.2
  have hb : ‖y‖ < 8 * B.d / B.ε := hy.trans
    (div_lt_div_of_pos_right (by linarith [h.positive.2.2.2]) h.positive.2.2.1)
  have hmb : y ∈ {z : ℝ² | B.r₁ / 2 < ‖z‖ ∧ ‖z‖ < 8 * B.d / B.ε} := ⟨hr,hb⟩
  have hm := (tube_time_smooth (s := s) hmb h.tubeSmooth.2.2 t ht).differentiableWithinAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hd : HasDerivWithinAt (fun u ↦ W * Complex.exp (μ s y u))
      (W * (m * Complex.exp (μ s y t))) I t :=
    (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ)
      |>.comp_hasDerivWithinAt t hm.hasDerivWithinAt).const_mul W
  have hv : EqOn (fun u ↦ W * Complex.exp (μ s y u)) (B.v s y) I := fun u hu ↦
    (((h.tubeField u hu s y (mem_ball_zero_iff.mpr hb)).2.1 hr)).symm
  have hfield := (h.tubeField t ht s y (mem_ball_zero_iff.mpr hb)).1
  rw [material_defect h hg s hy, (hd.congr (fun u hu ↦ (hv hu).symm) (hv ht).symm).derivWithin (uniqueDiffOn_Icc hT t ht),
    hfield, ← hv ht]
  ring

theorem nonzero_at_point {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t) (s : ℝ) {y : ℝ²}
    (hr : B.r₁ / 2 < ‖y‖) (hy : ‖y‖ < 8 * B.d / B.ε) :
    B.V (B.point t s y) t ≠ 0 := by
  obtain ⟨hV,hv,_⟩ := h.tubeField t h.scales.2.2.2 s y (mem_ball_zero_iff.mpr hy)
  rw [hV,hv hr]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
    (hw.toGL.vortex_ne_zero (norm_pos_iff.mp
      ((div_pos (zero_lt_one.trans_le h.scales.2.1) (by norm_num)).trans hr))) (Complex.exp_ne_zero _))

theorem material_scalar {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (hw : IsVortexProfile w) (h : IsTubeBackground w K P B μ t)
    (hg : IsGaugeBackground K B t) (s : ℝ) {y : ℝ²} (hr : B.r₁ / 2 < ‖y‖)
    (hy : ‖y‖ < 5 * B.d / B.ε) :
    let x := B.point t s y
    let m := derivWithin (μ s y) (Icc 0 B.T) t
    phaseMotion B.T B.V B.Y B.θ x t = m.im ∧
      densityMotion B.T B.V B.Y B.θ x t = 2 * m.re + fieldDivergence (B.Y · t) x := by
  intro x m
  have hV : B.V x t ≠ 0 := nonzero_at_point hw h s hr (hy.trans
    (div_lt_div_of_pos_right (by linarith [h.positive.2.2.2]) h.positive.2.2.1))
  have he : backgroundDefect B.T B.V B.Y B.θ x t / B.V x t = m := by
    rw [material_log_defect h hg s hr hy,mul_comm,mul_div_cancel_right₀ _ hV]
  constructor
  · rw [phaseMotion, ← PhaseForm.imag_div,he]
  · unfold densityMotion
    rw [mul_div_assoc, ← PhaseForm.real_div,he]

end GPFilament.LiftBackground
