/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.TerminalCurve
public import GPFilament.Approximation.VariationData
import GPFilament.Conclusion.TerminalCurveGeometry
import GPFilament.Conclusion.TerminalCurveLaw
import GPFilament.Approximation.StageResidualGeometry
import GPFilament.Approximation.CycleChart
import GPFilament.Curve.CurveExistenceGeometry

/-! # The refined chart law with general initial data -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace GPFilament

open TerminalCurve PhaseKernel CurveExistence ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A11: `corrected_chart` for a graph with any initial value: the curve solves the refined motion law with its own initial curve. -/
theorem corrected_chart_from {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT : 0 < T₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {u₀ : ℝ → ℝ → ℝ² × ℝ} {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ}, ContDiffOn ℝ ∞ (uncurry u₀) (univ ×ˢ Icc 0 T₀) →
      IsGraphFamily L r₁ (Icc 0 T₀) u₀ → IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ →
      (∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) →
        ∃ a : ℝ → ℝ → ℝ, SolvesRefinedLaw L T₀ δ ε w (fun s _ ↦ (chartGeometry L b u₀ g₀ lam₀ s 0).1) (fun s t ↦ (chartGeometry L b u₀ g₀ lam₀ s t).1) a := by
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  have hBG := hb 0 ⟨le_rfl,zero_le_one⟩ 0 (by simpa only [abs_zero] using hc₀')
  have h0 : (0:ℝ) ∈ Icc 0 T₀ := ⟨le_rfl,hT.le⟩
  have hR₁ := Coordinate.background_bound_one (hBG.slice 0 h0).1 (hBG.slice 0 h0).2
  have hR := zero_lt_one.trans hR₁
  obtain ⟨_,_,σ,hσ,K,⟨solver⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  obtain ⟨r,hr,hrρ,_,hRec⟩ := Coordinate.exists_recoveredGraph solver h𝔾 hR hσ
  obtain ⟨r',hr',hr'ρ,_,_,hChart⟩ := chart_family (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  obtain ⟨B,hB,hBack⟩ := GPFilament.Cycle.fast_background hT hb hc₀' 1
  let r₁ := min r r'
  refine ⟨r₁,lt_min hr hr',?_⟩
  intro δ hδ
  refine ⟨min δ (Real.exp (-1)),lt_min hδ (Real.exp_pos _),?_⟩
  intro ε hε u g lam hu hGraph hC hDef
  let α := |Real.log ε|⁻¹
  let d := coreConstant w (δ/ε)
  have hLog : Real.log ε < -1 := (Real.log_lt_iff_lt_exp hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))
  have hα : α ∈ Icc 0 1 := by
    have hAbs : 1 ≤ |Real.log ε| := by
      rw [abs_of_neg (hLog.trans (by norm_num))]
      linarith
    exact ⟨inv_nonneg.mpr (abs_nonneg _),inv_le_one_of_one_le₀ hAbs⟩
  have hδeps : 1 ≤ δ/ε := (le_div_iff₀ hε.1).mpr (by simpa only [one_mul] using hε.2.le.trans (min_le_left _ _))
  have hd := hc₀ _ hδeps
  have hBg := hb α hα d hd
  have hBack' : IsBackgroundFamily L R 𝔞 α d 1 B (Icc 0 T₀) b := by
    simpa only [one_mul] using (hBack one_pos le_rfl (one_mul T₀) hα hd).1
  obtain ⟨A,_,hState⟩ := bounded_periodic_state hT hu (fun t ht ↦ (hGraph t ht).1) 9
  let N := max A B
  have hB' : IsBackgroundFamily L R 𝔞 α d 1 N (Icc 0 T₀) b :=
    ⟨hBack'.slice,CurveStep.finite_family_mono hBack'.jet le_rfl (fun _ _ ↦ le_max_right _ _),
      CurveStep.finite_family_mono hBack'.curve le_rfl (fun _ _ ↦ le_max_right _ _)⟩
  have hGraph' := graph_small_mono hGraph (show r₁ ≤ r' from min_le_right _ _)
  obtain ⟨C,hChart'⟩ := hChart 0 N
  obtain ⟨g',lam',hC',_,hGeom,_,_⟩ := hChart' hα hd (convex_Icc 0 T₀) (uniqueDiffOn_Icc hT)
    hB' hGraph' (CurveStep.finite_family_mono hState (by decide : 0+9 ≤ 9) (fun _ _ ↦ le_max_left _ _))
  have hEq := GPFilament.Cycle.chart_equality h𝔾 hB' hr'ρ hGraph' hu hC hC'
  have hgGeom : ContDiffOn ℝ ∞ (uncurry (chartGeometry L b u g lam)) (univ ×ˢ Icc 0 T₀) :=
    hGeom.smooth.congr (fun p hp ↦ (hEq p.2 hp.2).2 p.1)
  let f (s t : ℝ) := (u s t).1
  let β (t : ℝ) := (u 0 t).2
  have hg : IsGraphPath L T₀ r ρ₁ b f β g lam :=
    chart_graph_path hT hBg hu (graph_small_mono hGraph (show r₁ ≤ r from min_le_left _ _)) hC hgGeom
  have hgρ : IsGraphPath L T₀ ρ ρ₁ b f β g lam :=
    ⟨hg.smooth,hg.chart,fun t ht ↦ ⟨fun s i hi ↦ ((hg.small t ht).1 s i hi).trans_le hrρ,
      (hg.small t ht).2.trans_le hrρ⟩⟩
  let γ := graphFamily b f g
  have hNear (t : ℝ) (ht : t ∈ Icc 0 T₀) : ∀ s, ‖deriv (γ · t) s - deriv (b t).c s‖ < R⁻¹/2 :=
    (hRec (hBg.slice t ht).1 (hBg.slice t ht).2 (hg.chart t ht) (hg.small t ht).1 (hg.small t ht).2).near
  have hγ := graph_constant_speed hT hR hBg hg hNear
  have hInit (s : ℝ) : γ s 0 = (chartGeometry L b u g lam s 0).1 := rfl
  have hTang (t : ℝ) (ht : t ∈ Icc 0 T₀) (s : ℝ) :
      0 < ⟪deriv (γ · t) s,deriv (b t).c s⟫_ℝ := by
    let x := deriv (γ · t) s
    let y := deriv (b t).c s
    have hy : ‖y‖ = 1 := (hBg.slice t ht).1.loop.framed.speed s
    have hh := (hNear t ht s).trans_le
      (div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ hR₁.le) (by norm_num : (0:ℝ) ≤ 2))
    have hi := neg_le_of_abs_le (abs_real_inner_le_norm (x-y) y)
    rw [inner_sub_left,real_inner_self_eq_norm_sq,hy] at hi
    change 0 < ⟪x,y⟫_ℝ
    change ‖x-y‖ < 1/2 at hh
    linarith only [hi,hh]
  have hRate := graph_equation_of_defect (r := r₁) hT hu hGraph hDef
  have hLift := graph_lift_identity h𝔾 hBg hgρ hT hRate hγ hTang
    (fun t ht ↦ loopVelocity_smooth hT hγ ht)
  have hCut := div_pos hδ hε.1
  refine ⟨_,law_of_lift hT hγ hInit (hw.pos hCut) (intervalIntegrable_coreIntegrand hw hCut.le) ?_⟩
  intro t ht s
  change derivWithin (γ s) (Icc 0 T₀) t =
    constantSpeedLift L (speed γ t) (γ · t) (loopVelocity L α d (speed γ t) (γ · t)) s
  rw [speed_eq_chart (hg.chart t ht)]
  exact hLift t ht s

end GPFilament

end
