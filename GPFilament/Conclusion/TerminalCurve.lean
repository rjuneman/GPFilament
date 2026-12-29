/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Conclusion.TerminalCurveGeometry
import GPFilament.Conclusion.TerminalCurveLaw
import GPFilament.Approximation.StageResidualGeometry
import GPFilament.Approximation.CycleChart
import GPFilament.Curve.CurveExistenceGeometry

/-! # The unforced chart law and the geometry of the terminal stage -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace GPFilament

open TerminalCurve PhaseKernel CurveExistence ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- A10: a solution of the chart equation without forcing is the curve of the refined motion law. -/
theorem corrected_chart {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] {γ₀ : ℝ → ℝ → ℝ³} (hγ₀ : IsAdmissibleFlow L T₀ γ₀) {w : ℝ → ℝ} (hw : IsVortexProfile w) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background} (hbc : ∀ t, (b t).c = (γ₀ · t))
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ δ > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {u₀ : ℝ → ℝ → ℝ² × ℝ} {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ}, ContDiffOn ℝ ∞ (uncurry u₀) (univ ×ˢ Icc 0 T₀) → (∀ s, u₀ s 0 = 0) →
      IsGraphFamily L r₁ (Icc 0 T₀) u₀ → IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ →
      (∀ s, ∀ t ∈ Icc 0 T₀, chartDefect L 1 |Real.log ε|⁻¹ (coreConstant w (δ / ε)) T₀ 𝔾 b u₀ g₀ lam₀ 0 s t = 0) →
        ∃ a : ℝ → ℝ → ℝ, SolvesRefinedLaw L T₀ δ ε w γ₀ (fun s t ↦ (chartGeometry L b u₀ g₀ lam₀ s t).1) a := by
  have hT := hγ₀.time_pos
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
  intro ε hε u g lam hu hu0 hGraph hC hDef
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
  have hf0 : (f · 0) = 0 := funext fun s ↦ congrArg Prod.fst (hu0 s)
  have hβ0 : β 0 = 0 := congrArg Prod.snd (hu0 0)
  have hInit (s : ℝ) : γ s 0 = γ₀ s 0 := by
    have hgraph : (b 0).graph 0 0 = (b 0).c := by
      funext x
      simp [Background.graph]
    have hZero : (b 0).IsChart L ρ₁ 0 0 0 1 :=
      ⟨⟨contDiff_const,fun _ ↦ rfl⟩,⟨contDiff_const,fun _ ↦ rfl⟩,ChartPrimitive.mean_const 0,
        ⟨fun _ ↦ by simpa using h𝔾.pos.2.le,by simpa using h𝔾.pos.2.le⟩,fun s ↦ by
          rw [hgraph]; exact (hBg.slice 0 h0).1.loop.framed.speed s⟩
    have hg₀ := hg.chart 0 h0
    rw [hf0,hβ0] at hg₀
    have hEx := (h𝔾.chart (hBg.slice 0 h0).1 (hBg.slice 0 h0).2 (β := 0)
      hZero.graph_smooth.1 hZero.graph_smooth.2
      (fun s i hi ↦ by rw [← hf0]; exact (hgρ.small 0 h0).1 s i hi)
      (by simpa only [abs_zero] using h𝔾.pos.1)).2
    have he : ((g · 0),lam 0) = ((0 : ℝ → ℝ),(1 : ℝ)) :=
      hEx.unique hg₀ hZero
    have hg0 : (g · 0) = 0 := congrArg Prod.fst he
    change (b 0).graph (f · 0) (g · 0) s = _
    rw [hf0,hg0,hgraph,hbc]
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


set_option maxHeartbeats 1500000 in
/-- A10: the curve of a stage in the time `t` is an embedded family with an oriented normal frame. Its derivatives are bounded, and it is close to the curve of the states `u₀`. -/
theorem terminal_curve {w : ℝ → ℝ} (hw : IsVortexProfile w) {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀) {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)} (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b) (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r₁ > 0, ∀ r₀ ∈ Ioc 0 r₁, ∀ N : ℕ → ℝ, ∃ m₀ > 0, ∃ M : ℕ → ℝ, ∀ n : ℕ, ∃ (m p : ℕ) (C : ℝ), ∀ {ρ₀ : ℝ} {C₀ : ℕ → ℝ} {S : StageSetting} {G A : ℝ} {X : StageData} {u₀ : ℝ → ℝ → ℝ² × ℝ} {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ},
      0 < ρ₀ → 0 < A → A ≤ S.ε ^ (5 / 4 : ℝ) → C * G ^ p * S.ε ^ (1 / 4 : ℝ) ≤ 1 → IsStageSetting L T₀ r₀ ρ₁ N b m G S → IsStage hw L r₀ ρ₀ ρ₁ 𝔾 b C₀ S m G A X →
      IsGraphFamily L r₀ (Icc 0 T₀) u₀ → IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ → IsBoundedFamily m (fun _ ↦ G * S.ε) (Icc 0 T₀) (S.u - u₀) →
        ∀ βₐ : ℝ → ℝ → ℝ, let D := stageTerminal L b S X βₐ
          IsEmbeddedFamily L T₀ D.Γ ∧ IsOrientedNormalFrame L T₀ D.Γ D.e₁ D.e₂ ∧ IsTubeFamily L n M m₀ (Icc 0 S.T) X.lam (fun s τ ↦ D.Γ s (S.c * τ)) (fun s τ ↦ D.e₁ s (S.c * τ)) (fun s τ ↦ D.e₂ s (S.c * τ)) ∧
            ∀ k ≤ n, ∀ t ∈ Icc 0 T₀, ∀ s, ‖iteratedDeriv k (fun s ↦ D.Γ s t - (chartGeometry L b u₀ g₀ lam₀ s t).1) s‖ ≤ C * G ^ p * S.ε := by
  have hL : 0 < L := Fact.out
  obtain ⟨r,hr,m₀,hm₀,hGeom⟩ := StageResidual.geometry hT₀ h𝔾 hb hc₀
  obtain ⟨r',hr',hClose⟩ := stage_chart_distance hT₀ h𝔾 hb hc₀
  refine ⟨min r r',lt_min hr hr',?_⟩
  intro r₀ hr₀ N
  obtain ⟨M,_,hGeometry⟩ := hGeom N
  refine ⟨m₀,hm₀,M,?_⟩
  intro n
  let j := max 7 n
  obtain ⟨C,hDist⟩ := hClose N n
  refine ⟨j+10,1,C,?_⟩
  intro ρ₀ C₀ S G A X u₀ g₀ lam₀ hρ _hA _hA' _hGate hS hX hU₀ hC₀ hDiff βₐ D
  obtain ⟨Φ,β,hPhase,_,_,_,_⟩ := hX.tube
  have hBase := hX.toIsStageBase
  obtain ⟨_,hTube,_,_⟩ := hGeometry (n := j)
    (hr₀.2.trans (min_le_left _ _)) hρ (le_max_left _ _) hS hBase hPhase
  obtain ⟨hc,_,_,_,_,_,_,_,_,_⟩ := CurveStep.curve_scales hS
  have hcT := hS.scale.2.2.2.1
  obtain ⟨hEmb,hFrame⟩ := physical_frame hL hm₀ hc hTube
  have hDΓ : (fun s τ ↦ D.Γ s (S.c*τ)) = fun s τ ↦ (stageGeometry L b S X s τ).1 := by
    funext s τ
    change (stageGeometry L b S X s ((S.c*τ)/S.c)).1 = _
    rw [mul_comm, mul_div_cancel_right₀ _ hc.ne']
  have hD₁ : (fun s τ ↦ D.e₁ s (S.c*τ)) = fun s τ ↦ (stageGeometry L b S X s τ).2.1 := by
    funext s τ
    change (stageGeometry L b S X s ((S.c*τ)/S.c)).2.1 = _
    rw [mul_comm, mul_div_cancel_right₀ _ hc.ne']
  have hD₂ : (fun s τ ↦ D.e₂ s (S.c*τ)) = fun s τ ↦ (stageGeometry L b S X s τ).2.2 := by
    funext s τ
    change (stageGeometry L b S X s ((S.c*τ)/S.c)).2.2 = _
    rw [mul_comm, mul_div_cancel_right₀ _ hc.ne']
  refine ⟨hcT ▸ hEmb,hcT ▸ hFrame,?_,?_⟩
  · rw [hDΓ,hD₁,hD₂]
    exact IsTubeFamily.of_le hTube (le_max_right _ _)
  · intro k hk t ht s
    change ‖iteratedDeriv k (fun x ↦ (stageGeometry L b S X x (t/S.c)).1 -
      (chartGeometry L b u₀ g₀ lam₀ x t).1) s‖ ≤ C*G^1*S.ε
    rw [pow_one]
    exact hDist (hr₀.2.trans (min_le_right _ _))
      (Nat.add_le_add_right (le_max_right 7 n) 10) hS hBase hU₀ hC₀ hDiff k hk t ht s

end GPFilament
