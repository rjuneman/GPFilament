/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeMotionIdentity
import GPFilament.Approximation.ChartVariation
import GPFilament.Approximation.ChartVelocityNormal
import GPFilament.Approximation.CycleGeometry
import GPFilament.Approximation.InnerFieldFinitePart
import GPFilament.Phase.IntegratedRest

/-! # The uniform logarithmic bound for the terminal tangential velocity -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.TerminalTube

open PhaseKernel ModulationTime MotionTaylor CurveStep

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

private theorem normal_phase_forcing_le {T t δ H ell : ℝ} {a : ℝ³ → ℝ → ℝ}
    {γ e₁ e₂ : ℝ → ℝ³} (hT : 0 < T) (ht : t ∈ Icc 0 T) (hδ : 0 ≤ δ)
    (hFr : IsFramedCurve ell γ e₁ e₂)
    (ha : ContDiffOn ℝ ∞ (uncurry a) (Slab T))
    (h : ∀ x, ‖iteratedFDerivWithin ℝ 1 (uncurry a) (Slab T) (x,t)‖ ≤ H) (s : ℝ) :
    ‖normalGradient ell γ (fun x ↦ 2 * δ * a x t) s‖ ≤ δ * (4 * H) := by
  let g (x : ℝ³) := a x t
  have hg (x : ℝ³) : ‖gradient g x‖ ≤ H := by
    let A : ℝ³ →ᴬ[ℝ] ℝ³ × ℝ := freezeRight t
    have hm : MapsTo A univ (Slab T) := fun _ _ ↦ ⟨mem_univ _,ht⟩
    have H₁ := affine_iterated_bound (n := 1) A
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) uniqueDiffOn_univ hm (mem_univ x)
      (ha.of_le (by simp))
    have hAg : ‖A.contLinear‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ..
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_one, pow_one] at H₁
    change ‖(InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ g x)‖ ≤ H
    rw [LinearIsometryEquiv.norm_map]
    exact H₁.trans ((mul_le_of_le_one_right (norm_nonneg _) hAg).trans (h x))
  let v := gradient (fun x ↦ 2 * δ * a x t) (γ s)
  have hv : ‖v‖ ≤ (2 * δ) * H := by
    unfold v
    rw [gradient_mul_of_smooth (space_slice ha ht), norm_smul,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _) (by positivity)
  have hN := abs_real_inner_le_norm v (framedTangent ell γ s)
  rw [hFr.norm_tangent, mul_one] at hN
  change ‖v - ⟪v,framedTangent ell γ s⟫_ℝ • framedTangent ell γ s‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, hFr.norm_tangent, mul_one]
  linarith

set_option maxHeartbeats 2600000 in
theorem stage_tangent_bound {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ m₀ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) (hT₀ : 0 < T₀) (hm₀ : 0 < m₀)
    {b : ℝ → Background} (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ 𝔠, |𝔠| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ 𝔠 b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∀ M N : ℕ → ℝ, ∃ B ≥ 0, ∀ {S : StageSetting} {X : StageData} {r₀ A G : ℝ} {m j : ℕ},
      r₀ ≤ r → 9 ≤ m → 4 ≤ j → A ≤ 1 → G*S.ε ≤ |Real.log S.ε|⁻¹ →
      IsStageSetting L T₀ r₀ ρ₁ N b m G S → IsStageBase w L r₀ ρ₁ 𝔾 b S m G A X →
      IsTubeFamily L j M m₀ (Icc 0 S.T) X.lam
        (fun s t ↦ (stageGeometry L b S X s t).1)
        (fun s t ↦ (stageGeometry L b S X s t).2.1)
        (fun s t ↦ (stageGeometry L b S X s t).2.2) →
      let γ (s t : ℝ) := (stageGeometry L b S X s (t/S.c)).1
      ∀ t ∈ Icc 0 T₀, ∀ s,
        |⟪derivWithin (γ s) (Icc 0 T₀) t, deriv (γ · t) s⟫_ℝ| ≤ B * |Real.log S.ε|⁻¹ := by
  obtain ⟨r₁,hr₁,hMotion⟩ := stage_motion_full h𝔾
  obtain ⟨r₂,hr₂,_,hVar⟩ := chart_variation_family (P := ℝ) (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro M N
  have hC₀ : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨D,hD,hBack⟩ := GPFilament.Cycle.fast_background hT₀ hb hC₀ 1
  let Q := D + orderBound N 9 + 1
  obtain ⟨CV,hV⟩ := hVar 0 Q
  obtain ⟨J,hJ,hLoop⟩ := InnerField.loopFieldFamily_bound (P := ℝ) (L := L) hm₀ 0 M
  let R₁ := 1 + |M 1|
  let R₂ := 1 + |M 2|
  let B := ‖ChartPrimitive.primitive (L := L)‖ * (R₂ * (2 * J + 4)) + R₁ * (2 * max 0 CV)
  have hR₁ : 0 < R₁ := by dsimp [R₁]; positivity
  have hR₂ : 0 ≤ R₂ := by dsimp [R₂]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro S X r₀ A G m j hr hm hj hA hsmall hS hX hF γ
  obtain ⟨hc,hc₁,he,he₁,hRatio,_,hlog,_,_,hp⟩ := curve_scales hS
  have hT := hS.scale.2.2.1
  have hcT := hS.scale.2.2.2.1
  have hG := zero_le_one.trans hS.logs.1
  let δ := |Real.log S.ε|⁻¹
  let d := coreConstant w (S.δ/S.ε)
  let b₁ (τ : ℝ) := b (S.c*τ)
  let F (s τ : ℝ) := S.r s (S.c*τ) + X.D s τ
  have hD₀ : |d| ≤ c₀ := hc₀ _ hRatio
  have hBG := (hBack hc hc₁ hcT hlog hD₀).1
  have hQD : D ≤ Q := by dsimp [Q]; linarith [orderBound_nonneg N 9]
  have hBGQ : IsBackgroundFamily L R 𝔞 δ d (0+1) Q (Icc 0 S.T) b₁ :=
    ⟨hBG.slice,finite_family_mono hBG.jet le_rfl (fun _ _ ↦ hQD),
      finite_family_mono hBG.curve le_rfl (fun _ _ ↦ hQD)⟩
  have hpG : S.ε ^ (5 / 4 : ℝ) * G ≤ S.ε * G := mul_le_mul_of_nonneg_right hp hG
  have hpG₀ : S.ε ^ (5 / 4 : ℝ) * G ≤ 1 := hpG.trans hS.logs.2.2.2.2.2.2
  have hS₀ : IsBoundedFamily 9 (fun _ ↦ orderBound N 9) (Icc 0 S.T)
      (fun s τ ↦ S.u s (S.c*τ)) :=
    family_rescale hT₀ hT hc hc₁ hcT (orderBound_nonneg N 9)
      (finite_family_mono hS.slow hm (fun _ hi ↦ le_orderBound _ hi))
  have hz : IsBoundedFamily (0+9) (fun _ ↦ Q) (Icc 0 S.T) X.z := by
    have hZ : JetBound 9 (univ ×ˢ Icc 0 S.T) (uncurry X.z) ((orderBound N 9) + S.ε^(5/4:ℝ)*G) :=
      ((jet_of_family (orderBound_nonneg N 9) hS₀).add
        (jet_of_family (by positivity) (finite_family_mono hX.near.1 hm (fun _ _ ↦ le_rfl)))
        (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))).congr (fun _ _ ↦ (add_sub_cancel _ _).symm)
    exact family_of_jet (hZ.mono (by dsimp [Q]; linarith))
  have hFper (τ : ℝ) (hτ : τ ∈ Icc 0 S.T) : Periodic (F · τ) L ∧ ∀ s, (F s τ).2 = (F 0 τ).2 := by
    have H := hS.forcing.2 _ (mul_mem hc hcT hτ)
    have H' := hX.rest.2 τ hτ
    exact ⟨H.1.add H'.1, fun s ↦ congrArg₂ (· + ·) (H.2 s) (H'.2.1 s)⟩
  have hFjets : IsBoundedFamily (0+9) (fun _ ↦ 2*(S.ε*G)) (Icc 0 S.T) F := by
    have hR := family_rescale hT₀ hT hc hc₁ hcT (by positivity)
      (finite_family_mono hS.forcing.1 hm (fun _ _ ↦ le_rfl))
    have hD' := finite_family_mono hX.rest.1 hm (fun _ _ ↦
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he.le hA) hG)
    apply family_of_jet
    refine ((jet_of_family (by positivity) hR).add (jet_of_family (by positivity) hD')
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT))).mono ?_
    ring_nf
    exact le_rfl
  have hGraph : IsGraphFamily L r₂ (Icc 0 S.T) X.z :=
    ChartForcing.graph_small_mono hX.chart.1 (hr.trans (min_le_right _ _))
  obtain ⟨θ,hθ⟩ := hMotion (hr.trans (min_le_left _ _)) hS hX hc hT₀ (hb δ hlog d hD₀) hF
  let Θ (s τ : ℝ) := θ s (S.c*τ)
  have hFD (τ : ℝ) (hτ : τ ∈ Icc 0 S.T) :
      (b₁ τ).IsChartVariation L (fun s ↦ (X.z s τ).1) (X.g · τ)
        (fun s ↦ (F s τ).1) (F 0 τ).2 (Θ · τ) := by
    have H := (hθ _ (mul_mem hc hcT hτ)).1
    simpa only [mul_comm S.c τ, mul_div_cancel_right₀ _ hc.ne', Θ, b₁, F] using H
  have hz0 : IsBoundedFamily (0+9) (fun _ ↦ (0:ℝ)) (Icc 0 S.T)
      (fun (_ _ : ℝ) ↦ (0 : ℝ² × ℝ)) :=
    by
      apply family_of_jet
      change JetBound (0+9) (univ ×ˢ Icc 0 S.T) (fun _ ↦ (0 : ℝ² × ℝ)) 0
      simpa only [norm_zero] using (JetBound.const (0 : ℝ² × ℝ) :
        JetBound (0+9) (univ ×ˢ Icc 0 S.T) _ _ )
  have hVar' := (hV (η := 0) (h := 0) hlog hD₀ le_rfl zero_le_one (by positivity)
    (convex_Icc 0 S.T) (uniqueDiffOn_Icc hT) hBGQ hGraph (by simpa only [add_zero] using hGraph)
    hz hz0 hX.chart.2 (by simpa only [add_zero] using hX.chart.2) hFper hFjets hFD
    (by simpa only [add_zero] using hFD)).1
  have hY₀ (τ : ℝ) (hτ : τ ∈ Icc 0 S.T) (s : ℝ) :
      ‖normalGradient (X.lam τ) (fun u ↦ (stageGeometry L b S X u τ).1)
        (fun x ↦ 2 * δ * X.α x τ) s‖ ≤ δ * 4 := by
    refine (normal_phase_forcing_le hT hτ hlog.1 (hF.framed τ hτ) hX.outer.1.1
      (fun x ↦ hX.outer.2 1 le_rfl (by omega) (x,τ) ⟨mem_univ _,hτ⟩) s).trans ?_
    gcongr
    linarith only [hpG₀]
  intro t ht s
  let τ := t/S.c
  have hτ : τ ∈ Icc 0 S.T := div_mem hc hcT ht
  have htτ : S.c*τ = t := mul_div_cancel₀ _ hc.ne'
  have he₁ : X.lam τ ≤ R₁ := by
    have H := slice_bound (uniqueDiffOn_Icc hT) hF.curve hτ (n := 1) (by omega) 0
    rw [iteratedDeriv_one,(hF.framed τ hτ).speed] at H
    exact H.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have he₂ (u : ℝ) : ‖deriv (deriv (γ · t)) u‖ ≤ R₂ := by
    have H := slice_bound (uniqueDiffOn_Icc hT) hF.curve hτ (n := 2) (by omega) u
    rw [iteratedDeriv_succ' (n := 1),iteratedDeriv_one] at H
    exact H.trans ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one))
  have hLoop' := hLoop (convex_Icc 0 S.T) (uniqueDiffOn_Icc hT) (PhaseKernel.IsTubeFamily.of_le hF (by simpa using hj))
  have hLs : IsSmoothPeriodic L (loopField L (γ · t)) := by
    refine ⟨slice_smooth hLoop'.smooth hτ, ?_⟩
    have hΓ : IsSmoothPeriodic L (γ · t) :=
      ⟨(hF.framed τ hτ).smooth,(hF.periodic τ hτ).1⟩
    have hp := FieldChart.periodic_deriv hΓ.periodic
    have hpp := FieldChart.periodic_deriv hp
    have hd (s h : ℝ) : dividedDiff (γ · t) (s+L) h = dividedDiff (γ · t) s h := by
      unfold dividedDiff
      apply intervalIntegral.integral_congr
      intro u _
      change deriv (γ · t) (s+L+u*h) = deriv (γ · t) (s+u*h)
      exact (congrArg (deriv (γ · t)) (add_right_comm s L (u*h))).trans (hp _)
    have hdd (s h : ℝ) : dividedDiffDeriv (γ · t) (s+L) h =
        dividedDiffDeriv (γ · t) s h := by
      unfold dividedDiffDeriv
      apply intervalIntegral.integral_congr
      intro u _
      change u • deriv (deriv (γ · t)) (s+L+u*h) = u • deriv (deriv (γ · t)) (s+u*h)
      rw [add_right_comm]
      exact congrArg (u • ·) (hpp _)
    have hn (s h : ℝ) : fieldNumerator (γ · t) (s+L) h = fieldNumerator (γ · t) s h := by
      unfold fieldNumerator
      rw [hd, hdd]
    intro u
    unfold loopField
    simp only [hn]
  have hLb (u : ℝ) : ‖loopField L (γ · t) u‖ ≤ J := by
    simpa only [norm_iteratedFDerivWithin_zero] using hLoop'.bound 0 le_rfl
      (u,τ) ⟨mem_univ _,hτ⟩
  let Y := normalGradient (X.lam τ) (γ · t) (fun x ↦ 2 * δ * X.α x τ)
  let Z := (b t).variation (fun u ↦ (S.r u t + X.D u τ).1) (θ · t)
  have hYs : IsSmoothPeriodic L Y :=
    normalGradient_smooth ⟨(hF.framed τ hτ).smooth,(hF.periodic τ hτ).1⟩
      ((contDiff_const (c := 2*δ)).mul (space_slice hX.outer.1.1 hτ))
  have hZ : ‖Z s‖ ≤ 2 * max 0 CV * δ := by
    have H := hVar'.bound 0 le_rfl (s,τ) ⟨mem_univ _,hτ⟩
    simp only [norm_iteratedFDerivWithin_zero] at H
    have heq : Z s = (b₁ τ).variation (fun u ↦ (F u τ).1) (Θ · τ) s := by
      simp only [Z,b₁,F,Θ,htτ]
    change ‖(b₁ τ).variation (fun u ↦ (F u τ).1) (Θ · τ) s‖ ≤ _ at H
    rw [← heq] at H
    refine H.trans ?_
    calc
      _ ≤ max 0 CV * (2*(S.ε*G)) := by gcongr; exact le_max_right _ _
      _ = 2 * max 0 CV * (G*S.ε) := by ring
      _ ≤ _ := by gcongr
  have htangent := lift_tangent_bound (d := d) (hF.framed τ hτ) (hF.periodic τ hτ).1 hYs
    (ChartVelocityData.normalGradient_orthogonal (hF.framed τ hτ) _) hLs hlog.1 hR₂ hJ
    (by norm_num : (0:ℝ) ≤ 4) he₂ hLb (hY₀ τ hτ) (Z := Z) s
  rw [(hθ t ht).2 s]
  refine htangent.trans ?_
  have h₁ := mul_le_mul he₁ hZ (norm_nonneg _) hR₁.le
  calc
    _ ≤ ‖ChartPrimitive.primitive (L := L)‖ * (δ * R₂ * (2*J+4)) +
        R₁ * (2 * max 0 CV * δ) := add_le_add le_rfl h₁
    _ = _ := by dsimp only [B,δ]; ring

end GPFilament.TerminalTube
