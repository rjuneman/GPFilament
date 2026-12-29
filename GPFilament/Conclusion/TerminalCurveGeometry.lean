/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Approximation.StageResidualGeometry
import GPFilament.Approximation.InnerResidualFamily

/-! # The terminal tube and its distance from the slow chart -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff

namespace GPFilament.TerminalCurve

open PhaseKernel CurveStep GPFilament.Cycle ModulationTime MotionTaylor ChartForcing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem physical_frame {L T c m₀ : ℝ} (hL : 0 < L) (hm₀ : 0 < m₀) (hc : 0 < c)
    {n : ℕ} {M : ℕ → ℝ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
    (hF : IsTubeFamily L n M m₀ (Icc 0 T) lam γ e₁ e₂) :
    let Γ := fun s t ↦ γ s (t/c)
    let E₁ := fun s t ↦ e₁ s (t/c)
    let E₂ := fun s t ↦ e₂ s (t/c)
    IsEmbeddedFamily L (c*T) Γ ∧ IsOrientedNormalFrame L (c*T) Γ E₁ E₂ := by
  dsimp only
  have ht (t : ℝ) (ht : t ∈ Icc 0 (c*T)) : t/c ∈ Icc 0 T :=
    FarResidual.div_mem hc ht
  have hs {f : ℝ → ℝ → ℝ³} (h : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T)) :
      ContDiffOn ℝ ∞ (uncurry (fun s t ↦ f s (t/c))) (univ ×ˢ Icc 0 (c*T)) :=
    h.comp (show ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1,p.2/c)) from by fun_prop).contDiffOn
      (fun p hp ↦ ⟨mem_univ _,ht _ hp.2⟩)
  refine ⟨⟨hs hF.curve.smooth,fun t h ↦ (hF.periodic _ (ht t h)).1,
    fun t h ↦ InnerField.chord_injective hL hm₀ (hF.periodic _ (ht t h)).1 (hF.chord _ (ht t h)),?_⟩,
    ⟨⟨hs hF.fst.smooth,hs hF.snd.smooth⟩,fun t h ↦ (hF.periodic _ (ht t h)).2,
      fun t h ↦ (hF.framed _ (ht t h)).orthonormal,?_⟩⟩
  · intro t h s
    exact norm_ne_zero_iff.mp ((hF.framed _ (ht t h)).speed s |>.trans_ne (hF.framed _ (ht t h)).pos.ne')
  · intro t h s
    have H := hF.framed _ (ht t h)
    rw [show ‖deriv (fun x ↦ γ x (t/c)) s‖ = lam (t/c) from H.speed s]
    exact H.cross_eq s

/-- Compare both curves to the slow chart in fast time, where rescaling costs no derivatives. -/
theorem stage_chart_distance {w : ℝ → ℝ} {L T₀ R ρ ρ₁ 𝔞 c₀ : ℝ} [Fact (0 < L)] (hT₀ : 0 < T₀)
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) {b : ℝ → Background}
    (hb : ∀ δ ∈ Icc (0 : ℝ) 1, ∀ d, |d| ≤ c₀ → IsBackgroundPath L T₀ R 𝔞 δ d b)
    (hc₀ : ∀ r ≥ 1, |coreConstant w r| ≤ c₀) :
    ∃ r > 0, ∀ N : ℕ → ℝ, ∀ n : ℕ, ∃ C : ℝ,
      ∀ {r₀ G A : ℝ} {m : ℕ} {S : StageSetting} {X : StageData}
        {u₀ : ℝ → ℝ → ℝ² × ℝ} {g₀ : ℝ → ℝ → ℝ} {lam₀ : ℝ → ℝ},
      r₀ ≤ r → n+10 ≤ m → IsStageSetting L T₀ r₀ ρ₁ N b m G S →
      IsStageBase w L r₀ ρ₁ 𝔾 b S m G A X →
      IsGraphFamily L r₀ (Icc 0 T₀) u₀ → IsChartFamily L ρ₁ (Icc 0 T₀) b u₀ g₀ lam₀ →
      IsBoundedFamily m (fun _ ↦ G*S.ε) (Icc 0 T₀) (S.u-u₀) →
      ∀ k ≤ n, ∀ t ∈ Icc 0 T₀, ∀ s,
        ‖iteratedDeriv k (fun x ↦ (stageGeometry L b S X x (t/S.c)).1 -
          (chartGeometry L b u₀ g₀ lam₀ x t).1) s‖ ≤ C*G*S.ε := by
  have hc₀' : 0 ≤ c₀ := (abs_nonneg _).trans (hc₀ 1 le_rfl)
  obtain ⟨r,hr,_,_,hChart⟩ := unturned_chart_controls (𝔞 := 𝔞) (c₀ := c₀) h𝔾
  choose B hB hBack using fun j ↦ fast_background hT₀ hb hc₀' (j+1)
  refine ⟨r,hr,?_⟩
  intro N n
  let Q (j : ℕ) := B j + orderBound N (j+10)
  obtain ⟨M,hM,hFam⟩ := hChart Q
  refine ⟨2*orderBound M n,?_⟩
  intro r₀ G A m S X u₀ g₀ lam₀ hr₀ hm hS hX hU₀ hC₀ hDiff
  obtain ⟨hc,hc₁,he,_,hRatio,_,hLog,_,_,hePow⟩ := curve_scales hS
  have hT := hS.scale.2.2.1
  have hcT := hS.scale.2.2.2.1
  have hG := hS.logs.1
  have hεG := hS.logs.2.2.2.2.2.2
  have hεG' : 0 ≤ G*S.ε := by positivity
  have hp : S.ε^(5/4:ℝ)*G ≤ G*S.ε := by
    simpa only [mul_comm S.ε G] using mul_le_mul_of_nonneg_right hePow (zero_le_one.trans hG)
  have h1 : G*S.ε ≤ 1 := by rwa [mul_comm]
  let b₁ (τ : ℝ) := b (S.c*τ)
  let u (s τ : ℝ) := S.u s (S.c*τ)
  let g (s τ : ℝ) := S.gᵤ s (S.c*τ)
  let lam (τ : ℝ) := S.lamᵤ (S.c*τ)
  let v (s τ : ℝ) := u₀ s (S.c*τ)
  let gv (s τ : ℝ) := g₀ s (S.c*τ)
  let lv (τ : ℝ) := lam₀ (S.c*τ)
  have hmem {τ : ℝ} (hτ : τ ∈ Icc 0 S.T) : S.c*τ ∈ Icc 0 T₀ := hcT ▸ FarResidual.mul_mem hc hτ
  have hGraph : IsGraphFamily L r (Icc 0 S.T) u :=
    graph_small_mono (fun _ hτ ↦ hS.graph.1 _ (hmem hτ)) hr₀
  have hChartU : IsChartFamily L ρ₁ (Icc 0 S.T) b₁ u g lam := fun _ hτ ↦ hS.graph.2 _ (hmem hτ)
  have hBack' (j : ℕ) (_hj : j ≤ n) : IsBackgroundFamily L R 𝔞 |Real.log S.ε|⁻¹
      (coreConstant w (S.δ/S.ε)) (j+1) (Q j) (Icc 0 S.T) b₁ := by
    have H := (hBack j hc hc₁ hcT hLog (hc₀ _ hRatio)).1
    have hQ : B j ≤ Q j := le_add_of_nonneg_right (orderBound_nonneg _ _)
    exact ⟨H.slice,finite_family_mono H.jet le_rfl (fun _ _ ↦ hQ),
      finite_family_mono H.curve le_rfl (fun _ _ ↦ hQ)⟩
  have hu (j : ℕ) (hj : j ≤ n) : IsBoundedFamily (j+9) (fun _ ↦ Q j) (Icc 0 S.T) u :=
    family_rescale hT₀ hT hc hc₁ hcT (add_nonneg (hB j) (orderBound_nonneg _ _))
      (finite_family_mono hS.slow (by omega) (fun i hi ↦
        (le_orderBound N (show i ≤ j+10 by omega)).trans (le_add_of_nonneg_left (hB j))))
  have hcmp := hFam (c := S.c) (n := n) hT hLog (hc₀ _ hRatio) hGraph hChartU hBack' hu
  have hEqX : u+(X.z-u) = X.z := by abel
  have hEqV : u+(v-u) = v := by abel
  have hXnear : IsBoundedFamily (n+9) (fun _ ↦ G*S.ε) (Icc 0 S.T) (X.z-u) :=
    finite_family_mono hX.near.1 (by omega) (fun _ _ ↦ hp)
  have hVnear : IsBoundedFamily (n+9) (fun _ ↦ G*S.ε) (Icc 0 S.T) (v-u) := by
    have hd := family_rescale hT₀ hT hc hc₁ hcT hεG'
      (finite_family_mono hDiff (show n+9 ≤ m by omega) (fun _ _ ↦ le_rfl))
    apply family_of_jet
    change JetBound (n+9) (univ ×ˢ Icc 0 S.T) (fun p ↦ v p.1 p.2 - u p.1 p.2) (G*S.ε)
    simpa only [uncurry,Pi.sub_apply,neg_sub,u,v] using
      RelativePhase.jet_neg (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)) (jet_of_family hεG' hd)
  have hXC := (hcmp.2.2 hεG' h1 (hEqX.symm ▸ graph_small_mono hX.chart.1 hr₀)
    (hEqX.symm ▸ hX.chart.2) hXnear).1
  have hVC := (hcmp.2.2 hεG' h1 (hEqV.symm ▸ graph_small_mono
    (fun τ hτ ↦ hU₀ (S.c*τ) (hmem hτ)) hr₀)
    (hEqV.symm ▸ (show IsChartFamily L ρ₁ (Icc 0 S.T) b₁ v gv lv from
      fun τ hτ ↦ hC₀ (S.c*τ) (hmem hτ))) hVnear).1
  rw [hEqX] at hXC
  rw [hEqV] at hVC
  intro k hk t ht s
  let τ := t/S.c
  have hτ : τ ∈ Icc 0 S.T := FarResidual.div_mem hc (hcT.symm ▸ ht)
  have htt : S.c*τ = t := by dsimp [τ]; rw [mul_comm,div_mul_cancel₀ _ hc.ne']
  let d₁ (x : ℝ) := (chartGeometry L b₁ X.z X.g X.lam x τ).1 -
    (chartGeometry L b₁ u g lam x τ).1
  let d₂ (x : ℝ) := (chartGeometry L b₁ v gv lv x τ).1 -
    (chartGeometry L b₁ u g lam x τ).1
  have hEq : (fun x ↦ (stageGeometry L b S X x τ).1 - (chartGeometry L b u₀ g₀ lam₀ x t).1) = d₁-d₂ := by
    funext x
    have H : (chartGeometry L b₁ v gv lv x τ).1 = (chartGeometry L b u₀ g₀ lam₀ x t).1 := by
      change (b (S.c*τ)).graph (fun y ↦ (u₀ y (S.c*τ)).1) (fun y ↦ g₀ y (S.c*τ)) x = _
      rw [htt]
      rfl
    change (chartGeometry L b₁ X.z X.g X.lam x τ).1 - (chartGeometry L b u₀ g₀ lam₀ x t).1 =
      d₁ x - d₂ x
    simp only [d₁,d₂,H]
    abel
  have hd₁ : ContDiff ℝ ∞ d₁ := slice_smooth hXC.smooth hτ
  have hd₂ : ContDiff ℝ ∞ d₂ := slice_smooth hVC.smooth hτ
  rw [hEq,iteratedDeriv_sub (hd₁.contDiffAt.of_le (by simp)) (hd₂.contDiffAt.of_le (by simp))]
  have hDX : ‖iteratedDeriv k d₁ s‖ ≤ M k*(G*S.ε) :=
    slice_bound (uniqueDiffOn_Icc hT) hXC hτ hk s
  have hDV : ‖iteratedDeriv k d₂ s‖ ≤ M k*(G*S.ε) :=
    slice_bound (uniqueDiffOn_Icc hT) hVC hτ hk s
  calc
    _ ≤ M k*(G*S.ε)+M k*(G*S.ε) := (norm_sub_le _ _).trans (add_le_add hDX hDV)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right (le_orderBound M hk) hεG'
      nlinarith only [h]

end GPFilament.TerminalCurve
