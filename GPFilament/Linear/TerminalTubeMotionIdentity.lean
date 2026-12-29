/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeTangent
public import GPFilament.Approximation.StageData
public import GPFilament.Approximation.ModulationForcing
import GPFilament.Approximation.ChartForcingInputs
import GPFilament.Approximation.ChartVelocityNormal
import GPFilament.Approximation.ModulationTime
import GPFilament.Approximation.ModulationBounds
import GPFilament.Basic.Flow

/-! # The full chart motion of the last stage in physical time -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.TerminalTube

open PhaseKernel ModulationTime ChartMotion ChartForcing ChartVelocityData

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1600000 in
theorem stage_motion_full {L R ρ ρ₁ : ℝ} [Fact (0 < L)]
    {U : Set C(AddCircle L, StateJet × BackgroundJet)}
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, ℝ² × ℝ)}
    (h𝔾 : IsFieldMap L R ρ ρ₁ U 𝔾) :
    ∃ r > 0, ∀ {w : ℝ → ℝ} {S : StageSetting} {X : StageData} {T₀ 𝔞 r₀ A G : ℝ}
      {m j : ℕ} {M : ℕ → ℝ} {m₀ : ℝ} {b : ℝ → Background} {N : ℕ → ℝ},
      r₀ ≤ r → IsStageSetting L T₀ r₀ ρ₁ N b m G S →
      IsStageBase w L r₀ ρ₁ 𝔾 b S m G A X → 0 < S.c → 0 < T₀ →
      IsBackgroundPath L T₀ R 𝔞 |Real.log S.ε|⁻¹ (coreConstant w (S.δ/S.ε)) b →
      IsTubeFamily L j M m₀ (Icc 0 S.T) X.lam
        (fun s t ↦ (stageGeometry L b S X s t).1)
        (fun s t ↦ (stageGeometry L b S X s t).2.1)
        (fun s t ↦ (stageGeometry L b S X s t).2.2) →
      let γ (s t : ℝ) := (stageGeometry L b S X s (t/S.c)).1
      let F (s t : ℝ) := S.r s t + X.D s (t/S.c)
      let Y (s t : ℝ) := normalGradient (X.lam (t/S.c)) (γ · t)
        (fun x ↦ 2 * |Real.log S.ε|⁻¹ * X.α x (t/S.c)) s
      ∃ θ : ℝ → ℝ → ℝ, ∀ t ∈ Icc 0 T₀,
        (b t).IsChartVariation L (fun s ↦ (X.z s (t/S.c)).1) (fun s ↦ X.g s (t/S.c))
          (fun s ↦ (F s t).1) (F 0 t).2 (θ · t) ∧
        ∀ s, derivWithin (γ s) (Icc 0 T₀) t =
          constantSpeedLift L (X.lam (t/S.c)) (γ · t) (fun s ↦
            loopVelocity L |Real.log S.ε|⁻¹ (coreConstant w (S.δ/S.ε)) (X.lam (t/S.c))
              (γ · t) s + Y s t) s + (b t).variation (fun s ↦ (F s t).1) (θ · t) s := by
  obtain ⟨r, hr, _, hP⟩ := perturbed_graph_motion h𝔾
  refine ⟨r,hr,?_⟩
  intro w S X T₀ 𝔞 r₀ A G m j M m₀ b N hr₀ hS hX hc hT₀ hB hF γ F Y
  have hcT := hS.scale.2.2.2.1
  let c := S.c
  let δ := |Real.log S.ε|⁻¹
  let d := coreConstant w (S.δ/S.ε)
  let z (s t : ℝ) := X.z s (t/c)
  let f (s t : ℝ) := (z s t).1
  let β (t : ℝ) := (z 0 t).2
  let g (s t : ℝ) := X.g s (t/c)
  let ell (t : ℝ) := X.lam (t/c)
  let Γ (s t : ℝ) := (b t).graph (f · t) (g · t) s
  have hdiv (t : ℝ) : S.c * (t / S.c) = t := mul_div_cancel₀ _ hc.ne'
  have ht' {t : ℝ} (ht : t ∈ Icc 0 T₀) : t/c ∈ Icc 0 S.T := div_mem hc hcT ht
  have he : Γ = γ := by
    funext s t
    change (b t).graph (f · t) (g · t) s = (b (S.c * (t/S.c))).graph (f · t) (g · t) s
    rw [hdiv]
  have hΓ := smooth_div hc hcT hF.curve.smooth
  have hΓ' : ContDiffOn ℝ ∞ (uncurry Γ) ((univ ×ˢ Icc 0 T₀)) := he.symm ▸ hΓ
  have hz₀ : ContDiffOn ℝ ∞ (uncurry X.z) ((univ ×ˢ Icc 0 S.T)) := by
    have H := hX.near.1.smooth.add (smooth_mul hc hcT hS.slow.smooth)
    exact H.congr (fun _ _ ↦ (sub_add_cancel _ _).symm)
  have hz := smooth_div hc hcT hz₀
  have hΓs (t : ℝ) (ht : t ∈ Icc 0 T₀) : IsSmoothPeriodic L (Γ · t) :=
    ⟨space_slice hΓ' ht, he.symm ▸ (hF.periodic _ (ht' ht)).1⟩
  have hC : IsChartFamily L ρ₁ (Icc 0 T₀) b z g ell := by
    intro t ht
    simpa only [hdiv] using hX.chart.2 (t / S.c) (ht' ht)
  have hG : IsGraphFamily L r (Icc 0 T₀) z :=
    graph_small_mono (fun _ ht ↦ hX.chart.1 _ (ht' ht)) hr₀
  have hsm (t : ℝ) (ht : t ∈ Icc 0 T₀) := graph_path_small hz hG ht
  have hbg : ContDiffOn ℝ ∞ (uncurry fun s t ↦ (b t).c s) ((univ ×ˢ Icc 0 T₀)) := hB.smooth.fst
  have hg : ContDiffOn ℝ ∞ (uncurry g) ((univ ×ˢ Icc 0 T₀)) := by
    refine ((hΓ'.sub hbg).inner ℝ (contDiffOn_deriv hT₀ hbg)).congr ?_
    rintro ⟨s,t⟩ hp
    have H := (hB.slice t hp.2).1.loop.framed
    have he₁ := H.inner_tangent_fst s
    have he₂ := H.inner_tangent_snd s
    simp only [framedTangent, inv_one, one_smul] at he₁ he₂
    symm
    change ⟪(b t).graph (f · t) (g · t) s - (b t).c s, deriv (b t).c s⟫_ℝ = g s t
    rw [real_inner_comm]
    unfold Background.graph
    rw [show (b t).c s + g s t • deriv (b t).c s + f s t 0 • (b t).e₁ s +
          f s t 1 • (b t).e₂ s - (b t).c s =
        g s t • deriv (b t).c s + f s t 0 • (b t).e₁ s + f s t 1 • (b t).e₂ s by abel]
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,H.speed,one_pow,mul_one,
      he₁,he₂,mul_zero,add_zero]
  have hEll : ContDiffOn ℝ ∞ (uncurry fun (_ : ℝ) t ↦ ell t) ((univ ×ˢ Icc 0 T₀)) := by
    let h (p : ℝ × ℝ) := deriv (Γ · p.2) 0
    have hh : ContDiffOn ℝ ∞ h ((univ ×ˢ Icc 0 T₀)) :=
      (contDiffOn_deriv hT₀ hΓ').comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
    have hspeed (p : ℝ × ℝ) (hp : p ∈ (univ ×ˢ Icc 0 T₀)) : ‖h p‖ = ell p.2 := by
      change ‖deriv (Γ · p.2) 0‖ = _
      rw [he]
      exact (hF.framed _ (ht' hp.2)).speed 0
    exact (hh.norm ℝ fun p hp ↦ norm_ne_zero_iff.mp
      ((hspeed p hp).trans_ne (hF.framed _ (ht' hp.2)).pos.ne')).congr
        (fun p hp ↦ (hspeed p hp).symm)
  have hPath : IsGraphPath L T₀ r ρ₁ b f β g ell := by
    have hβ : ContDiffOn ℝ ∞ (uncurry fun (_ : ℝ) t ↦ β t) ((univ ×ˢ Icc 0 T₀)) :=
      hz.snd.comp (contDiff_const.prodMk contDiff_snd).contDiffOn (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
    exact ⟨hz.fst.prodMk (hβ.prodMk (hg.prodMk hEll)),hC,hsm⟩
  have hY (t : ℝ) (ht : t ∈ Icc 0 T₀) :
      IsSmoothPeriodic L (Y · t) ∧ ∀ s, ⟪deriv (Γ · t) s,Y s t⟫_ℝ = 0 := by
    have hα : ContDiff ℝ ∞ (fun x ↦ 2 * δ * X.α x (t/c)) :=
      (contDiff_const (c := 2 * δ)).mul (space_slice hX.outer.1.1 (ht' ht))
    rw [he]
    exact ⟨normalGradient_smooth (he ▸ hΓs t ht) hα,
      fun s ↦ normalGradient_orthogonal (hF.framed _ (ht' ht)) _ s⟩
  have hRest (t : ℝ) (ht : t ∈ Icc 0 T₀) :
      IsSmoothPeriodic L (F · t) ∧ ∀ s, (F s t).2 = (F 0 t).2 := by
    refine ⟨⟨(space_slice hS.forcing.1.smooth ht).add (space_slice hX.rest.1.smooth (ht' ht)),
      (hS.forcing.2 t ht).1.add ((hX.rest.2 _ (ht' ht)).1)⟩, ?_⟩
    intro s
    change (S.r s t).2 + (X.D s (t/c)).2 = (S.r 0 t).2 + (X.D 0 (t/c)).2
    rw [(hS.forcing.2 t ht).2 s, (hX.rest.2 _ (ht' ht)).2.1 s]
  have hEq (t : ℝ) (ht : t ∈ Icc 0 T₀) :
      toCircle L (fun s ↦ (derivWithin (f s) (Icc 0 T₀) t, derivWithin β (Icc 0 T₀) t)) =
        𝔾 (toCircle L fun s ↦ (stateJet (f · t) (β t) s, backgroundJet (b t) δ d s)) +
          toCircle L (chartForcing L (ell t) (b t) (Γ · t) (Y · t)) + toCircle L (F · t) := by
    let a (s : ℝ) := 𝔾 (toCircle L fun s ↦
      (stateJet (f · t) (β t) s, backgroundJet (b t) δ d s)) (s : AddCircle L)
    let v := chartForcing L (ell t) (b t) (Γ · t) (Y · t)
    have hv : IsSmoothPeriodic L v := forcing_smooth_periodic (lam := ell t) (hB.slice t ht).1 (hΓs t ht) (hY t ht).1
    have haC : Continuous a := Continuous.comp (ContinuousMap.continuous _)
      (AddCircle.continuous_mk' L)
    have haP : Periodic a L := fun s ↦ by
      change 𝔾 _ ((s + L : ℝ) : AddCircle L) = _
      rw [AddCircle.coe_add_period]
    let p (s : ℝ) := (derivWithin (f s) (Icc 0 T₀) t, derivWithin β (Icc 0 T₀) t)
    have hp (s : ℝ) : p s = a s + v s + F s t := by
      have hs := ((time_slice hz s).differentiableOn (by simp) _ ht).hasDerivWithinAt
      have hβeq : EqOn β (fun u ↦ (z s u).2) (Icc 0 T₀) :=
        fun u hu ↦ ((hG u hu).2.1 s).symm
      change (derivWithin (f s) (Icc 0 T₀) t, derivWithin β (Icc 0 T₀) t) = _
      rw [derivWithin_congr hβeq (hβeq ht)]
      have hfst := (ContinuousLinearMap.fst ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt t hs
      have hsnd := (ContinuousLinearMap.snd ℝ ℝ² ℝ).hasFDerivAt.comp_hasDerivWithinAt t hs
      rw [show derivWithin (f s) (Icc 0 T₀) t = _ from hfst.derivWithin (uniqueDiffOn_Icc hT₀ _ ht),
        show derivWithin (fun u ↦ (z s u).2) (Icc 0 T₀) t = _ from
          hsnd.derivWithin (uniqueDiffOn_Icc hT₀ _ ht)]
      change derivWithin (z s) (Icc 0 T₀) t = _
      have hRate := rate_div hc hT₀ hcT (ht' ht)
        ((time_slice hz₀ s).differentiableOn (by simp) _ (ht' ht))
      rw [hdiv] at hRate
      rw [show derivWithin (z s) (Icc 0 T₀) t = _ from hRate]
      have hFdef := (hX.rest.2 (t/S.c) (ht' ht)).2.2 s
      change chartDefect L S.c δ d S.T 𝔾 b X.z X.g X.lam X.α s (t/S.c) =
        S.r s (S.c * (t/S.c)) + (X.D s (t/S.c)) at hFdef
      unfold chartDefect at hFdef
      simp only [hdiv] at hFdef
      change c⁻¹ • derivWithin (X.z s) (Icc 0 S.T) (t/c) - a s -
        phaseForcing L (ell t) (b t) (Γ · t) (fun x ↦ 2 * δ * X.α x (t/c)) s = F s t at hFdef
      have hvEq : phaseForcing L (ell t) (b t) (Γ · t) (fun x ↦ 2 * δ * X.α x (t/c)) s = v s := by
        change chartForcing L (ell t) (b t) (Γ · t)
          (normalGradient (ell t) (Γ · t) (fun x ↦ 2 * δ * X.α x (t/c))) s =
          chartForcing L (ell t) (b t) (Γ · t)
            (normalGradient (ell t) (γ · t) (fun x ↦ 2 * δ * X.α x (t/c))) s
        rw [he]
      rw [hvEq] at hFdef
      rw [← hFdef]
      abel
    have hpC : Continuous p := (continuous_congr hp).mpr
      ((haC.add hv.smooth.continuous).add (hRest t ht).1.smooth.continuous)
    have hpP : Periodic p L := fun s ↦ by
      have hvP : v (s+L) = v s := hv.periodic s
      have hFP : F (s+L) t = F s t := (hRest t ht).1.periodic s
      rw [hp,hp,haP s,hvP,hFP]
    apply ContinuousMap.ext
    intro x
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    change toCircle L p (s : AddCircle L) = a s + toCircle L v (s : AddCircle L) +
      toCircle L (F · t) (s : AddCircle L)
    rw [toCircle_apply hpC hpP,toCircle_apply hv.smooth.continuous hv.periodic,
      toCircle_apply (hRest t ht).1.smooth.continuous (hRest t ht).1.periodic,hp]
  obtain ⟨_, θ, hθ⟩ := hP hT₀ hB hPath hY hRest hEq
  exact ⟨θ, he ▸ hθ⟩

end GPFilament.TerminalTube
