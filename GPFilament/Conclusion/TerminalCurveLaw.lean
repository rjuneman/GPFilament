/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Conclusion.StageTerminal
import GPFilament.Approximation.CycleChart
import GPFilament.Approximation.CycleGeometry
import GPFilament.Approximation.MotionFamilyBackground
import GPFilament.Curve.CurveExistenceGeometry

/-! # The unforced chart equation and the refined law -/

@[expose] public noncomputable section

open Set Function ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace GPFilament

open CurveExistence MotionTaylor PhaseKernel ChartForcing FieldRecovery

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "State" => ℝ² × ℝ

namespace TerminalCurve

theorem bounded_periodic_state {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {u : ℝ → ℝ → State} (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T))
    (hP : ∀ t ∈ Icc 0 T, Periodic (u · t) L) (n : ℕ) :
    ∃ B ≥ 0, IsBoundedFamily n (fun _ ↦ B) (Icc 0 T) u := by
  let V := (univ : Set ℝ) ×ˢ Icc 0 T
  have hv := uniqueDiffOn_Icc hT
  have hV : UniqueDiffOn ℝ V := uniqueDiffOn_univ.prod hv
  have hc (j : ℕ) : ContinuousOn (iteratedFDerivWithin ℝ j (uncurry u) V) V :=
    hu.continuousOn_iteratedFDerivWithin (by simp) hV
  have h (i : Fin (n+1)) : ∃ B ≥ 0, ∀ x ∈ V, ‖iteratedFDerivWithin ℝ i (uncurry u) V x‖ ≤ B := by
    obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image
      ((hc i).norm.mono (show Icc 0 L ×ˢ Icc 0 T ⊆ V from fun _ hp ↦ ⟨mem_univ _,hp.2⟩))
    refine ⟨max 0 B,le_max_left _ _,fun q hq ↦ ?_⟩
    exact MotionFamily.period_extend (hc i) (MotionFamily.periodic_jointJet hv hu hP i)
      (fun s hs t ht ↦ (hB ⟨(s,t),⟨hs,ht⟩,rfl⟩).trans (le_max_right _ _)) q hq
  choose B hB hbound using h
  refine ⟨∑ i, B i,Finset.sum_nonneg fun i _ ↦ hB i,hu,?_⟩
  intro j hj q hq
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (hbound i q hq).trans (Finset.single_le_sum (fun i _ ↦ hB i) (Finset.mem_univ _))

theorem chart_graph_path {L T R 𝔞 α d ρ₁ r : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {b : ℝ → Background} (hb : IsBackgroundPath L T R 𝔞 α d b)
    {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T))
    (hG : IsGraphFamily L r (Icc 0 T) u) (hC : IsChartFamily L ρ₁ (Icc 0 T) b u g lam)
    (hGeom : ContDiffOn ℝ ∞ (uncurry (chartGeometry L b u g lam)) (univ ×ˢ Icc 0 T)) :
    IsGraphPath L T r ρ₁ b (fun s t ↦ (u s t).1) (fun t ↦ (u 0 t).2) g lam := by
  let V : Set (ℝ × ℝ) := univ ×ˢ Icc 0 T
  have hc : ContDiffOn ℝ ∞ (uncurry (fun s t ↦ (b t).c s)) V := hb.smooth.fst
  have hd := contDiffOn_deriv hT hc
  have hg : ContDiffOn ℝ ∞ (uncurry g) V := by
    refine ((hGeom.fst.sub hc).inner ℝ hd).congr ?_
    rintro ⟨s,t⟩ hp
    have H := (hb.slice t hp.2).1.loop.framed
    have he₁ := H.inner_tangent_fst s
    have he₂ := H.inner_tangent_snd s
    simp only [framedTangent,inv_one,one_smul] at he₁ he₂
    symm
    change ⟪(b t).graph (fun x ↦ (u x t).1) (g · t) s - (b t).c s,deriv (b t).c s⟫_ℝ = g s t
    rw [real_inner_comm]
    unfold Background.graph
    rw [show (b t).c s + g s t • deriv (b t).c s + (u s t).1 0 • (b t).e₁ s +
          (u s t).1 1 • (b t).e₂ s - (b t).c s =
        g s t • deriv (b t).c s + (u s t).1 0 • (b t).e₁ s +
          (u s t).1 1 • (b t).e₂ s by abel]
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,H.speed,one_pow,mul_one,
      he₁,he₂,mul_zero,add_zero]
  have hβ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (u 0 p.2).2) V :=
    hu.snd.comp (contDiff_const.prodMk contDiff_snd).contDiffOn (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
  refine ⟨hu.fst.prodMk (hβ.prodMk (hg.prodMk hGeom.snd.snd)),hC,fun t ht ↦ ?_⟩
  simpa only [one_smul,one_mul] using
    state_small hu (fun t ht ↦ (hG t ht).2.2) 1 (by norm_num) ht

theorem graph_equation_of_defect {L T α d r : ℝ} [Fact (0 < L)] (hT : 0 < T)
    {𝔾 : C(AddCircle L, StateJet × BackgroundJet) → C(AddCircle L, State)}
    {b : ℝ → Background} {u : ℝ → ℝ → State} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (univ ×ˢ Icc 0 T))
    (hG : IsGraphFamily L r (Icc 0 T) u)
    (hDef : ∀ s, ∀ t ∈ Icc 0 T, chartDefect L 1 α d T 𝔾 b u g lam 0 s t = 0) :
    SolvesGraphEquation T α d b 𝔾 (fun s t ↦ (u s t).1) (fun t ↦ (u 0 t).2) := by
  intro t ht
  let f (s τ : ℝ) := (u s τ).1
  let β (τ : ℝ) := (u 0 τ).2
  have hP (τ : ℝ) (hτ : τ ∈ Icc 0 T) : Periodic (f · τ) L :=
    fun s ↦ congrArg Prod.fst ((hG τ hτ).1 s)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Icc 0 T) := hu.fst
  have hRate := CurveExistence.timeSlice_derivative_smooth hT hf hP ht
  apply ContinuousMap.ext
  intro x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep x
  rw [toCircle_apply (hRate.smooth.continuous.prodMk continuous_const)
    (fun s ↦ Prod.ext (hRate.periodic s) rfl)]
  have hF (Γ : ℝ → ℝ³) : chartForcing L (lam t) (b t) Γ 0 s = 0 := by
    have H : ∀ x, constantSpeedLift L (lam t) Γ 0 x = 0 := by
      intro x
      simp [constantSpeedLift,liftComponent,meanPrimitive,circleMean]
    simp [chartForcing,H,circleMean]
  have hgrad (x : ℝ³) : gradient (fun _ : ℝ³ ↦ (0:ℝ)) x = 0 := gradient_const x 0
  have h := hDef s t ht
  unfold chartDefect at h
  simp only [inv_one,one_smul,one_mul,Pi.zero_apply,mul_zero,phaseForcing,hgrad,inner_zero_left,
    zero_smul,sub_zero] at h
  rw [show (fun _ : ℝ ↦ (0:ℝ³)) = 0 from rfl, hF,sub_zero] at h
  have hfst := GPFilament.Cycle.physicalRate_map (c := 1) hT ht hu s (fst ℝ ℝ² ℝ)
  have hsnd := GPFilament.Cycle.physicalRate_map (c := 1) hT ht hu s (snd ℝ ℝ² ℝ)
  simp only [GPFilament.Cycle.physicalRate,inv_one,one_smul] at hfst hsnd
  change derivWithin (f s) (Icc 0 T) t = (derivWithin (u s) (Icc 0 T) t).1 at hfst
  change derivWithin (fun τ ↦ (u s τ).2) (Icc 0 T) t = (derivWithin (u s) (Icc 0 T) t).2 at hsnd
  have hβ : derivWithin (fun τ ↦ (u s τ).2) (Icc 0 T) t = derivWithin β (Icc 0 T) t :=
    derivWithin_congr (fun τ hτ ↦ (hG τ hτ).2.1 s) ((hG t ht).2.1 s)
  have hRateEq : outputRate T f β t s = derivWithin (u s) (Icc 0 T) t :=
    Prod.ext hfst (hβ.symm.trans hsnd)
  rw [hRateEq]
  exact sub_eq_zero.mp h

end TerminalCurve

end GPFilament
