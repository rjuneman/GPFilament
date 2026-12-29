/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CurveExistenceRecovery

/-! # Smooth chart recovery on a fixed low ball -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.LinearInverse

open CurveMap CurveExistence FieldMaps FieldRecovery FieldChart

variable {L T R ρ ρ₁ 𝔞 : ℝ} [Fact (0 < L)]

/-- The recovered chart is smooth for every graph in a common low ball. -/
theorem recover_graph_path (hT : 0 < T) (hR : 0 < R) (hρ : 0 < ρ) (hρ₁ : 0 < ρ₁)
    {b : ℝ → Background} (hb : IsBackgroundPath L T R 𝔞 0 0 b) :
    ∃ r > 0, ∀ z : graphSpace L T, graphSeminorm Fact.out hT 0 z ≤ r →
      ∃ g lam, IsGraphPath L T ρ ρ₁ b (fun s t ↦ graphOf z t s) (meanOf z) g lam := by
  obtain ⟨r₀,_,σ,hσ,K,⟨S⟩⟩ := FieldRecovery.exists_solver L (show 0 < R+1 by positivity)
  let ε := min ρ (min (σ/2) (ρ₁/(2*(1+|K|))))
  have hε : 0 < ε := lt_min hρ (lt_min (half_pos hσ) (div_pos hρ₁ (by positivity)))
  have hερ : ε ≤ ρ := min_le_left _ _
  have hεσ : ε ≤ σ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hKε : K * ε < ρ₁ := by
    have H := (le_div_iff₀ (by positivity : 0 < 2*(1+|K|))).mp
      (show ε ≤ ρ₁/(2*(1+|K|)) from (min_le_right _ _).trans (min_le_right _ _))
    nlinarith only [H,hε,mul_le_mul_of_nonneg_right (le_abs_self K) hε.le,
      mul_nonneg (abs_nonneg K) hε.le]
  obtain ⟨r, hr, _, hsmall⟩ := graph_small (L := L) Fact.out hT hε
  refine ⟨r,hr,fun z hz ↦ ?_⟩
  let x := inputPath hT hb 0 0 z
  have hc (t : ℝ) (ht : t ∈ Icc 0 T) : circleAt x t ∈ recoveryClosed L σ R := by
    obtain ⟨hf,hβ⟩ := hsmall z (hz.trans (by linarith)) t
    exact recovery_input_closed hT hb z ht
      (fun s ↦ (by simpa only [iteratedDeriv_zero] using hf s 0 (by decide) : ‖graphOf z t s‖ < ε).le.trans hεσ)
      (fun s ↦ (by simpa only [iteratedDeriv_one] using hf s 1 (by decide) : ‖deriv (graphOf z t) s‖ < ε).le.trans hεσ)
      (hβ.le.trans hεσ)
  let value (s t : ℝ) := recoveryModel.symm (recoveryMap S (circleAt x t) (s : AddCircle L))
  let g (s t : ℝ) := (value s t).1
  let lam (t : ℝ) := 1 + (value 0 t).2.1
  have hv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ value p.1 p.2) (timeSlab T) :=
    recoveryModel.symm.contDiff.comp_contDiffOn
      (smooth_eval_circle (z := x) hT (recoveryMap_smooth S) (recoveryMap_equivariant S)
        (fun t ht ↦ recoveryClosed_subset hσ (hc t ht)))
  have he (t : ℝ) (ht : t ∈ Icc 0 T) (s : ℝ) :
      let u := input L (b t) (graphOf z t) (meanOf z t) 0 0
      let g' (s : ℝ) := S.graph (read L u) (s : AddCircle L)
      value s t = (g' s,S.speed (read L u)-1,(b t).graph (graphOf z t) g' s - (b t).c s) := by
    dsimp only [value,x]
    rw [recovery_eval S hT hb z ht s,ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨g,lam,⟨?_,fun t ht ↦ ?_,fun t _ ↦ ?_⟩⟩
  · have H0 : MapsTo (fun p : ℝ×ℝ ↦ ((0:ℝ),p.2)) (timeSlab T) (timeSlab T) :=
      fun _ hx ↦ ⟨mem_univ _,hx.2⟩
    have Hb := hv.comp (contDiff_const.prodMk contDiff_snd).contDiffOn H0
    have hZ := split.contDiff.comp_contDiffOn (pathSpace.smooth z.1)
    have hμ := hZ.snd.comp (contDiff_const.prodMk contDiff_snd).contDiffOn H0
    exact hZ.fst.prodMk (hμ.prodMk (hv.fst.prodMk (contDiffOn_const.add Hb.snd.fst)))
  · let u := input L (b t) (graphOf z t) (meanOf z t) 0 0
    have hg : (g · t) = fun s : ℝ ↦ S.graph (read L u) (s : AddCircle L) :=
      funext fun s ↦ congrArg Prod.fst (he t ht s)
    have hl : lam t = S.speed (read L u) := by
      have H := congrArg (fun y : Recovery ↦ y.2.1) (he t ht 0)
      change (value 0 t).2.1 = S.speed (read L u)-1 at H
      dsimp only [lam]
      rw [H]
      ring
    obtain ⟨hf,hβ⟩ := hsmall z (hz.trans (by linarith)) t
    have hu : read L u ∈ chartDomain L σ (R+1) := by
      have H := recoveryClosed_subset hσ (hc t ht)
      change read L (decodeCircle (circleAt x t)) ∈ chartDomain L σ (R+1) at H
      rw [show x = inputPath hT hb 0 0 z from rfl,inputCircle_decode hT hb 0 0 z ht] at H
      exact H
    rw [hg,hl]
    exact (recovered_chart L S (hb.slice t ht).1 (graphOf_smooth z t).smooth
      (graphOf_smooth z t).periodic
      (fun s ↦ by simpa only [iteratedDeriv_zero] using hf s 0 (by decide))
      (fun s ↦ by simpa only [iteratedDeriv_one] using hf s 1 (by decide)) hβ hKε hu).1
  · obtain ⟨hf,hβ⟩ := hsmall z (hz.trans (by linarith)) t
    exact ⟨fun s i hi ↦ (hf s i hi).trans_le hερ,hβ.trans_le hερ⟩

end GPFilament.LinearInverse

end
