/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldData
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # The constant-speed chart in background jet coordinates -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

abbrev InputJet := StateJet × BackgroundJet

def chartInput (u : InputJet) : ChartJet :=
  WithLp.toLp 2 ![(u.1.1 0) 0, (u.1.1 0) 1, (u.1.1 1) 0, (u.1.1 1) 1, u.1.2,
    ⟪u.2.1 1 0, u.2.1 0 1⟫_ℝ, ⟪u.2.1 1 0, u.2.1 0 2⟫_ℝ, ⟪u.2.1 1 1, u.2.1 0 2⟫_ℝ]

theorem chartInput_smooth : ContDiff ℝ ∞ chartInput := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 8 → ℝ)).symm.toContinuousLinearEquiv
  apply e.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  have hf (i : Fin 9) (j : Fin 2) : ContDiff ℝ ∞ (fun u : InputJet ↦ u.1.1 i j) :=
    (EuclideanSpace.proj j : ℝ² →L[ℝ] ℝ).contDiff.comp ((contDiff_apply ℝ _ i).comp contDiff_fst.fst)
  have hc (i : Fin 11) (j : Fin 6) : ContDiff ℝ ∞ (fun u : InputJet ↦ u.2.1 i j) :=
    (contDiff_apply_apply ℝ i j).comp contDiff_snd.fst
  fin_cases i
  · exact hf 0 0
  · exact hf 0 1
  · exact hf 1 0
  · exact hf 1 1
  · exact contDiff_fst.snd
  · exact (hc 1 0).inner ℝ (hc 0 1)
  · exact (hc 1 0).inner ℝ (hc 0 2)
  · exact (hc 1 1).inner ℝ (hc 0 2)


def bgChartData (b : Background) (f : ℝ → ℝ²) (β : ℝ) (s : ℝ) : ChartJet :=
  WithLp.toLp 2 ![f s 0, f s 1, deriv f s 0, deriv f s 1, β,
    ⟪deriv (deriv b.c) s, b.e₁ s⟫_ℝ, ⟪deriv (deriv b.c) s, b.e₂ s⟫_ℝ,
    frameConnection b.e₁ b.e₂ s]

theorem chartInput_eq (b : Background) (f : ℝ → ℝ²) (β δ C s : ℝ) :
    chartInput (stateJet f β s,backgroundJet b δ C s) = bgChartData b f β s := by
  simp only [chartInput,stateJet,backgroundJet,bgChartData,derivs,Matrix.cons_val_zero,
    Fin.val_zero, Fin.val_one, iteratedDeriv_zero, iteratedDeriv_one,
    frameConnection]
  rfl

theorem periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {a : ℝ → E} (h : Periodic a L) : Periodic (deriv a) L :=
  fun s ↦ (deriv_comp_add_const a L s).symm.trans
    (congrArg (fun q : ℝ → E ↦ deriv q s) (funext h))

theorem iterated_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → E} (ha : ContDiff ℝ ∞ a) (n : ℕ) : ContDiff ℝ ∞ (iteratedDeriv n a) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using ha
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv' (n := ∞)

theorem iterated_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {a : ℝ → E} (ha : Periodic a L) (n : ℕ) : Periodic (iteratedDeriv n a) L := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using ha
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact periodic_deriv ih

theorem input_smooth {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} (hf : ContDiff ℝ ∞ f) (β δ C : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ (stateJet f β s,backgroundJet b δ C s)) := by
  have hs : ContDiff ℝ ∞ (fun s ↦ stateJet f β s) :=
    (contDiff_pi.mpr fun i ↦ iterated_smooth hf (i : Fin 9)).prodMk contDiff_const
  have ht := hb.loop.framed.smooth.deriv' (n := ∞)
  have he₁ := hb.loop.framed.smooth_fst
  have he₂ := hb.loop.framed.smooth_snd
  have hbg (i : Fin 11) : ContDiff ℝ ∞ (fun s ↦ (backgroundJet b δ C s).1 i) := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j
    · exact iterated_smooth ht i
    · exact iterated_smooth he₁ i
    · exact iterated_smooth he₂ i
    · exact iterated_smooth hb.c'.smooth i
    · exact iterated_smooth hb.e₁'.smooth i
    · exact iterated_smooth hb.e₂'.smooth i
  exact hs.prodMk ((contDiff_pi.mpr hbg).prodMk contDiff_const)

theorem input_periodic {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} (hf : Periodic f L) (β δ C : ℝ) :
    Periodic (fun s ↦ (stateJet f β s,backgroundJet b δ C s)) L := by
  intro s
  apply Prod.ext
  · exact Prod.ext (funext fun i ↦ iterated_periodic hf i s) rfl
  · change backgroundJet b δ C (s+L) = backgroundJet b δ C s
    refine Prod.ext ?_ rfl
    ext i j : 2
    fin_cases j
    · exact iterated_periodic (periodic_deriv hb.loop.periodic) i s
    · exact iterated_periodic hb.loop.periodic_fst i s
    · exact iterated_periodic hb.loop.periodic_snd i s
    · exact iterated_periodic hb.c'.periodic i s
    · exact iterated_periodic hb.e₁'.periodic i s
    · exact iterated_periodic hb.e₂'.periodic i s

theorem graph_smooth {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (b.graph f g) := by
  have ht := hb.loop.framed.smooth.deriv' (n := ∞)
  have h1 := hb.loop.framed.smooth_fst
  have h2 := hb.loop.framed.smooth_snd
  exact (((hb.loop.framed.smooth.add (hg.smul ht)).add
    (((EuclideanSpace.proj 0 : ℝ² →L[ℝ] ℝ).contDiff.comp hf).smul h1)).add
    (((EuclideanSpace.proj 1 : ℝ² →L[ℝ] ℝ).contDiff.comp hf).smul h2))

theorem graph_periodic {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} (hf : Periodic f L) (hg : Periodic g L) :
    Periodic (b.graph f g) L := by
  intro s
  unfold Background.graph
  rw [hb.loop.periodic s,hg s,periodic_deriv hb.loop.periodic s,hf s,
    hb.loop.periodic_fst s,hb.loop.periodic_snd s]

def tangentCoeff (u : ChartJet) (g' : ℝ) : ℝ := 1 + g' - u 5 * u 0 - u 6 * u 1

set_option maxHeartbeats 600000 in
theorem graph_velocity {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} {s d β : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : HasDerivAt g d s) :
    let u := bgChartData b f β s
    deriv (b.graph f g) s = tangentCoeff u d • deriv b.c s +
      (chartNormal u (g s)).1 • b.e₁ s + (chartNormal u (g s)).2 • b.e₂ s := by
  dsimp only
  let h := hb.loop.framed
  let τ := deriv b.c
  let κ (i : Fin 2) := normalCurvature 1 b.c b.e₁ b.e₂ s i
  have ht : framedTangent 1 b.c s = τ s := by simp [framedTangent,τ]
  have hκ1 : κ 0 = ⟪deriv τ s,b.e₁ s⟫_ℝ := by simp [κ,normalCurvature,τ]
  have hκ2 : κ 1 = ⟪deriv τ s,b.e₂ s⟫_ℝ := by simp [κ,normalCurvature,τ]
  have hs : ∀ r, ⟪τ r,τ r⟫_ℝ = 1 := fun r ↦ by
    rw [real_inner_self_eq_norm_sq, h.speed r,one_pow]
  have ht_smooth := h.smooth.deriv' (n := ∞)
  have he := deriv_inner_of_const (a := τ) (b := τ) (ht_smooth.differentiable (by simp))
    (ht_smooth.differentiable (by simp)) hs s
  have horth : ⟪deriv τ s,τ s⟫_ℝ = 0 := by
    have hh : ⟪τ s,deriv τ s⟫_ℝ = ⟪deriv τ s,τ s⟫_ℝ := real_inner_comm _ _
    linarith only [he,hh]
  have hτ : deriv τ s = κ 0 • b.e₁ s + κ 1 • b.e₂ s := by
    rw [hκ1,hκ2]
    simpa only [ht,horth,zero_smul,zero_add] using (h.expand s (deriv τ s)).symm
  have hframes := h.frame_derivatives s
  rw [ht, one_mul, one_mul] at hframes
  let F (i : Fin 2) := (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ)
  have hF (i : Fin 2) : HasDerivAt (fun r ↦ f r i) (deriv f s i) s :=
    (F i).hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt
  have Hc : HasDerivAt b.c (τ s) s := (h.smooth.differentiable (by simp) s).hasDerivAt
  have Hτ : HasDerivAt τ (deriv τ s) s := (ht_smooth.differentiable (by simp) s).hasDerivAt
  have H1 : HasDerivAt b.e₁ (deriv b.e₁ s) s := (h.smooth_fst.differentiable (by simp) s).hasDerivAt
  have H2 : HasDerivAt b.e₂ (deriv b.e₂ s) s := (h.smooth_snd.differentiable (by simp) s).hasDerivAt
  have H : HasDerivAt (b.graph f g)
      (τ s + (d • τ s + g s • deriv τ s) +
        (deriv f s 0 • b.e₁ s + f s 0 • deriv b.e₁ s) +
        (deriv f s 1 • b.e₂ s + f s 1 • deriv b.e₂ s)) s := by
    convert ((Hc.add (hg.smul Hτ)).add ((hF 0).smul H1)).add ((hF 1).smul H2) using 1
    · rfl
    · abel
  rw [H.deriv,hτ,hframes.1,hframes.2]
  let a := frameConnection b.e₁ b.e₂ s
  change _ = (1 + d - ⟪deriv τ s,b.e₁ s⟫_ℝ * f s 0 - ⟪deriv τ s,b.e₂ s⟫_ℝ * f s 1) • τ s +
    (deriv f s 0 - a * f s 1 + ⟪deriv τ s,b.e₁ s⟫_ℝ * g s) • b.e₁ s +
    (deriv f s 1 + a * f s 0 + ⟪deriv τ s,b.e₂ s⟫_ℝ * g s) • b.e₂ s
  rw [← hκ1,← hκ2]
  change τ s + (d • τ s + g s • (κ 0 • b.e₁ s + κ 1 • b.e₂ s)) +
    (deriv f s 0 • b.e₁ s + f s 0 • ((-κ 0) • τ s + a • b.e₂ s)) +
    (deriv f s 1 • b.e₂ s + f s 1 • ((-κ 1) • τ s - a • b.e₁ s)) = _
  module

theorem graph_speed_sq {L 𝔞 : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    {f : ℝ → ℝ²} {g : ℝ → ℝ} {s d β : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : HasDerivAt g d s) :
    let u := bgChartData b f β s
    ‖deriv (b.graph f g) s‖ ^ 2 = tangentCoeff u d ^ 2 +
      ((chartNormal u (g s)).1 ^ 2 + (chartNormal u (g s)).2 ^ 2) := by
  dsimp only
  let h := hb.loop.framed
  let v : Fin 3 → ℝ := ![tangentCoeff (bgChartData b f β s) d,
    (chartNormal (bgChartData b f β s) (g s)).1, (chartNormal (bgChartData b f β s) (g s)).2]
  have he : deriv (b.graph f g) s = ∑ i, v i • h.basis s i := by
    rw [graph_velocity hb hf hg (β := β),Fin.sum_univ_three]
    simp [v,h.basis_coe,framedTangent]
  have hre : (h.basis s).repr (deriv (b.graph f g) s) = WithLp.toLp 2 v := by
    rw [he]
    have e := (h.basis s).sum_repr_symm (WithLp.toLp 2 v)
    exact (congrArg (h.basis s).repr e).trans ((h.basis s).repr.apply_symm_apply _)
  rw [← (h.basis s).repr.norm_map, hre, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = v 0 ^ 2 + (v 1 ^ 2 + v 2 ^ 2)
  ring

end GPFilament.FieldChart

end
