/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.FieldChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Uniform control and the positive speed branch for small graphs -/

@[expose] public noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology ContDiff InnerProductSpace Matrix Interval

namespace GPFilament.FieldChart

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem background_coord_bound {b : Background} {R δ C s : ℝ} (hb : ‖backgroundJet b δ C s‖ < R)
    (i : Fin 11) (j : Fin 6) : ‖(backgroundJet b δ C s).1 i j‖ < R := by
  let z := backgroundJet b δ C s
  exact ((norm_le_pi_norm (z.1 i) j).trans ((norm_le_pi_norm z.1 i).trans (le_max_left _ _))).trans_lt hb

private theorem abs_inner_le_of_norm {v w : ℝ³} {R : ℝ} (hv : ‖v‖ ≤ R) (hw : ‖w‖ = 1) :
    |⟪v,w⟫_ℝ| ≤ R := by
  have h := norm_inner_le_norm (𝕜 := ℝ) v w
  rw [Real.norm_eq_abs,hw,mul_one] at h
  exact h.trans hv

theorem chart_high_bound {L R 𝔞 δ C : ℝ} {b : Background} (hb : b.IsSmooth L 𝔞)
    (hB : b.IsBounded L R δ C) (f : ℝ → ℝ²) (β s : ℝ) :
    ∀ i : Fin 8, 5 ≤ i.val → |bgChartData b f β s i| ≤ R := by
  have hn₁ : ‖b.e₁ s‖ = 1 := (hb.loop.framed.orthonormal s).norm_eq_one 0
  have hn₂ : ‖b.e₂ s‖ = 1 := (hb.loop.framed.orthonormal s).norm_eq_one 1
  have hτ : ‖deriv (deriv b.c) s‖ ≤ R := by
    simpa only [backgroundJet,Fin.val_one,iteratedDeriv_one,Matrix.cons_val_zero] using
      (background_coord_bound (hB.1 s) 1 0).le
  have he : ‖deriv b.e₁ s‖ ≤ R := by
    have he := (background_coord_bound (hB.1 s) 1 1).le
    simpa only [backgroundJet,Fin.val_one,iteratedDeriv_one,Matrix.cons_val_one,Matrix.cons_val_zero] using he
  intro i hi
  fin_cases i
  all_goals dsimp at hi
  any_goals omega
  · exact abs_inner_le_of_norm hτ hn₁
  · exact abs_inner_le_of_norm hτ hn₂
  · exact abs_inner_le_of_norm he hn₂

theorem chart_low_bound {ε : ℝ} {b : Background} {f : ℝ → ℝ²} {β s : ℝ}
    (h₀ : ‖f s‖ ≤ ε) (h₁ : ‖deriv f s‖ ≤ ε) (hβ : |β| ≤ ε) :
    ∀ i : Fin 8, i.val < 5 → |bgChartData b f β s i| ≤ ε := by
  intro i hi
  have he (v : ℝ²) (j : Fin 2) : |v j| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
  fin_cases i
  · exact (he _ 0).trans h₀
  · exact (he _ 1).trans h₀
  · exact (he _ 0).trans h₁
  · exact (he _ 1).trans h₁
  · exact hβ
  all_goals (dsimp at hi; omega)

theorem chart_low_strict {ε : ℝ} {b : Background} {f : ℝ → ℝ²} {β s : ℝ}
    (h₀ : ‖f s‖ < ε) (h₁ : ‖deriv f s‖ < ε) (hβ : |β| < ε) :
    ∀ i : Fin 8, i.val < 5 → |bgChartData b f β s i| < ε := by
  have he := max_lt h₀ (max_lt h₁ hβ)
  exact fun i hi ↦ (chart_low_bound ((le_max_left _ _) : ‖f s‖ ≤ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) i hi).trans_lt he

def normalBound (R : ℝ) : ℝ := 1 + 2 * R

theorem normal_coeff_bounds {u : ChartJet} {q R η : ℝ} (hR : 0 ≤ R) (_hη : 0 ≤ η)
    (hlo : ∀ i : Fin 8, i.val < 5 → |u i| ≤ η)
    (hhi : ∀ i : Fin 8, 5 ≤ i.val → |u i| ≤ R) (hq : |q| ≤ η) :
    |(chartNormal u q).1| ≤ normalBound R * η ∧
      |(chartNormal u q).2| ≤ normalBound R * η := by
  have H (i j : Fin 8) (hi : 5 ≤ i.val) (hj : j.val < 5) : |u i * u j| ≤ R * η := by
    rw [abs_mul]
    exact mul_le_mul (hhi i hi) (hlo j hj) (abs_nonneg _) hR
  have Hq (i : Fin 8) (hi : 5 ≤ i.val) : |u i * q| ≤ R * η := by
    rw [abs_mul]
    exact mul_le_mul (hhi i hi) hq (abs_nonneg _) hR
  constructor
  · change |u 2 - u 7 * u 1 + u 5 * q| ≤ _
    have h : |u 2 - u 7 * u 1| ≤ |u 2| + |u 7 * u 1| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (u 2) 0 (u 7 * u 1)
    refine (abs_add_le (u 2 - u 7 * u 1) (u 5 * q)).trans
      ((add_le_add h le_rfl).trans ?_)
    unfold normalBound
    linarith [hlo 2 (by decide),H 7 1 (by decide) (by decide),Hq 5 (by decide)]
  · change |u 3 + u 7 * u 0 + u 6 * q| ≤ _
    refine (abs_add_le (u 3 + u 7 * u 0) (u 6 * q)).trans
      ((add_le_add (abs_add_le (u 3) (u 7 * u 0)) le_rfl).trans ?_)
    unfold normalBound
    linarith [hlo 3 (by decide),H 7 0 (by decide) (by decide),Hq 6 (by decide)]

theorem small_radicand {R η lam : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hη₄ : η ≤ 1/4) (hN : normalBound R * η ≤ 1/4) {u : ChartJet} {q : ℝ}
    (hlo : ∀ i : Fin 8, i.val < 5 → |u i| ≤ η)
    (hhi : ∀ i : Fin 8, 5 ≤ i.val → |u i| ≤ R)
    (hq : |q| ≤ η) (hlam : |lam-1| ≤ η) :
    0 < lam^2 - (chartNormal u q).1^2 - (chartNormal u q).2^2 := by
  have ⟨h₁,h₂⟩ := normal_coeff_bounds hR hη hlo hhi hq
  have ha := abs_le.mp (h₁.trans hN)
  have hb := abs_le.mp (h₂.trans hN)
  have hlam₀ : 3/4 ≤ lam := by linarith [(abs_le.mp hlam).1]
  nlinarith [sq_nonneg (lam-3/4),mul_nonneg (sub_nonneg.mpr ha.2) (by linarith [ha.1] : 0 ≤ (chartNormal u q).1 + 1/4),
    mul_nonneg (sub_nonneg.mpr hb.2) (by linarith [hb.1] : 0 ≤ (chartNormal u q).2 + 1/4)]

private theorem tangent_positive {L : ℝ} (hL : 0 < L) {u : ℝ → ChartJet} (hu : Continuous u)
    {g : ℝ → ℝ} (hg : IsSmoothPeriodic L g) {η R : ℝ} (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hη₄ : η ≤ 1/4) (hN : normalBound R * η ≤ 1/4)
    {lam : ℝ} (hlam : |lam-1| ≤ η) (hq : ∀ s, |g s| ≤ η)
    (hlo : ∀ s (i : Fin 8), i.val < 5 → |u s i| ≤ η) (hhi : ∀ s (i : Fin 8), 5 ≤ i.val → |u s i| ≤ R)
    (he : ∀ s, (tangentCoeff (u s) (deriv g s)) ^ 2 +
      ((chartNormal (u s) (g s)).1^2 + (chartNormal (u s) (g s)).2^2) = lam^2) :
    ∀ s, 0 < tangentCoeff (u s) (deriv g s) := by
  let p (s : ℝ) := tangentCoeff (u s) (deriv g s)
  have hp : Continuous p := by
    have hc (i : Fin 8) : Continuous (fun s ↦ u s i) :=
      (EuclideanSpace.proj i : ChartJet →L[ℝ] ℝ).continuous.comp hu
    unfold p tangentCoeff
    exact (((continuous_const.add (hg.deriv.smooth.continuous)).sub ((hc 5).mul (hc 0))).sub
      ((hc 6).mul (hc 1)))
  have hpne (s : ℝ) : p s ≠ 0 := by
    have hh := small_radicand hR hη hη₄ hN (hlo s) (hhi s) (hq s) hlam
    have hx := he s
    change p s ^ 2 + _ = _ at hx
    intro hz
    rw [hz] at hx
    nlinarith
  obtain ⟨s₀,_,hder⟩ := exists_deriv_eq_slope g hL hg.smooth.continuous.continuousOn
    ((hg.smooth.differentiable (by simp)).differentiableOn)
  rw [← zero_add L,hg.periodic 0,sub_self,zero_div] at hder
  have hprod (i j : Fin 8) (hi : 5 ≤ i.val) (hj : j.val < 5) :
      u s₀ i * u s₀ j ≤ R * η :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hhi s₀ i hi) (hlo s₀ j hj) (abs_nonneg _) hR)
  have hp₀ : 0 < p s₀ := by
    have h1 := hprod 5 0 (by decide) (by decide)
    have h2 := hprod 6 1 (by decide) (by decide)
    change 0 < 1 + deriv g s₀ - u s₀ 5 * u s₀ 0 - u s₀ 6 * u s₀ 1
    rw [hder]
    dsimp [normalBound] at hN
    nlinarith
  intro s
  by_contra! h
  have hz : (0 : ℝ) ∈ p '' (univ : Set ℝ) := by
    have hconn := isConnected_univ.isPreconnected.image p hp.continuousOn
    exact hconn.ordConnected.out ⟨s,mem_univ _,rfl⟩ ⟨s₀,mem_univ _,rfl⟩ ⟨h,hp₀.le⟩
  obtain ⟨r,_,hr⟩ := hz
  exact hpne r hr

theorem chart_branch {L R η 𝔞 δ C : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hη : 0 ≤ η)
    (hη₄ : η ≤ 1/4) (hN : normalBound R * η ≤ 1/4) {b : Background} (hb : b.IsSmooth L 𝔞)
    (hB : b.IsBounded L R δ C) {f : ℝ → ℝ²} {g : ℝ → ℝ} {β lam : ℝ}
    (hchart : b.IsChart L η f β g lam)
    (hlo : ∀ s (i : Fin 8), i.val < 5 → |bgChartData b f β s i| ≤ η) :
    ∀ s, HasDerivAt g (chartSpeedRhs (bgChartData b f β s) (g s) lam) s := by
  have hf := hchart.graph_smooth.1.differentiable (by simp)
  have hg := hchart.smooth.smooth.differentiable (by simp)
  have hhi (s : ℝ) := chart_high_bound hb hB f β s
  have hu : Continuous (bgChartData b f β) := by
    rw [show bgChartData b f β = chartInput ∘ (fun s ↦ (stateJet f β s,backgroundJet b δ C s))
      from funext fun s ↦ (chartInput_eq b f β δ C s).symm]
    exact chartInput_smooth.continuous.comp (input_smooth hb hchart.graph_smooth.1 β δ C).continuous
  have hsq (s : ℝ) := (graph_speed_sq hb (hf s) (hg s).hasDerivAt (β := β)).symm
  simp only [hchart.speed] at hsq
  have hp := tangent_positive hL hu hchart.smooth hR hη hη₄ hN hchart.small.2 hchart.small.1 hlo hhi hsq
  intro s
  let u := bgChartData b f β s
  let p := tangentCoeff u (deriv g s)
  have he : p ^ 2 = lam^2 - (chartNormal u (g s)).1^2 - (chartNormal u (g s)).2^2 := by
    linarith [hsq s]
  have hroot : p = √(lam^2 - (chartNormal u (g s)).1^2 - (chartNormal u (g s)).2^2) := by
    rw [← he,Real.sqrt_sq (hp s).le]
  have hd : deriv g s = chartSpeedRhs u (g s) lam := by
    rw [chartSpeedRhs,← hroot]
    dsimp only [p,tangentCoeff]
    ring
  exact hd ▸ (hg s).hasDerivAt

end GPFilament.FieldChart

end
