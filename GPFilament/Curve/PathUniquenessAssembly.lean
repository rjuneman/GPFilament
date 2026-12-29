/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.PathUniquenessEnergy
public import GPFilament.Curve.LinearInverseAdmissible
public import GPFilament.Curve.LinearInverseData
public import GPFilament.Curve.LinearInverseSystem

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GPFilament.PathUniqueness

open CurveMap LinearInverse TimeScaled

local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => OpMatrix ℂ³

private theorem mass_bound {T : ℝ} {M : ℝ → Mat} (hM : IsSmoothMatrix T M) (q : ℝ) :
    ∃ B, ∀ t ∈ Icc 0 T, (M t).mass q ≤ B := by
  obtain ⟨B,hB⟩ := hM.2 0 q
  exact ⟨B,fun t ht ↦ by simpa using (hB t ht).2⟩

private theorem action_bound_uniform {T q : ℝ} {M : ℝ → Mat}
    (hM : IsSmoothMatrix T M) (hq : 0 ≤ q) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 T, ∀ v : ℤ → ℂ³, IsRapid v →
      seqNorm q ((M t).apply v) ≤ B * seqNorm q v := by
  obtain ⟨B₀,h₀⟩ := mass_bound hM 0
  obtain ⟨Bq,h₁⟩ := mass_bound hM q
  obtain ⟨_,hR⟩ := hM.2 0 q
  refine ⟨(2:ℝ)^q * (|B₀|+|Bq|),by positivity,?_⟩
  intro t ht v hv
  have hr : IsRapid (fun j ↦ M t j) := by simpa using (hR t ht).1
  have hm := (hv.square q).norm_mono hq
  have hn := seqNorm_nonneg q v
  refine (action_bound q hq (M t) v hr hv).2.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right ((h₀ t ht).trans (le_abs_self _)) hn)
    (mul_le_mul ((h₁ t ht).trans (le_abs_self _)) hm (seqNorm_nonneg _ _) (abs_nonneg _))

/-- The transformed chart equation has zero difference whenever its untransformed
forcing has a uniform quadratic bound at some nonnegative order. -/
theorem chart_coeff_eq_zero {L T δ c : ℝ} [Fact (0 < L)] (hT : 0 < T)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 2)
    {b : ℝ → Background} {f : ℝ → ℝ → ℝ²} {g : ℝ → ℝ → ℝ} {lam : ℝ → ℝ}
    {S S' A M Q P : ℝ → Mat}
    (hS : IsSmoothMatrix T S) (hS' : IsSmoothMatrix T S')
    (hA : IsSmoothMatrix T A) (hM : IsSmoothMatrix T M) (hQ : IsSmoothMatrix T Q)
    (hP : IsSmoothMatrix T P)
    (hrows : ∀ t ∈ Icc 0 T, ∀ j k, A t j k = (chartSystem L δ c b f g lam Q).A t j ∧
      M t j k = (chartSystem L δ c b f g lam Q).M t j)
    (hprincipal : ∀ t ∈ Icc 0 T, ∀ n, (freqWeight n^(3 : ℕ) : ℝ) • P t 0 n =
      (chartSystem L δ c b f g lam Q).P t n)
    (hInv : ∀ t ∈ Icc 0 T, ∀ v : ℤ → ℂ³, IsRapid v → HasMeanMode v →
      HasMeanMode ((S t).apply v) ∧ HasMeanMode ((Q t).apply v) ∧
      (S' t).apply ((S t).apply v) = v)
    {w r : graphSpace L T}
    (he : ∀ t ∈ Icc 0 T, ∀ n,
      HasDerivWithinAt (fun τ ↦ (S τ).apply (graphCoeff w τ) n)
        ((chartSystem L δ c b f g lam Q).apply δ⁻¹ t ((S t).apply (graphCoeff w t)) n +
          (S t).apply (graphCoeff r t) n) (Icc 0 T) t)
    {k C : ℝ} (hk : 0 ≤ k) (hC : 0 ≤ C)
    (hf : ∀ t ∈ Icc 0 T, seqNorm 2 (graphCoeff r t) ≤ C * seqNorm k (graphCoeff w t) ^ 2)
    (hz : graphCoeff w 0 = 0) : ∀ t ∈ Icc 0 T, graphCoeff w t = 0 := by
  obtain ⟨MA,hMA⟩ := mass_bound hA 4
  obtain ⟨MM,hMM⟩ := mass_bound hM 4
  obtain ⟨MQ,hMQ⟩ := mass_bound hQ 4
  obtain ⟨M₂,hM₂⟩ := mass_bound hM 2
  obtain ⟨c',κ,hadm,_⟩ := compressed_chart_admissible (L := L) (δ := δ) (c := c) hT b f g lam
    hA hM hQ hP hrows hprincipal
    (fun t ht ↦ mul_le_mul_of_nonneg_left (hM₂ t ht) (tsum_nonneg fun j ↦ Real.rpow_nonneg (freqWeight_pos j).le _))
    (fun t ht ↦ add_le_add (add_le_add (hMA t ht) (hMM t ht)) (hMQ t ht))
  obtain ⟨_,_,hgraph⟩ := graphCoeff_tame (L := L) hT
  let V := fun t ↦ (S t).apply (graphCoeff w t)
  let H := fun t ↦ (S t).apply (graphCoeff r t)
  have hV := smooth_action hT hS (hgraph w).1
  have hH := smooth_action hT hS (hgraph r).1
  have hVr (t : ℝ) (ht : t ∈ Icc 0 T) : IsRapid (V t) := by
    obtain ⟨_,h⟩ := hV.2 0 0
    simpa using (h t ht).1
  have hVm (t : ℝ) (ht : t ∈ Icc 0 T) : HasMeanMode (V t) :=
    (hInv t ht _ (graphCoeff_rapid w t) (graphCoeff_mean w t)).1
  have hVI (t : ℝ) (ht : t ∈ Icc 0 T) : (S' t).apply (V t) = graphCoeff w t :=
    (hInv t ht _ (graphCoeff_rapid w t) (graphCoeff_mean w t)).2.2
  obtain ⟨D,hD,hDb⟩ := action_bound_uniform hS (q := 2) (by norm_num)
  obtain ⟨E,hE,hEb⟩ := action_bound_uniform hS' hk
  have hΛ : 2 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hδ).2 (by simpa using hδ₁)
  have hzero_apply (N : Mat) : N.apply 0 = 0 := by
    simpa using matrix_apply_smul N 0 (0 : ℤ → ℂ³)
  have vz : V 0 = 0 := by
    change (S 0).apply (graphCoeff w 0) = 0
    rw [hz,hzero_apply]
  have hzero : ∀ t ∈ Icc 0 T, V t = 0 := by
    apply CurveSystem.eq_zero_of_quadratic_forcing hΛ hadm (V := V) (H := H)
      (k := k) (A := D*C*E^2)
    · intro s
      obtain ⟨B,h⟩ := hV.2 0 s
      exact ⟨B,fun t ht ↦ by simpa [and_comm] using h t ht⟩
    · intro s
      obtain ⟨B,h⟩ := hH.2 0 s
      exact ⟨B,fun t ht ↦ by simpa [and_comm] using h t ht⟩
    · exact fun n ↦ (hH.1 n).continuousOn
    · intro t ht n
      rw [compressed_apply_eq _ (fun _ _ ↦ rfl) (hVr t ht) (hVm t ht)
        (hInv t ht _ (hVr t ht) (hVm t ht)).2.1 n]
      exact he t ht n
    · positivity
    · intro t ht
      have hw := hEb t ht (V t) (hVr t ht)
      rw [hVI t ht] at hw
      calc
        _ ≤ D * seqNorm 2 (graphCoeff r t) := hDb t ht _ (graphCoeff_rapid r t)
        _ ≤ D * (C * seqNorm k (graphCoeff w t)^2) := mul_le_mul_of_nonneg_left (hf t ht) hD
        _ ≤ D * (C * (E * seqNorm k (V t))^2) := by
          gcongr
          exact seqNorm_nonneg _ _
        _ = _ := by ring
    · exact vz
  intro t ht
  rw [← hVI t ht,hzero t ht]
  exact hzero_apply _

end GPFilament.PathUniqueness
