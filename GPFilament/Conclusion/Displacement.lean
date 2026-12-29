/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Basic.Flow
public import GPFilament.Analysis.SobolevEmbedding

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff Interval Real

namespace GPFilament

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private theorem norm_add_integral {L : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ³}
    (hf : Continuous f) (hg : Continuous g) :
    √(∫ s in (0:ℝ)..L, ‖f s+g s‖^2) ≤
      √(∫ s in (0:ℝ)..L, ‖f s‖^2)+√(∫ s in (0:ℝ)..L, ‖g s‖^2) := by
  simp only [intervalIntegral.integral_of_le hL]
  let μ := volume.restrict (Ioc (0:ℝ) L)
  let a := fun s ↦ ‖f s‖
  let b := fun s ↦ ‖g s‖
  have ha : Integrable (fun s ↦ a s^2) μ := (hf.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hb : Integrable (fun s ↦ b s^2) μ := (hg.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hab := SobolevEmbedding.integral_mul_le_sqrt (μ := μ)
    hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable ha hb
  simp_rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hab
  have hmul := SobolevEmbedding.integrable_mul_of_sq (μ := μ)
    hf.norm.aestronglyMeasurable hg.norm.aestronglyMeasurable ha hb
  have H := integral_mono_of_nonneg (μ := μ) (.of_forall fun _ ↦ sq_nonneg _)
    ((ha.add (hmul.const_mul 2)).add hb)
    (.of_forall fun s ↦ by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f s) (g s)) 2
      change ‖f s+g s‖^2 ≤ a s^2+2*(a s*b s)+b s^2
      nlinarith only [hh])
  change (∫ s, ‖f s+g s‖^2 ∂μ) ≤ ∫ s, (a s^2+2*(a s*b s)+b s^2) ∂μ at H
  have hm : Integrable (fun s ↦ a s*b s) μ := hmul
  have he : (∫ s, a s^2+2*(a s*b s)+b s^2 ∂μ) =
      (∫ s, a s^2 ∂μ)+2*(∫ s, a s*b s ∂μ)+(∫ s, b s^2 ∂μ) := by
    calc
      _ = (∫ s, a s^2+2*(a s*b s) ∂μ)+∫ s, b s^2 ∂μ :=
        integral_add (ha.add (hm.const_mul 2)) hb
      _ = _ := by rw [integral_add ha (hm.const_mul 2),integral_const_mul]
  rw [he] at H
  apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  change _ ≤ (√(∫ s, a s^2 ∂μ)+√(∫ s, b s^2 ∂μ))^2
  calc
    _ ≤ _ := H
    _ ≤ _ := by
      rw [add_sq,Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      linarith only [hab]

private theorem sobolev_add {L : ℝ} (hL : 0 ≤ L) (q : ℕ) {f g : ℝ → ℝ³}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sobolevNorm L q (f+g) ≤ sobolevNorm L q f+sobolevNorm L q g := by
  let S := Finset.range (q+1)
  let a (j : ℕ) := ∫ s in (0:ℝ)..L, ‖iteratedDeriv j f s‖^2
  let b (j : ℕ) := ∫ s in (0:ℝ)..L, ‖iteratedDeriv j g s‖^2
  have ha (j : ℕ) : 0 ≤ a j := intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _
  have hb (j : ℕ) : 0 ≤ b j := intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _
  have h (j : ℕ) : (∫ s in (0:ℝ)..L, ‖iteratedDeriv j (f+g) s‖^2) ≤ (√(a j)+√(b j))^2 := by
    have H := norm_add_integral hL (hf.continuous_iteratedDeriv j (by simp : (j:ℕ∞ω) ≤ ∞))
      (hg.continuous_iteratedDeriv j (by simp : (j:ℕ∞ω) ≤ ∞))
    simp_rw [← iteratedDeriv_add (hf.contDiffAt.of_le (by simp))
      (hg.contDiffAt.of_le (by simp))] at H
    exact (Real.sqrt_le_iff.mp H).2
  have H := Finset.sum_le_sum (s := S) (fun j _ ↦ h j)
  have hc := Real.sum_sqrt_mul_sqrt_le S ha hb
  change √(∑ j ∈ S, _) ≤ √(∑ j ∈ S, a j) + √(∑ j ∈ S, b j)
  refine (Real.sqrt_le_iff.mpr ⟨by positivity, H.trans ?_⟩)
  simp_rw [add_sq, Real.sq_sqrt (ha _),Real.sq_sqrt (hb _)] at *
  simp_rw [mul_assoc (2:ℝ)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ ha j),
    Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ hb j)]
  linarith only [hc]

/-- F12: the distance of the zero curve from the first centre, from its distance to the terminal centre and the sum of the increments of the curve. -/
theorem zero_graph_sobolev {L : ℝ} (hL : 0 < L) {q N : ℕ} (hq : q ≤ N) {A B : ℝ} {γ Γ γ₁ : ℝ → ℝ³} (hγ : ContDiff ℝ ∞ γ) (hΓ : ContDiff ℝ ∞ Γ) (hγ₁ : ContDiff ℝ ∞ γ₁)
    (h : ∀ k ≤ q, ∀ s, ‖iteratedDeriv k (fun s ↦ γ s - Γ s) s‖ ≤ A) (h₁ : sobolevNorm L N (fun s ↦ Γ s - γ₁ s) ≤ B) :
    sobolevNorm L q (fun s ↦ γ s - γ₁ s) ≤ √((q + 1) * L) * A + B := by
  let f := fun s ↦ γ s - Γ s
  let g := fun s ↦ Γ s - γ₁ s
  have hf : ContDiff ℝ ∞ f := hγ.sub hΓ
  have hg : ContDiff ℝ ∞ g := hΓ.sub hγ₁
  have hA : 0 ≤ A := (norm_nonneg _).trans (h 0 (Nat.zero_le _) 0)
  have hfB : sobolevNorm L q f ≤ √((q+1)*L)*A := by
    unfold sobolevNorm
    have hs : (∑ j ∈ Finset.range (q+1), ∫ s in (0:ℝ)..L, ‖iteratedDeriv j f s‖^2) ≤
        ((q+1)*L)*A^2 := by
      calc
        _ ≤ ∑ _ ∈ Finset.range (q+1), L*A^2 := by
          apply Finset.sum_le_sum
          intro j hj
          have hq' := Finset.mem_range_succ_iff.mp hj
          exact (intervalIntegral.integral_mono_on hL.le
            (((hf.continuous_iteratedDeriv j (by simp : (j:ℕ∞ω) ≤ ∞)).norm.pow 2).intervalIntegrable (μ := volume) _ _)
            intervalIntegrable_const (fun s _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h j hq' s) 2)).trans_eq (by simp)
        _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
    exact (Real.sqrt_le_sqrt hs).trans_eq (by rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hA])
  have hgB : sobolevNorm L q g ≤ B := by
    refine (Real.sqrt_le_sqrt ?_).trans h₁
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hq))
      (fun j _ _ ↦ intervalIntegral.integral_nonneg hL.le fun _ _ ↦ sq_nonneg _)
  rw [show (fun s ↦ γ s - γ₁ s) = f+g by funext s; exact (sub_add_sub_cancel _ _ _).symm]
  exact (sobolev_add hL.le q hf hg).trans (add_le_add hfB hgB)

end GPFilament
