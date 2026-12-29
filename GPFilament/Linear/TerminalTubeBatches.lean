/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TerminalTubeJets
public import GPFilament.Approximation.EllipticSplit
import GPFilament.Approximation.TubeComparisonBackground
import GPFilament.Approximation.WaveResidualBackground

/-! # The accumulated radiative profiles in the terminal tube -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.TerminalTube

open ProfileUpdate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem split_sum {w : ℝ → ℝ} {S : StageSetting} {X : ℕ → StageData} {G : ℝ} {K m : ℕ}
    (hε : 0 < S.ε) (hε₁ : S.ε ≤ 1) (hG : 0 ≤ G) (hT : 0 < S.T)
    (hstep : ∀ k < K,
      IsSplitSymbol w m (G * S.ε * S.ε ^ ((k + 5) / 4 : ℝ)) S.ε
        (uSet (Icc 0 S.T)) S.R (fun v y ↦ (X (k + 1)).Θ v y - (X k).Θ v y)) :
    IsSplitSymbol w m ((K : ℝ) * (G * S.ε * S.ε ^ (5 / 4 : ℝ))) S.ε
      (uSet (Icc 0 S.T)) S.R (fun v y ↦ (X K).Θ v y - (X 0).Θ v y) := by
  let B := G * S.ε * S.ε ^ (5 / 4 : ℝ)
  let U := uSet (Icc 0 S.T)
  have hu : UniqueDiffOn ℝ U := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have H (k : ℕ) (hk : k ≤ K) :
      IsSplitSymbol w m ((k : ℝ) * B) S.ε U S.R (fun v y ↦ (X k).Θ v y - (X 0).Θ v y) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact ⟨0, 0, fun _ _ _ ↦ by simp, WaveResidual.field_zero_symbol w le_rfl _,
        WaveResidual.field_zero_symbol w (by rw [mul_zero]) _⟩
    | succ k ih =>
      have hkK : k < K := Nat.lt_of_succ_le hk
      obtain ⟨a, b, hab, ha, hb⟩ := ih hkK.le
      obtain ⟨a', b', hab', ha', hb'⟩ := hstep k hkK
      have hA : S.ε ^ ((k + 5) / 4 : ℝ) ≤ S.ε ^ (5 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hB : G * S.ε * S.ε ^ ((k + 5) / 4 : ℝ) ≤ B :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      have ha'' := TubeComparison.field_add hu ha (TubeComparison.field_mono ha' le_rfl hB)
      have hb'' := TubeComparison.field_add hu hb (TubeComparison.field_mono hb' le_rfl
        (mul_le_mul_of_nonneg_left hB hε.le))
      refine ⟨a + a', b + b', ?_, ?_, ?_⟩
      · intro v hv y
        change (X (k + 1)).Θ v y - (X 0).Θ v y = a v y + a' v y + (b v y + b' v y)
        have h₀ : (X k).Θ v y - (X 0).Θ v y = a v y + b v y := hab v hv y
        have h₁ : (X (k + 1)).Θ v y - (X k).Θ v y = a' v y + b' v y := hab' v hv y
        rw [show (X (k + 1)).Θ v y - (X 0).Θ v y =
          ((X (k + 1)).Θ v y - (X k).Θ v y) + ((X k).Θ v y - (X 0).Θ v y) by abel,
          h₀, h₁]
        abel
      · simpa only [Nat.cast_succ, add_mul, one_mul] using ha''
      · simpa only [Nat.cast_succ, add_mul, one_mul, mul_add] using hb''
  exact H K le_rfl

end GPFilament.TerminalTube
