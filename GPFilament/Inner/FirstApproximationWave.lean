/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Wave.Outer
public import GPFilament.Approximation.FarSourceDerivatives

/-! # Weighted wave factors for the first approximation -/

@[expose] public noncomputable section

open Set Function
open scoped ContDiff Laplacian

namespace GPFilament.FirstApproximation

open FarSource

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def waveAmplitude (ε T : ℝ) (H F : Field) : Field :=
  fun x t ↦ (H x t + Real.sqrt 2 * ε * slabRate T (kirchhoff F) x t) / 2

theorem wave_factors (n : ℕ) :
    ∃ C ≥ 0, ∀ {ε T D E : ℝ} {F H : Field}, 0 < T → 0 < ε → ε ≤ 1 →
      Cubic T (n+1) D F → Cubic T n E H →
      let w := fun x : ℝ³ ↦ (Wave.bracket x)⁻¹
      let K := C * D * Real.log (2+T)
      Weighted T (n+1) K w (kirchhoff F) ∧
        Weighted T n (E+K) w (waveAmplitude ε T H F) := by
  obtain ⟨C,h⟩ := weighted_wave (n+1) 0 0
  let B := max 0 C
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro ε T D E F H hT hε hε₁ hF hH w K
  have hw (x : ℝ³) : 0 ≤ w x := inv_nonneg.mpr (Wave.bracket_pos x).le
  have hlog : 0 ≤ Real.log (2+T) := Real.log_nonneg (by linarith)
  have hD := hF.2.1
  have hA : Weighted T (n+1) K w (kirchhoff F) := by
    refine ⟨kirchhoff_contDiffOn hT hF.1,by dsimp [K]; positivity,?_⟩
    intro k hk x t ht
    have H := h (F := F) (M := D) (S := fun j _ ↦ Fin.elim0 j) hT hF.1
      (fun j ↦ Fin.elim0 j) (fun k hk x t ht ↦ by
        simpa [Wave.weight,Wave.bracket] using hF.2.2 k hk x t ht) k hk x t ht
    change _ ≤ K*w x
    exact H.trans (by
      change C * D * Real.log (2+T) * w x ≤ _
      dsimp only [K]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 0 C) hD) hlog) (hw x))
  have hε₂ : √(2:ℝ) * ε ≤ 2 := by
    have hs : √(2:ℝ) ≤ 2 := by norm_num
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hε₁).trans hs
  have hAmplitude := weighted_scale hT (1/2)
    (weighted_add hT (hH.weight_mono Wave.weight_le_reciprocal)
      (weighted_scale hT (√2 * ε) (hA.rate hT)))
  refine ⟨hA,(hAmplitude.congr (g := waveAmplitude ε T H F) (fun _ _ _ ↦ ?_)).mono le_rfl ?_ hw⟩
  · simp [waveAmplitude,rate]
    ring
  · rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2), abs_of_nonneg (by positivity : 0 ≤ √2 * ε)]
    have hJ : 0 ≤ K := hA.2.1
    nlinarith [mul_le_mul_of_nonneg_right hε₂ hJ, hH.2.1]

end GPFilament.FirstApproximation
