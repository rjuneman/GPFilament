/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.ProjectionsCoreGram
import GPFilament.Linear.ProjectionsMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The uniform inverse for the fixed-core projection -/

@[expose] public noncomputable section

open Set Metric Filter Function Matrix
open scoped Matrix Topology

namespace GPFilament.Projections

private theorem abs_adjugate_le {A : Matrix (Fin 2) (Fin 2) ℝ} {M : ℝ}
    (hA : ∀ i j, |A i j| ≤ M) (i j : Fin 2) : |A.adjugate i j| ≤ M := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two,hA]

theorem inverse_of_close {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) :
    ∃ η > 0, ∃ C ≥ 0, ∀ {N : Matrix (Fin 2) (Fin 2) ℝ},
      (∀ i j, |N i j - A i j| ≤ η) → N.det ≠ 0 ∧ ∀ i j, |N⁻¹ i j| ≤ C := by
  let M := 1 + ∑ i, ∑ j, |A i j|
  let η := min 1 (|A.det| / (8 * M))
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hM₀ := zero_lt_one.trans_le hM
  have hη₀ : 0 ≤ η := le_min zero_le_one (div_nonneg (abs_nonneg _) (by positivity))
  have ha (i j : Fin 2) : |A i j| ≤ M - 1 := by
    change _ ≤ 1 + (∑ i, ∑ j, |A i j|) - 1
    rw [add_sub_cancel_left]
    exact (Finset.single_le_sum (f := fun j ↦ |A i j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑ j : Fin 2, |A i j|)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
  refine ⟨η,lt_min zero_lt_one (div_pos (abs_pos.mpr hA) (by positivity)),
    2 * M / |A.det|,by positivity,?_⟩
  intro N hN
  have hN' (i j : Fin 2) : |N i j| ≤ M := by
    have hh := abs_add_le (N i j - A i j) (A i j)
    rw [sub_add_cancel] at hh
    linarith only [hh,hN i j,ha i j,show η ≤ 1 from min_le_left _ _]
  have hprod (i j k l : Fin 2) : |N i j * N k l - A i j * A k l| ≤ 2 * M * η := by
    rw [show N i j * N k l - A i j * A k l =
      (N i j - A i j) * N k l + A i j * (N k l - A k l) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have ha' : |A i j| ≤ M := (ha i j).trans (sub_le_self _ zero_le_one)
    exact (add_le_add (mul_le_mul (hN i j) (hN' k l) (abs_nonneg _) hη₀)
      (mul_le_mul ha' (hN k l) (abs_nonneg _) hM₀.le)).trans_eq (by ring)
  have hdet : |N.det - A.det| ≤ |A.det| / 2 := by
    rw [Matrix.det_fin_two,Matrix.det_fin_two,
      show N 0 0 * N 1 1 - N 0 1 * N 1 0 - (A 0 0 * A 1 1 - A 0 1 * A 1 0) =
        (N 0 0 * N 1 1 - A 0 0 * A 1 1) - (N 0 1 * N 1 0 - A 0 1 * A 1 0) by ring]
    refine ((abs_sub _ _).trans (add_le_add (hprod 0 0 1 1) (hprod 0 1 1 0))).trans ?_
    have hη : η * (8 * M) ≤ |A.det| := (le_div_iff₀ (by positivity : 0 < 8 * M)).1 (min_le_right _ _)
    rw [← Matrix.det_fin_two A]
    linarith only [hη]
  have hdet' : |A.det| / 2 ≤ |N.det| := by
    have ht := abs_add_le (A.det - N.det) N.det
    rw [sub_add_cancel,abs_sub_comm] at ht
    linarith only [ht,hdet]
  have hN₀ : N.det ≠ 0 := abs_pos.mp ((half_pos (abs_pos.mpr hA)).trans_le hdet')
  refine ⟨hN₀,?_⟩
  intro i j
  rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_inv,← div_eq_inv_mul]
  exact ((div_le_div_of_nonneg_right (abs_adjugate_le hN' i j) (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left hM₀.le (half_pos (abs_pos.mpr hA)) hdet')).trans_eq (by ring)

theorem coreGram_uniform_inverse {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hc : Continuous χ)
    (hp : ∀ r, 0 ≤ χ r) (h0 : 0 < χ 0) {ρ : ℝ} (hχ : ∀ r, ρ ≤ r → χ r = 0)
    (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ d ∈ Ioc (0 : ℝ) 1, ∃ ε₀ > 0,
      ∀ {B : FilamentData} {μ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℂ} {t : ℝ},
        IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ →
        B.ε ≤ 1 → B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 → K * B.ε * |Real.log B.ε| ≤ 1 →
        ∀ s, (B.coreGram t w χ s).det ≠ 0 ∧ ∀ i j,
          |(B.coreGram t w χ s)⁻¹ i j| ≤ C ∧ |deriv (fun u ↦ B.coreGram t w χ u i j) s| ≤ C := by
  have hUnit : IsUnit (planarGram w χ) := (planarGram_posDef hw hc hp h0 hχ).isUnit
  have hA := ((Matrix.isUnit_iff_isUnit_det (planarGram w χ)).1 hUnit).ne_zero
  obtain ⟨η,hη,D,hD,hI⟩ := inverse_of_close hA
  obtain ⟨A,hA,hAw⟩ := coreGram_error_and_deriv hw hc hχ K P
  let M := max 1 ρ
  let L := max K 0 * (1 + Real.log M) ^ P + 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hlim (c : ℝ) : Tendsto (fun ε ↦ coreColumnError ε * c) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using coreColumnError_tendsto.mul_const c
  obtain ⟨e₁,he₁,hs₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hlim L (gt_mem_nhds zero_lt_one))
  obtain ⟨e₂,he₂,hs₂⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hlim A (gt_mem_nhds hη))
  refine ⟨max A D,hA.trans (le_max_left _ _),?_⟩
  intro d hd
  let e₃ := 7 * d / (8 * M)
  have he₃ : 0 < e₃ := by dsimp [e₃]; positivity [hd.1]
  refine ⟨min e₁ (min e₂ e₃),lt_min he₁ (lt_min he₂ he₃),?_⟩
  intro B μ t H hBd he he' hmod hsmall s
  have hε := H.scales.2.2.2.1
  have hr : M ≤ 7 / 32 * B.R := by
    have he'': B.ε ≤ e₃ := he.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := (le_div_iff₀ (show 0 < 8 * M by positivity)).1 he''
    unfold FilamentData.R
    rw [hBd]
    have hh' : M * B.ε ≤ 7 / 8 * d := by nlinarith only [hh]
    have hh'' := (le_div_iff₀ hε).2 hh'
    convert hh'' using 1
    ring
  have h₁ : coreColumnError B.ε * L ≤ 1 :=
    (hs₁ ⟨hε,he.trans (min_le_left _ _)⟩).le
  have h₂ : coreColumnError B.ε * A ≤ η :=
    (hs₂ ⟨hε,he.trans ((min_le_right _ _).trans (min_le_left _ _))⟩).le
  have hh (i j : Fin 2) := hAw H (hBd ▸ hd.2) he' hmod hsmall hr h₁ i j s
  obtain ⟨hN,hNb⟩ := hI (fun i j ↦ (hh i j).1.trans (by simpa only [mul_comm] using h₂))
  exact ⟨hN, fun i j ↦ ⟨(hNb i j).trans (le_max_right _ _),(hh i j).2.trans (le_max_left _ _)⟩⟩

end GPFilament.Projections

end
