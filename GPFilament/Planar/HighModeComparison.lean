/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Planar.HighModeBarrier
import GLSolvability.Preliminaries.Analysis.Calculus.LocalExtr.SecondDeriv

/-! # The comparison principle for the high modes -/

@[expose] public section

open Set Filter
open scoped Topology InnerProductSpace Matrix

set_option autoImplicit false

noncomputable section

namespace GPFilament.HighMode

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The comparison principle for the cooperative rows with negative row sums. -/
theorem compare {w : ℝ → ℝ} {k : ℝ} (hk : 2 < k) {u v : Fin 2 → ℝ → ℝ}
    (hu : ∀ i, Smooth (u i)) (hv : ∀ i, Smooth (v i)) {a b : ℝ} (ha : 0 < a)
    (hrow : ∀ i r, r ∈ Ioo a b → row w k v i r ≤ row w k u i r)
    (hl : ∀ i, u i a ≤ v i a) (hr : ∀ i, u i b ≤ v i b)
    (i : Fin 2) {s : ℝ} (hs : s ∈ Icc a b) : u i s ≤ v i s := by
  let d := u + fun j r => (-1) * v j r
  let m r := max (d 0 r) (d 1 r)
  have hn (j : Fin 2) : Smooth (fun r => (-1) * v j r) := ContDiffOn.const_smul (-1 : ℝ) (hv j)
  have hd j : Smooth (d j) := ContDiffOn.add (hu j) (hn j)
  have hpos : Icc a b ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  have hm : ContinuousOn m (Icc a b) :=
    continuous_max.comp_continuousOn (((hd 0).continuousOn.mono hpos).prodMk ((hd 1).continuousOn.mono hpos))
  have hdm j r : d j r ≤ m r := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hde j r : d j r = u j r - v j r := by
    change u j r + (-1) * v j r = _
    ring
  by_contra! hbad
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ hm
  have hmpos : 0 < m c :=
    (show 0 < d i s by rw [hde]; linarith).trans_le ((hdm i s).trans (hmax hs))
  have hl' : m a ≤ 0 := max_le (by rw [hde]; linarith [hl 0]) (by rw [hde]; linarith [hl 1])
  have hr' : m b ≤ 0 := max_le (by rw [hde]; linarith [hr 0]) (by rw [hde]; linarith [hr 1])
  have hc' : c ∈ Ioo a b := by
    refine ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩
    · intro he
      rw [← he] at hmpos
      linarith
    · intro he
      rw [he] at hmpos
      linarith
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, m c = d j c := by
    rcases le_total (d 0 c) (d 1 c) with h | h
    · exact ⟨1, max_eq_right h⟩
    · exact ⟨0, max_eq_left h⟩
  have hmaxj : IsMaxOn (d j) (Icc a b) c :=
    fun r hr => (hdm j r).trans ((hmax hr).trans_eq hj)
  have hloc := hmaxj.isLocalMax (Icc_mem_nhds hc'.1 hc'.2)
  have hcpos := hpos hc
  have hz := hloc.deriv_eq_zero
  have hsec := hloc.deriv_deriv_nonpos ((hd j).hasDeriv hcpos).continuousAt
  have hdif : diffusion w (d j) c ≤ 0 := by
    unfold diffusion
    rw [hz, mul_zero, mul_zero, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hsec
  have hdiag : 2 * k < diagonal w k j c := by
    refine lt_of_lt_of_le ?_ (sq_le_diagonal w k j c)
    nlinarith [mul_pos (show 0 < k by linarith) (sub_pos.mpr hk)]
  have hjpos : 0 < d j c := hj ▸ hmpos
  have hoff := mul_le_mul_of_nonneg_left ((hdm j.rev c).trans_eq hj) (show 0 ≤ 2 * k by linarith)
  have hlt : row w k d j c < 0 := by
    unfold row
    linarith [mul_pos (sub_pos.mpr hdiag) hjpos]
  have hge : 0 ≤ row w k d j c := by
    dsimp only [d]
    rw [row_add hu hn j hcpos, row_const_mul (-1) hv j hcpos]
    linarith [hrow j c hc']
  linarith

/-- Multipliers that put the mode system into cooperative form. -/
def sign (σ : ℝ) (i : Fin 2) : ℝ := if i = 0 then 1 else -σ

theorem abs_sign {σ : ℝ} (hσ : σ ^ 2 = 1) (i : Fin 2) : |sign σ i| = 1 := by
  have h : (σ - 1) * (σ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · have he : σ = 1 := by linarith
    simp [sign, he, apply_ite abs]
  · have he : σ = -1 := by linarith
    simp [sign, he]

/-- The projections of a regular mode have two continuous derivatives for positive radius. -/
theorem component_smooth {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} {σ p q A : ℝ}
    {f u u' : ℝ → ℝ²} (hf : IsModeSource p q A f) (hu : IsRegularMode w k σ f u u')
    (i : Fin 2) : Smooth (fun r => u r i) := by
  have hc := GLSolvability.IsModeSolution.contDiffOn hw.toGL isOpen_Ioi subset_rfl hf.continuousOn hu.solution
  exact (EuclideanSpace.proj i : ℝ² →L[ℝ] ℝ).contDiff.comp_contDiffOn hc

private theorem component_derivatives {w : ℝ → ℝ} {k : ℕ} {σ : ℝ}
    {f u u' : ℝ → ℝ²} (hu : IsRegularMode w k σ f u u') (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    deriv (fun s => u s i) r = u' r i ∧
    deriv (deriv (fun s => u s i)) r = f r i - (r⁻¹ + 2 * (deriv w r / w r)) * u' r i +
      (r ^ 2)⁻¹ * GLSolvability.modeCoupling k σ (w r ^ 2 * r ^ 2) (u r) i := by
  let P : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
  have h₁ (s : ℝ) (hs : 0 < s) : deriv (fun x => u x i) s = u' s i :=
    (P.hasFDerivAt.comp_hasDerivAt s (hu.solution s hs).1).deriv
  have h₂ := (P.hasFDerivAt.comp_hasDerivAt r (hu.solution r hr).2).deriv
  have he : deriv (fun s => u s i) =ᶠ[𝓝 r] fun s => u' s i := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using h₁ s hs
  refine ⟨h₁ r hr, he.deriv_eq.trans ?_⟩
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at h₂
  exact h₂

/-- The original system, projected, rescaled and put into cooperative form. -/
theorem row_of_solution {w : ℝ → ℝ} (hw : IsVortexProfile w) {k : ℕ} {σ p q A : ℝ}
    {f u u' : ℝ → ℝ²} (hf : IsModeSource p q A f) (hu : IsRegularMode w k σ f u u')
    (hσ : σ ^ 2 = 1) (i : Fin 2) {r : ℝ} (hr : 0 < r) :
    row w k (fun j s => sign σ j * u s j) i r = r ^ 2 * (sign σ i * f r i) := by
  obtain ⟨h₁, h₂⟩ := component_derivatives hu i hr
  rw [row, diffusion_const_mul (sign σ i) (component_smooth hw hf hu i) hr, diffusion, h₁, h₂, drift]
  have he : (σ - 1) * (σ + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with he | he
  · have h : σ = 1 := by linarith
    subst σ
    fin_cases i <;> simp [sign, diagonal, GLSolvability.modeCoupling_apply] <;> field_simp [hr.ne'] <;> ring
  · have h : σ = -1 := by linarith
    subst σ
    fin_cases i <;> simp [sign, diagonal, GLSolvability.modeCoupling_apply] <;> field_simp [hr.ne'] <;> ring

end GPFilament.HighMode
