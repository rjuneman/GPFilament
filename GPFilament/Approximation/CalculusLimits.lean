/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.CalculusDerivatives
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-! # Taking limits of derivatives on a normal line -/

@[expose] public noncomputable section

open Set Filter Metric Function
open scoped Topology ContDiff

namespace GPFilament.SymbolCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise bounded second derivatives give a locally uniform bound on a dense
open set. On that set the mean value theorem identifies the limiting first derivative. -/
theorem deriv_eq_of_pointwise_limits {U : Set ℝ} (hU : IsOpen U)
    {F G H : ℕ → ℝ → E} {f g : ℝ → E}
    (hF : ∀ n x, x ∈ U → HasDerivAt (F n) (G n x) x)
    (hG : ∀ n x, x ∈ U → HasDerivAt (G n) (H n x) x)
    (hH : ∀ n, ContinuousOn (H n) U)
    (hf : ∀ x ∈ U, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x)))
    (hg : ∀ x ∈ U, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)))
    (hb : ∀ x ∈ U, BddAbove (range fun n ↦ ‖H n x‖))
    (hf' : ContDiffOn ℝ 1 f U) (hg' : ContinuousOn g U) :
    EqOn (deriv f) g U := by
  let : BaireSpace U := hU.baireSpace
  let S (N : ℕ) : Set U := {x | ∀ n, ‖H n x‖ ≤ (N:ℝ)}
  have hS (N : ℕ) : IsClosed (S N) := by
    have hEq : S N = ⋂ n, {x : U | ‖H n x‖ ≤ (N:ℝ)} := by ext x; simp [S]
    rw [hEq]
    exact isClosed_iInter fun n ↦
      isClosed_le ((continuousOn_iff_continuous_domRestrict.mp (hH n)).norm) continuous_const
  have hSU : (⋃ N, S N) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨B,hB⟩ := hb x x.property
    obtain ⟨N,hN⟩ := exists_nat_ge B
    exact mem_iUnion.mpr ⟨N,fun n ↦ (hB (mem_range_self n)).trans hN⟩
  have hdense := dense_iUnion_interior_of_closed hS hSU
  have hc : ContinuousOn (deriv f) U := hf'.continuousOn_deriv_of_isOpen hU (by norm_num)
  have he : EqOn ((deriv f) ∘ ((↑) : U → ℝ)) (g ∘ ((↑) : U → ℝ)) (⋃ N, interior (S N)) := by
    intro x hx
    obtain ⟨N,hN⟩ := mem_iUnion.mp hx
    have hSet : IsOpen (((↑) : U → ℝ) '' interior (S N)) :=
      hU.isOpenMap_subtypeVal _ isOpen_interior
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hSet x ⟨x,hN,rfl⟩
    have hb' (t : ℝ) (ht : t ∈ ball (x:ℝ) r) : t ∈ U ∧ ∀ n, ‖H n t‖ ≤ (N:ℝ) := by
      obtain ⟨z,hz,rfl⟩ := hball ht
      exact ⟨z.property,interior_subset hz⟩
    change deriv f (x:ℝ) = g (x:ℝ)
    apply HasDerivAt.deriv
    rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε hε
    let δ := min r (ε / ((N:ℝ)+1))
    have hδ : 0 < δ := lt_min hr (div_pos hε (by positivity))
    have hδr : δ ≤ r := min_le_left _ _
    have hδB : (N:ℝ)*δ ≤ ε := by
      have hh := (le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp (min_le_right r (ε/((N:ℝ)+1)))
      linarith
    have hsmall : ball (x:ℝ) δ ⊆ ball (x:ℝ) r := ball_subset_ball hδr
    have hcx : (x:ℝ) ∈ ball (x:ℝ) δ := mem_ball_self hδ
    have hG' (n : ℕ) (t : ℝ) (ht : t ∈ ball (x:ℝ) δ) :
        ‖G n t - G n x‖ ≤ ε := by
      have h := (convex_ball (x:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ (hG n z (hb' z (hsmall hz)).1).hasDerivWithinAt)
        (fun z hz ↦ (hb' z (hsmall hz)).2 n) hcx ht
      exact h.trans ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.mp ht).le (Nat.cast_nonneg N)).trans hδB)
    filter_upwards [ball_mem_nhds (x:ℝ) hδ] with t ht
    have hM (n : ℕ) : ‖F n t - F n x - (t-(x:ℝ)) • G n x‖ ≤ ε * ‖t-(x:ℝ)‖ := by
      let J (z : ℝ) := F n z - (z-(x:ℝ)) • G n x
      have hJ (z : ℝ) (hz : z ∈ ball (x:ℝ) δ) :
          HasDerivWithinAt J (G n z - G n x) (ball (x:ℝ) δ) z := by
        have hL : HasDerivAt (fun z : ℝ ↦ (z-(x:ℝ)) • G n x) (G n x) z := by
          simpa using ((hasDerivAt_id z).sub_const (x:ℝ)).smul_const (G n x)
        exact ((hF n z (hb' z (hsmall hz)).1).sub hL).hasDerivWithinAt
      have h := (convex_ball (x:ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
        hJ (hG' n) hcx ht
      simpa only [J,sub_self,zero_smul,sub_zero,sub_right_comm] using h
    exact le_of_tendsto
      ((((hf t (hb' t (hsmall ht)).1).sub (hf x x.property)).sub
        ((hg x x.property).const_smul (t-(x:ℝ)))).norm) (.of_forall hM)
  intro x hx
  let xU : U := ⟨x,hx⟩
  have h := he.closure (continuousOn_iff_continuous_domRestrict.mp hc) (continuousOn_iff_continuous_domRestrict.mp hg')
  exact h (hdense xU)

end GPFilament.SymbolCalculus
