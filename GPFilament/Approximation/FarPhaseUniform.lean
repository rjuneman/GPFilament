/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseKernel
public import GPFilament.Phase.Quantitative

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.FarPhase

open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def scaledAnnulus : Set ℝ³ := {y | (3/4:ℝ) < ‖y‖ ∧ ‖y‖ < 5/4}

theorem scaledAnnulus_open : IsOpen scaledAnnulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem point_in_scaledAnnulus {x : ℝ³} (hx : 0 < ‖x‖) :
    ‖x‖⁻¹ • x ∈ scaledAnnulus := by
  change (3/4:ℝ) < ‖‖x‖⁻¹ • x‖ ∧ ‖‖x‖⁻¹ • x‖ < 5/4
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hx.le),inv_mul_cancel₀ hx.ne']
  norm_num

theorem norm_lower_of_scaledAnnulus {r : ℝ} (hr : 0 < r) {x : ℝ³}
    (hx : r⁻¹ • x ∈ scaledAnnulus) : (3/4:ℝ)*r < ‖x‖ := by
  have H := hx.1
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_eq_div] at H
  exact (lt_div_iff₀ hr).mp H

def tailBox (B : ℝ) : Set TailData :=
  (closedBall (0:ℝ³) (5/4) \ ball 0 (3/4)) ×ˢ (Icc 0 ((4*B)⁻¹) ×ˢ closedBall (0:ℝ³) B)

theorem tailBox_compact (B : ℝ) : IsCompact (tailBox B) :=
  ((isCompact_closedBall _ _).diff isOpen_ball).prod (isCompact_Icc.prod (isCompact_closedBall _ _))

theorem tailBox_subset {B : ℝ} (hB : 0 < B) : tailBox B ⊆ tailDomain := by
  intro p hp
  rcases hp with ⟨⟨hy₁,hy₀⟩,⟨hμ₀,hμ₁⟩,hc⟩
  have hy : (3/4:ℝ) ≤ ‖p.1‖ := le_of_not_gt (fun h ↦ hy₀ (mem_ball_zero_iff.mpr h))
  have hc' := mem_closedBall_zero_iff.mp hc
  change ‖p.2.1 • p.2.2‖ < ‖p.1‖
  rw [norm_smul,Real.norm_of_nonneg hμ₀]
  calc
    _ ≤ (4*B)⁻¹*B := mul_le_mul hμ₁ hc' (norm_nonneg _) (inv_nonneg.mpr (by positivity))
    _ = 1/4 := by field_simp [hB.ne']
    _ < _ := (by norm_num : (1/4:ℝ) < 3/4).trans_le hy

theorem uniform_tail_jets (B : ℝ) (hB : 0 < B) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ 0, ∀ {S : Set H} {f : H → TailData}, UniqueDiffOn ℝ S → MapsTo f S (tailBox B) →
      JetBound n S f A → JetBound n S (scaledTail ∘ f) C ∧
        JetBound n S (fderiv ℝ scaledTail ∘ f) C := by
  obtain ⟨C,hC,h⟩ := compose_compact_model (H := H) tailDomain_open (tailBox_compact B)
    (tailBox_subset hB) scaledTail_smooth n hA
  have hd := scaledTail_smooth.fderiv_of_isOpen tailDomain_open (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  obtain ⟨D,hD,j⟩ := compose_compact_model (H := H) tailDomain_open (tailBox_compact B)
    (tailBox_subset hB) hd n hA
  exact ⟨max C D,hC.trans (le_max_left _ _),fun hS hm hf ↦
    ⟨(h hS hm hf).mono (le_max_left _ _),(j hS hm hf).mono (le_max_right _ _)⟩⟩

def shiftedKernel (p : TailData) : ℝ³ :=
  inverseSquare (p.1-p.2.1 • p.2.2)

theorem shiftedKernel_smooth : ContDiffOn ℝ ∞ shiftedKernel tailDomain := by
  apply inverseSquare_smooth.comp
    (contDiff_fst.sub ((contDiff_fst.comp contDiff_snd).smul (contDiff_snd.comp contDiff_snd))).contDiffOn
  intro p hp
  apply mem_compl_singleton_iff.mpr
  intro he
  exact (not_lt_of_ge (le_of_eq (congrArg norm (sub_eq_zero.mp he)))) hp

theorem uniform_shifted_jets (B : ℝ) (hB : 0 < B) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ 0, ∀ {S : Set H} {f : H → TailData}, UniqueDiffOn ℝ S → MapsTo f S (tailBox B) →
      JetBound n S f A → JetBound n S (shiftedKernel ∘ f) C ∧
        JetBound n S (fderiv ℝ shiftedKernel ∘ f) C := by
  obtain ⟨C,hC,h⟩ := compose_compact_model (H := H) tailDomain_open (tailBox_compact B)
    (tailBox_subset hB) shiftedKernel_smooth n hA
  have hd := shiftedKernel_smooth.fderiv_of_isOpen tailDomain_open (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  obtain ⟨D,hD,j⟩ := compose_compact_model (H := H) tailDomain_open (tailBox_compact B)
    (tailBox_subset hB) hd n hA
  exact ⟨max C D,hC.trans (le_max_left _ _),fun hS hm hf ↦
    ⟨(h hS hm hf).mono (le_max_left _ _),(j hS hm hf).mono (le_max_right _ _)⟩⟩

theorem uniform_regular_jets {ρ : ℝ} (hρ : 0 < ρ) (R : ℝ) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ 0, ∀ {S : Set H} {f : H → ℝ³}, UniqueDiffOn ℝ S → MapsTo f S (closedBall 0 R) →
      JetBound n S f A → JetBound n S (regularKernel ρ ∘ f) C ∧
        JetBound n S (fderiv ℝ (regularKernel ρ) ∘ f) C := by
  have hs := regularKernel_smooth hρ
  have hd := hs.fderiv_right (by simp : (∞:WithTop ℕ∞)+1 ≤ ∞)
  obtain ⟨C,hC,h⟩ := compose_compact_model (H := H) isOpen_univ (isCompact_closedBall (0:ℝ³) R)
    (subset_univ _) hs.contDiffOn n hA
  obtain ⟨D,hD,j⟩ := compose_compact_model (H := H) isOpen_univ (isCompact_closedBall (0:ℝ³) R)
    (subset_univ _) hd.contDiffOn n hA
  exact ⟨max C D,hC.trans (le_max_left _ _),fun hS hm hf ↦
    ⟨(h hS hm hf).mono (le_max_left _ _),(j hS hm hf).mono (le_max_right _ _)⟩⟩

theorem uniform_inverse_square (n : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ 0, ∀ {S : Set H} {f : H → ℝ³}, UniqueDiffOn ℝ S → MapsTo f S scaledAnnulus →
      JetBound n S f A → JetBound n S (inverseSquare ∘ f) C ∧
        JetBound n S (fderiv ℝ inverseSquare ∘ f) C := by
  let T : Set ℝ³ := closedBall 0 (5/4) \ ball 0 (3/4)
  have hc : IsCompact T := (isCompact_closedBall _ _).diff isOpen_ball
  have hv : T ⊆ ({0}ᶜ : Set ℝ³) := by
    intro x hx
    apply mem_compl_singleton_iff.mpr
    intro e
    exact hx.2 (e ▸ mem_ball_self (by norm_num : (0:ℝ) < 3/4))
  have hU : IsOpen ({0}ᶜ : Set ℝ³) := isClosed_singleton.isOpen_compl
  obtain ⟨C,hC,h⟩ := compose_compact_model (H := H) hU hc hv inverseSquare_smooth n hA
  obtain ⟨D,hD,j⟩ := compose_compact_model (H := H) hU hc hv
    (inverseSquare_smooth.fderiv_of_isOpen hU (by simp)) n hA
  refine ⟨max C D,hC.trans (le_max_left _ _),fun hS hm hf ↦ ?_⟩
  have hmap : MapsTo _ _ T := fun x hx ↦ ⟨mem_closedBall_zero_iff.mpr (hm hx).2.le,
    fun h ↦ (not_lt_of_ge (hm hx).1.le) (mem_ball_zero_iff.mp h)⟩
  exact ⟨(h hS hmap hf).mono (le_max_left _ _),(j hS hmap hf).mono (le_max_right _ _)⟩

end GPFilament.FarPhase
