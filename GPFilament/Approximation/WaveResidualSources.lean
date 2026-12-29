/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.WaveResidualCommon

@[expose] public noncomputable section

open Set Metric Function

namespace GPFilament.WaveResidual

open ProfileUpdate SymbolCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {w : ℝ → ℝ} {k : ℕ}

structure MassEnvelopes (d : Data P w k) (V : Set ℝ²) (B : ℝ) : Prop where
  defect : Envelope k (uSet d.S) V (fun _ y ↦ 1-w ‖y‖^2) (fun y ↦ B*(scale y)⁻¹^2)
  perturbation : Envelope k (uSet d.S) V (fun v y ↦ d.q v y-w ‖y‖^2) (fun y ↦ B*d.ε*d.G*(scale y)⁻¹)
  mass : Envelope k (uSet d.S) V d.q (fun _ ↦ B)

theorem mass_envelopes (hw : IsVortexProfile w) (k : ℕ) :
    ∃ B ≥ 0, ∀ d : Data P w k, MassEnvelopes d d.V₀ B ∧ MassEnvelopes d d.V₁ B := by
  obtain ⟨⟨A,hA,hQ⟩,⟨B,hB,hD⟩⟩ := core_mass_bounds hw (k := k) (N := k+2) (by omega)
  obtain ⟨⟨A',hA',hQ'⟩,⟨B',hB',hD'⟩⟩ := outer_mass_bounds hw (k := k) (N := k+2) (by omega)
  obtain ⟨C,hC,hW⟩ := core_vortex_defect_symbol (Q := ℝ × (ℝ × P)) hw k
  obtain ⟨C',hC',hW'⟩ := vortex_defect_symbol (Q := ℝ × (ℝ × P)) hw k
  let L := A+6*B+A'+B'+C+C'
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L,hL,fun d ↦ ?_⟩
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod d.scale.unique
  have eqQ {V : Set ℝ²} (hV : V ⊆ d.V) (z : (ℝ × (ℝ × P)) × ℝ²) (hz : z ∈ uSet d.S ×ˢ V) :=
    d.q_eq hw hz.1 (hV hz.2)
  have changeDef {V : Set ℝ²} {E : ℝ} (hE : E ≤ L)
      (H : IsSymbol k E (-2) (uSet d.S) V (fun _ y ↦ 1-w ‖y‖^2)) :
      Envelope k (uSet d.S) V (fun _ y ↦ 1-w ‖y‖^2) (fun y ↦ L*(scale y)⁻¹^2) := by
    refine (Envelope.ofSymbol H).mono (fun y hy ↦ ?_)
    rw [show (-2:ℝ) = -(2:ℕ) by norm_num,Real.rpow_neg (scale_pos y).le,Real.rpow_natCast,inv_pow]
    exact mul_le_mul_of_nonneg_right hE (inv_nonneg.mpr (sq_nonneg _))
  have hε := d.scale.scales.2.1
  have hG := zero_le_one.trans d.scale.scales.1
  constructor
  · refine ⟨changeDef (by dsimp [L]; linarith) (hW hu),?_,?_⟩
    · refine ((Envelope.ofSymbol (hD d.input d.good)).congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
      · simp only [uncurry,eqQ d.V₀_sub z hz]
      · change B*(d.ε*d.G)*scale y^0 ≤ L*d.ε*d.G*(scale y)⁻¹
        rw [Real.rpow_zero,mul_one,← div_eq_mul_inv,le_div_iff₀ (scale_pos y)]
        have hr : scale y ≤ 6 := by dsimp [scale]; linarith [mem_ball_zero_iff.mp hy]
        have H := mul_le_mul_of_nonneg_left hr (show 0 ≤ B*(d.ε*d.G) by positivity)
        have H' := mul_le_mul_of_nonneg_right (show 6*B ≤ L by dsimp [L]; linarith) (mul_nonneg hε.le hG)
        linarith only [H,H']
    · refine ((Envelope.ofSymbol (hQ d.input d.good)).congr (g := d.q) (fun z hz ↦ (eqQ d.V₀_sub z hz).symm)).mono
        (fun y hy ↦ ?_)
      change A*1*scale y^0 ≤ L
      rw [Real.rpow_zero,mul_one,mul_one]
      dsimp [L]
      linarith
  · refine ⟨changeDef (by dsimp [L]; linarith)
      (hW' hu d.V₁_open (fun y hy ↦ (by norm_num : (1:ℝ) ≤ 3).trans hy.1.le)),?_,?_⟩
    · refine ((Envelope.ofSymbol (hD' d.input d.good)).congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
      · simp only [uncurry,eqQ d.V₁_sub z hz]
      · change B'*(d.ε*d.G)*scale y^(-1:ℝ) ≤ _
        rw [Real.rpow_neg_one,mul_assoc L]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith)
          (mul_nonneg hε.le hG)) (inv_nonneg.mpr (scale_pos y).le)
    · refine ((Envelope.ofSymbol (hQ' d.input d.good)).congr (g := d.q) (fun z hz ↦ (eqQ d.V₁_sub z hz).symm)).mono
        (fun y hy ↦ ?_)
      change A'*1*scale y^0 ≤ L
      rw [Real.rpow_zero,mul_one,mul_one]
      dsimp [L]
      linarith

theorem MassEnvelopes.mono {d : Data P w k} {V : Set ℝ²} {B C : ℝ}
    (h : MassEnvelopes d V B) (hBC : B ≤ C) : MassEnvelopes d V C := by
  have hε := d.scale.scales.2.1.le
  have hG := zero_le_one.trans d.scale.scales.1
  exact ⟨h.defect.mono (fun _ _ ↦ mul_le_mul_of_nonneg_right hBC (sq_nonneg _)),
    h.perturbation.mono (fun y hy ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hε) hG) (inv_nonneg.mpr (scale_pos y).le)),
    h.mass.mono (fun _ _ ↦ hBC)⟩

end GPFilament.WaveResidual
