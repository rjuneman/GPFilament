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
variable {w : ℝ → ℝ} {k : ℕ} (d : Data P w k)

abbrev Data.Wlog := logJets d.W (d.jet d.W)

theorem outer_log_bounds (hw : IsVortexProfile w) (k : ℕ) :
    ∃ B ≥ 0, ∀ d : Data P w k, (Envelope k (uSet d.S) d.V₁ (d.Wlog .along) (fun _ ↦ 0)) ∧
    (∀ i, Envelope k (uSet d.S) d.V₁ (d.Wlog (.normal i)) (fun y ↦ B*(SymbolCalculus.scale y)⁻¹)) ∧
    (∀ i, Envelope k (uSet d.S) d.V₁ (jetRe d.Wlog (.normal i)) (fun y ↦ B*(SymbolCalculus.scale y)⁻¹^3)) := by
  obtain ⟨B,hB,H⟩ := vortex_log_jets (Q := ℝ × (ℝ × P)) hw k
  refine ⟨B,hB,fun d ↦ ?_⟩
  have hu : UniqueDiffOn ℝ (uSet d.S) := uniqueDiffOn_univ.prod d.scale.unique
  refine ⟨?_,fun i ↦ ?_,fun i ↦ ?_⟩
  · have H := (Envelope.const (Q := ℝ × (ℝ × P)) (S := uSet d.S) (D := d.V₁) (m := k) (0:ℂ))
    refine (H.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ by simp)
    exact (log_vortex_normal_eq d.S d.co.τ z.1 z.2).1.symm
  · have H₀ := Envelope.ofSymbol (H hu d.V₁_open (fun _ hy ↦ hy.1) i).1
    refine (H₀.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ by rw [Real.rpow_neg_one])
    exact ((log_vortex_normal_eq d.S d.co.τ z.1 z.2).2 i).symm
  · have H₀ := Envelope.ofSymbol (H hu d.V₁_open (fun _ hy ↦ hy.1) i).2
    refine (H₀.congr (fun z hz ↦ ?_)).mono (fun y hy ↦ ?_)
    · exact congrArg (fun z : ℂ ↦ (z.re : ℂ)) ((log_vortex_normal_eq d.S d.co.τ z.1 z.2).2 i).symm
    · rw [show (-3:ℝ) = -(3:ℕ) by norm_num,Real.rpow_neg (scale_pos y).le,Real.rpow_natCast,inv_pow]

theorem outer_mu_bounds (hw : IsVortexProfile w) (k : ℕ) :
    ∃ B ≥ 0, ∀ d : Data P w k,
    ScaledJets k d.S d.V₁ d.ε (d.jet d.mu) (fun _ ↦ B*d.ε*d.G) ∧
    ScaledJets k d.S d.V₁ d.ε (jetRe (d.jet d.mu)) (fun y ↦ B*d.ε*d.G/SymbolCalculus.scale y) := by
  choose B hB H using fun i : Direction ↦ exponent_outer_jets (w := w) (k := k) (N := k+2) (by omega) i
  choose C hC J using fun i : Direction ↦ exponent_real_outer_jets (k := k) (N := k+2) hw (by omega) i
  let L := B .along+B (.normal 0)+B (.normal 1)+C .along+C (.normal 0)+C (.normal 1)
  have hB₀ := hB Direction.along
  have hB₁ := hB (Direction.normal 0)
  have hB₂ := hB (Direction.normal 1)
  have hC₀ := hC Direction.along
  have hC₁ := hC (Direction.normal 0)
  have hC₂ := hC (Direction.normal 1)
  have hL : 0 ≤ L := by dsimp [L]; linarith
  refine ⟨L,hL,fun d ↦ ?_⟩
  have hε := d.scale.scales.2.1
  have hG := zero_le_one.trans d.scale.scales.1
  have e₀ : B .along ≤ L := by dsimp [L]; linarith
  have e₁ (i : Fin 2) : B (.normal i) ≤ L := by fin_cases i <;> dsimp [L] <;> linarith
  have e₂ : C .along ≤ L := by dsimp [L]; linarith
  have e₃ (i : Fin 2) : C (.normal i) ≤ L := by fin_cases i <;> dsimp [L] <;> linarith
  constructor
  · refine ⟨fun _ _ ↦ by positivity, ?_,fun i ↦ ?_⟩
    · have h := Envelope.ofSymbol (H .along d.input d.good)
      refine h.mono (fun y hy ↦ ?_)
      change B .along*d.G*SymbolCalculus.scale y^0 ≤ _
      rw [Real.rpow_zero,mul_one,show L*d.ε*d.G/d.ε = L*d.G by field_simp [hε.ne']]
      exact mul_le_mul_of_nonneg_right e₀ hG
    · have h := Envelope.ofSymbol (H (.normal i) d.input d.good)
      refine h.mono (fun y hy ↦ ?_)
      change B (.normal i)*(d.ε*d.G)*SymbolCalculus.scale y^0 ≤ _
      rw [Real.rpow_zero,mul_one,mul_assoc]
      exact mul_le_mul_of_nonneg_right (e₁ i) (mul_nonneg hε.le hG)
  · refine ⟨fun y _ ↦ div_nonneg (by positivity) (scale_pos y).le, ?_,fun i ↦ ?_⟩
    · have h := Envelope.ofSymbol (J .along d.input d.good)
      refine h.mono (fun y hy ↦ ?_)
      change C .along*(d.ε*d.G)*SymbolCalculus.scale y^(-1:ℝ) ≤ L*d.ε*d.G/SymbolCalculus.scale y/d.ε
      rw [Real.rpow_neg_one,show L*d.ε*d.G/SymbolCalculus.scale y/d.ε = L*d.G*(SymbolCalculus.scale y)⁻¹ by
        field_simp [hε.ne',(scale_pos y).ne']]
      have H := mul_le_mul_of_nonneg_right e₂ (mul_nonneg hG (inv_nonneg.mpr (scale_pos y).le))
      have H' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₀ d.hε)
        (mul_nonneg hG (inv_nonneg.mpr (scale_pos y).le))
      nlinarith only [H,H']
    · have h := Envelope.ofSymbol (J (.normal i) d.input d.good)
      refine h.mono (fun y hy ↦ ?_)
      change C (.normal i)*(d.ε*d.G)*SymbolCalculus.scale y^(-1:ℝ) ≤ _
      rw [Real.rpow_neg_one,div_eq_mul_inv,mul_assoc _ d.ε d.G]
      gcongr <;> first | exact e₃ i | exact inv_nonneg.mpr (scale_pos y).le

end GPFilament.WaveResidual
