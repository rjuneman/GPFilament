/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.TubeBackground

/-! # Restriction and elementary estimates for the lift background -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftBackground

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem restrict_tube {K C L ρ ρ' lam : ℝ} {γ e₁ e₂ : ℝ → ℝ³}
    (h : IsControlledTube K L ρ lam γ e₁ e₂)
    (hρ' : 0 < ρ') (hρ : ρ' ≤ ρ) (hKC : K ≤ C) :
    IsControlledTube C L ρ' lam γ e₁ e₂ :=
  ⟨h.period, h.framed, h.periodic,
    h.radius.mono hρ' hρ h.period (h.framed.smooth.of_le (by simp)) h.periodic.1,
    fun s ↦ (mul_le_mul_of_nonneg_right hρ (norm_nonneg _)).trans (h.curvature s),
    fun s ↦ ((mul_le_mul_of_nonneg_right hρ (abs_nonneg _)).trans (h.connection s)).trans
      (mul_le_mul_of_nonneg_right hKC h.framed.pos.le)⟩

theorem restrict_moving {K C d' : ℝ} {B : FilamentData}
    (h : IsMovingTube K B) (hd' : d' ∈ Ioc 0 B.d) (hKC : K ≤ C) :
    IsMovingTube C {B with d := d'} := by
  refine ⟨⟨h.positive.1,h.positive.2.1,h.positive.2.2.1,hd'.1⟩,
    h.frameSmooth,h.fieldSmooth,fun t ht ↦ ?_⟩
  exact restrict_tube (h.tubes t ht)
    (div_pos (mul_pos (by norm_num) hd'.1) h.positive.2.2.1)
    (div_le_div_of_nonneg_right (by gcongr; exact hd'.2) h.positive.2.2.1.le) hKC

theorem radius_le {B : FilamentData} {d' : ℝ} (he : 0 < B.ε) (hd' : d' ≤ B.d) :
    8 * d' / B.ε ≤ 8 * B.d / B.ε :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (by norm_num)) he.le

theorem curvature_le {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (h : IsTubeBackground w K P B μ t) (s : ℝ) :
    ‖normalCurvature (speed B.γ t / B.ε) (B.curve t) (B.e₁ · t) (B.e₂ · t) s‖ ≤
      (16 * B.d)⁻¹ * B.ε := by
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have H := (h.tubes t h.scales.2.2.2).curvature s
  rw [div_mul_eq_mul_div, div_le_iff₀ he] at H
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 16 * B.d)]
  linarith only [H]

theorem connection_le {w : ℝ → ℝ} {K : ℝ} {P : ℕ} {B : FilamentData}
    {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}
    (h : IsTubeBackground w K P B μ t) (s : ℝ) :
    |frameConnection (B.e₁ · t) (B.e₂ · t) s| ≤ K ^ 2 / (8 * B.d) := by
  have hK := h.positive.1.le.trans h.scales.1
  have he := h.positive.2.2.1
  have hd := h.positive.2.2.2
  have H := (h.tubes t h.scales.2.2.2).connection s
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff_of_pos_right he] at H
  apply (le_div_iff₀ (by positivity : 0 < 8 * B.d)).mpr
  rw [mul_comm]
  exact H.trans (by simpa only [pow_two] using mul_le_mul_of_nonneg_left h.speed_mem.2 hK)

theorem distance_at {B : FilamentData} {K t s : ℝ} {y : ℝ²}
    (h : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) (hy : ‖y‖ < 8 * B.d / B.ε) :
    B.dist t (B.point t s y) = ‖y‖ :=
  Exterior.axisDist_tubePoint (h.tubes t ht) s hy

theorem point_of_distance {B : FilamentData} {K t : ℝ} {x : ℝ³}
    (h : IsMovingTube K B) (ht : t ∈ Icc 0 B.T) (hx : B.dist t x < 8 * B.d / B.ε) :
    ∃ (s : ℝ) (y : ℝ²), x = B.point t s y ∧ ‖y‖ = B.dist t x := by
  have hT := h.tubes t ht
  obtain ⟨p,hp,he⟩ := (tubePoint_bijOn hT.framed hT.period hT.periodic.1 hT.radius).surjOn hx
  exact ⟨p.1,p.2,he.symm,by rw [← he]; exact (distance_at h ht (mem_ball_zero_iff.mp hp.2)).symm⟩

end GPFilament.LiftBackground
