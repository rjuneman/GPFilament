/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateSpatialJets
import GPFilament.Linear.StaticLiftSpatialDerivatives
import GPFilament.Linear.LiftTube

/-! # Tangential derivatives of the centered profile and its normal derivative -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open StaticLift LiftStatic

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²

theorem centered_tangent_jets {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y a : ℝ²), y ∈ ball 0 B.R → ‖a‖ ≤ 1 →
        let p : Q := (s,y)
        let F (r : ℝ) := (centeredField B p · r)
        let T (r : ℝ) := tangentDirection B r
        TimeBound (Icc 0 B.T) t (fun r ↦ along (T r) (along (T r) (F r)) p) (C*B.ε^2) ∧
          TimeBound (Icc 0 B.T) t (fun r ↦ along (T r) (along (vertical a) (F r)) p) (C*B.ε/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_field_spatial_jets hw K P d hd
  obtain ⟨G,hG,hGB⟩ := scaled_tangent_time_jets K
  let C := 8*A*G^2+4*A*G
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y a hy ha p F T
  let S := Icc 0 B.T
  let δ := 1+‖y‖
  let D := {q : Q | ‖(dilatedChart δ y q).2‖ < B.R}
  let z : Q := (s,0)
  let g (q : Q) (r : ℝ) := scaledDirection δ y (T r) q
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have he₀ := Ht.scales.2.2.2.1
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hz₀ : dilatedChart δ y z = p := by simp [z,p,dilatedChart]
  have hz : z ∈ D := by change ‖(dilatedChart δ y z).2‖ < B.R; rw [hz₀]; exact mem_ball_zero_iff.mp hy
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth δ y).continuous.snd
  have hpR : ‖y‖ < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos Ht.toIsMovingTube]
  obtain ⟨h₀,h₁⟩ := hAB H ht hBd he hc hl hs hm hpow s y a hy ha
  obtain ⟨hf,hn⟩ := centered_field_chart_jets Ht hd₁ s hy a h₀ h₁
  have hg := (hGB H ht hd' he s y hy a ha).1
  have h₀ (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ ∞ (F r) p :=
    (hAB H hr hBd he hc hl hs hm hpow s y a hy ha).1.normal_smooth_from_scaled
  constructor
  · have hh := ((hf.along hT hD hz ht hg).along hT hD hz ht (hg.mono (by decide : 0 ≤ 1) le_rfl)).timeBound hz ht
    have heq (r : ℝ) (hr : r ∈ S) : along (T r) (along (T r) (F r)) p =
        along (g · r) (along (g · r) (F r ∘ dilatedChart δ y)) z := by
      have h := along_scaled_eventuallyEq (X := T r) hδ.ne' (h₀ r hr)
      change _ = along (scaledDirection δ y (T r)) (along (scaledDirection δ y (T r)) (F r ∘ dilatedChart δ y)) (s,0)
      rw [along_congr_nhds h,along_scaledDirection hδ.ne']
      · rw [hz₀]
      · rw [hz₀]
        exact (along_smooth ((smoothTangentDirection_smooth (H r hr).toIsRateBackground.toIsStaticBackground).contDiffAt.congr_of_eventuallyEq
          (tangentDirection_eq_nhds (H r hr).toIsRateBackground.toIsStaticBackground (p := p) hpR).symm) (h₀ r hr)).differentiableAt (by simp)
    refine (hh.congr ht heq).mono ?_
    calc
      _ = 8*A*G^2*B.ε^2 := by ring
      _ ≤ C*B.ε^2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  · have hh := (hn.along hT hD hz ht hg).timeBound hz ht
    have heq (r : ℝ) (hr : r ∈ S) : along (T r) (along (vertical a) (F r)) p =
        along (g · r) (along (vertical a) (F r) ∘ dilatedChart δ y) z := by
      change _ = along (scaledDirection δ y (T r)) (along (vertical a) (F r) ∘ dilatedChart δ y) z
      rw [along_scaledDirection hδ.ne']
      · rw [hz₀]
      · rw [hz₀]
        exact (along_smooth (X := vertical a) contDiffAt_const (h₀ r hr)).differentiableAt (by simp)
    refine (hh.congr ht heq).mono ?_
    change 2*2^1*(A/δ)*(G*B.ε) ≤ C*B.ε/δ
    calc
      _ = 4*A*G*B.ε/δ := by simp only [div_eq_mul_inv]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he₀.le) hδ.le

/-- The tangent square of the normal derivative of the centered profile. -/
theorem centered_normal_tangent_square {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ s (y a : ℝ²), y ∈ ball 0 B.R → ‖a‖ ≤ 1 →
        let p : Q := (s,y)
        let F (r : ℝ) := along (vertical a) (centeredField B p · r)
        let T (r : ℝ) := tangentDirection B r
        TimeBound (Icc 0 B.T) t (fun r ↦ along (T r) (along (T r) (F r)) p) (C*B.ε^2/(1+‖y‖)) := by
  obtain ⟨A,hA,hAB⟩ := centered_field_spatial_jets hw K P d hd
  obtain ⟨G,hG,hGB⟩ := scaled_tangent_time_jets K
  refine ⟨8*A*G^2,by positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow s y a hy ha p F T
  let S := Icc 0 B.T
  let δ := 1+‖y‖
  let D := {q : Q | ‖(dilatedChart δ y q).2‖ < B.R}
  let z : Q := (s,0)
  let g (q : Q) (r : ℝ) := scaledDirection δ y (T r) q
  have Ht := H t ht
  have hT := Ht.toIsMovingTube.positive.2.1
  have hd' := hBd.trans_le hd.2
  have hd₁ := hd'.trans (by norm_num : (1:ℝ)/4 ≤ 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hz₀ : dilatedChart δ y z = p := by simp [z,p,dilatedChart]
  have hz : z ∈ D := by change ‖(dilatedChart δ y z).2‖ < B.R; rw [hz₀]; exact mem_ball_zero_iff.mp hy
  have hD : IsOpen D := (isOpen_lt continuous_norm continuous_const).preimage (dilatedChart_smooth δ y).continuous.snd
  have hpR : ‖y‖ < Regional.radius B := by
    rw [Regional.radius,LiftGeometry.radius_eq]
    linarith only [mem_ball_zero_iff.mp hy,LiftGeometry.radius_pos Ht.toIsMovingTube]
  obtain ⟨h₀,h₁⟩ := hAB H ht hBd he hc hl hs hm hpow s y a hy ha
  have hn := (centered_field_chart_jets Ht hd₁ s hy a h₀ h₁).2
  have hg := (hGB H ht hd' he s y hy a ha).1
  have h₀ (r : ℝ) (hr : r ∈ S) : ContDiffAt ℝ ∞ (F r) p :=
    along_smooth (X := vertical a) contDiffAt_const (hAB H hr hBd he hc hl hs hm hpow s y a hy ha).1.normal_smooth_from_scaled
  have hh := ((hn.along hT hD hz ht hg).along hT hD hz ht (hg.mono (by decide : 0 ≤ 1) le_rfl)).timeBound hz ht
  have heq (r : ℝ) (hr : r ∈ S) : along (T r) (along (T r) (F r)) p =
      along (g · r) (along (g · r) (F r ∘ dilatedChart δ y)) z := by
    have h := along_scaled_eventuallyEq (X := T r) hδ.ne' (h₀ r hr)
    change _ = along (scaledDirection δ y (T r)) (along (scaledDirection δ y (T r)) (F r ∘ dilatedChart δ y)) (s,0)
    rw [along_congr_nhds h,along_scaledDirection hδ.ne']
    · rw [hz₀]
    · rw [hz₀]
      exact (along_smooth ((smoothTangentDirection_smooth (H r hr).toIsRateBackground.toIsStaticBackground).contDiffAt.congr_of_eventuallyEq
        (tangentDirection_eq_nhds (H r hr).toIsRateBackground.toIsStaticBackground (p := p) hpR).symm) (h₀ r hr)).differentiableAt (by simp)
  refine (hh.congr ht heq).mono ?_
  change 2*2^0*(2*2^1*(A/δ)*(G*B.ε))*(G*B.ε) ≤ 8*A*G^2*B.ε^2/δ
  simp only [div_eq_mul_inv]
  ring_nf
  exact le_rfl

end GPFilament.LiftRate

end
