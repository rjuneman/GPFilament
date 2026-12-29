/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftGramCoreDerivative
public import GPFilament.Linear.LiftGramExteriorDerivative
public import GPFilament.Linear.LiftGramValueCore
public import GPFilament.Linear.LiftGramIntegral
public import GPFilament.Linear.LiftGramVortex

/-! # Integrated bounds for translation Gram entries -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff

namespace GPFilament.LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem gram_radius_ge_one {w K P B μ t} (H : IsLiftBackground w K P B μ t) : 1 ≤ B.R := by
  linarith [H.scales.2.2.2.2.2.1,H.scales.2.2.2.2.2.2.2.1]

set_option maxHeartbeats 1000000 in
theorem gram_integrated_value {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 → ∀ s,
      |B.liftGram t s 0 1 - Real.pi * speed B.γ t * w B.R ^ 2| ≤ C * (Real.sqrt B.ε + B.R⁻¹) := by
  obtain ⟨A,hA,hcore⟩ := gram_core_value_error hw K
  obtain ⟨D,hD,hext⟩ := gram_exterior_value_error hw K P
  let M := A * max 1 K ^ 3 + D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨3 * Real.pi * M,by positivity,?_⟩
  intro B μ t H hd he s
  have hR := gram_radius_ge_one H
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hρ : 0 ≤ Real.sqrt B.ε + B.R⁻¹ := by positivity
  have hW : Continuous (gramVortexDensity w) := by
    have hg := hw.toGL.contDiff_vortex.continuous_fderiv (by simp)
    exact (continuous_const.mul (hg.clm_apply continuous_const)).inner (hg.clm_apply continuous_const)
  have hW₀ : IntegrableOn (gramVortexDensity w) (ball 0 B.R) :=
    (hW.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hg := (gram_density_smooth H.toIsMovingTube 0 1).continuousOn
  have hg₀ : IntegrableOn (gramDensity B 0 1 s t) (ball 0 B.R) :=
    ((hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ show ((s,t),y) ∈ (univ ×ˢ Icc 0 B.T) ×ˢ closedBall 0 B.R from
        ⟨⟨mem_univ _,ht⟩,hy⟩)).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hbase : (∫ y in ball (0 : ℝ²) B.R, gramVortexDensity w y) = Real.pi * w B.R ^ 2 :=
    lift_vortex_pairing_integral hw (zero_le_one.trans hR)
  have heq : B.liftGram t s 0 1 - Real.pi * speed B.γ t * w B.R ^ 2 =
      ∫ y in ball 0 B.R, gramDensity B 0 1 s t y - speed B.γ t * gramVortexDensity w y := by
    rw [integral_sub hg₀ (hW₀.const_mul _),integral_const_mul,hbase]
    unfold FilamentData.liftGram gramDensity
    ring
  rw [heq]
  refine (gram_integral_le_envelope hR (mul_nonneg hM hρ) (fun y hy ↦ ?_)).trans_eq (by ring)
  by_cases hr : B.r₁ ≤ ‖y‖
  · have hr' := H.scales.2.2.2.2.2.1.trans hr
    rw [gramEnvelope,max_eq_right hr',inv_pow,← div_eq_mul_inv]
    exact (hext H hd he s y hr hy).trans <|
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ A * max 1 K ^ 3)) hρ) (by positivity)
  · have hRK : max 1 ‖y‖ ≤ max 1 K := max_le_max_left _ ((le_of_not_ge hr).trans H.scales.2.2.2.2.2.2.1)
    have hG : 0 < max 1 ‖y‖ := zero_lt_one.trans_le (le_max_left _ _)
    rw [gramEnvelope,inv_pow,← div_eq_mul_inv]
    refine (hcore H he s y (le_of_not_ge hr) hy).trans ((le_div_iff₀ (pow_pos hG _)).2 ?_)
    calc
      _ ≤ A * Real.sqrt B.ε * (max 1 K) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG.le hRK 3) (by positivity)
      _ = (A * max 1 K ^ 3) * Real.sqrt B.ε := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_right hD) (le_add_of_nonneg_right (inv_nonneg.mpr (zero_le_one.trans hR)))
        (Real.sqrt_nonneg _) hM

theorem gram_section_density_smooth {K : ℝ} {B : FilamentData} (H : IsMovingTube K B)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (s : ℝ) (i j : Fin 2) (p : GramParameter) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ² ↦
      p.sectionFn (fun u v ↦ gramDensity B i j u v z.2) s t z.1)
      (p.domain B.T ×ˢ closedBall 0 B.R) := by
  let G (z : (ℝ × ℝ) × ℝ²) := gramDensity B i j z.1.1 z.1.2 z.2
  let U := ((univ : Set ℝ) ×ˢ Icc 0 B.T) ×ˢ closedBall (0 : ℝ²) B.R
  have hG : ContDiffOn ℝ ∞ G U := gram_density_smooth H i j
  cases p with
  | along =>
    let A (z : ℝ × ℝ²) := ((z.1,t),z.2)
    have hA : ContDiff ℝ ∞ A := (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    have hm : MapsTo A ((univ : Set ℝ) ×ˢ closedBall (0 : ℝ²) B.R) U :=
      fun z hz ↦ ⟨⟨mem_univ _,ht⟩,hz.2⟩
    change ContDiffOn ℝ ∞ (G ∘ A) ((univ : Set ℝ) ×ˢ closedBall (0 : ℝ²) B.R)
    exact hG.comp hA.contDiffOn hm
  | time =>
    let A (z : ℝ × ℝ²) := ((s,z.1),z.2)
    have hA : ContDiff ℝ ∞ A := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have hm : MapsTo A (Icc 0 B.T ×ˢ closedBall (0 : ℝ²) B.R) U :=
      fun z hz ↦ ⟨⟨mem_univ _,hz.1⟩,hz.2⟩
    change ContDiffOn ℝ ∞ (G ∘ A) (Icc 0 B.T ×ˢ closedBall (0 : ℝ²) B.R)
    exact hG.comp hA.contDiffOn hm

set_option maxHeartbeats 1000000 in
theorem gram_integrated_derivative {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d ≤ 1 → B.ε ≤ 1 →
      K * B.ε * |Real.log B.ε| ≤ 1 →
      ∀ s i j, |deriv (fun u ↦ B.liftGram t u i j) s| ≤ C ∧
        |derivWithin (fun u ↦ B.liftGram u s i j) (Icc 0 B.T) t| ≤ C := by
  obtain ⟨A,hA,hcore⟩ := gram_core_derivative hw K
  obtain ⟨D,hD,hext⟩ := gram_exterior_derivative hw K P
  let M := A * max 1 K ^ 3 + D
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨3 * Real.pi * M,by positivity,?_⟩
  intro B μ t H hd he hs s i j
  have ht := H.scales.2.2.2.2.2.2.2.2
  have hT := H.toIsMovingTube.positive.2.1
  have hR := gram_radius_ge_one H
  have hb (p : GramParameter) : |derivWithin (p.sectionFn (fun u v ↦ B.liftGram v u i j) s t)
      (p.domain B.T) (p.point s t)| ≤ 3 * Real.pi * M := by
    let S := p.domain B.T
    let x := p.point s t
    let F (z : ℝ × ℝ²) := p.sectionFn (fun u v ↦ gramDensity B i j u v z.2) s t z.1
    have hx : x ∈ S := p.mem_domain ht
    have huniq := p.uniqueDiff_domain hT
    have hF : ContDiffOn ℝ ∞ F (S ×ˢ closedBall 0 B.R) :=
      gram_section_density_smooth H.toIsMovingTube ht s i j p
    have hder := gram_integral_derivative (p.convex_domain B.T) huniq
      (zero_lt_one.trans_le hR) hF hx
    have hEq : (fun a ↦ ∫ y in ball 0 B.R, F (a,y)) =
        p.sectionFn (fun u v ↦ B.liftGram v u i j) s t := by
      cases p <;> rfl
    rw [← hEq,hder.derivWithin (huniq x hx)]
    apply gram_integral_le_envelope hR hM
    intro y hy
    by_cases hr : B.r₁ ≤ ‖y‖
    · obtain ⟨c,hc,hcB⟩ := hext H hd he p s i j y hr hy
      change HasDerivWithinAt (fun a ↦ F (a,y)) c S x at hc
      rw [hc.derivWithin (huniq x hx),gramEnvelope,max_eq_right (H.scales.2.2.2.2.2.1.trans hr),
        inv_pow,← div_eq_mul_inv]
      have hMD : D ≤ M := le_add_of_nonneg_left (by positivity : 0 ≤ A * max 1 K ^ 3)
      exact hcB.trans (div_le_div_of_nonneg_right hMD (by positivity))
    · have hRK : max 1 ‖y‖ ≤ max 1 K := max_le_max_left _
        ((le_of_not_ge hr).trans H.scales.2.2.2.2.2.2.1)
      have hG : 0 < max 1 ‖y‖ := zero_lt_one.trans_le (le_max_left _ _)
      obtain ⟨c,hc,hcB⟩ := hcore H hd hs p s i j y (le_of_not_ge hr) hy
      change HasDerivWithinAt (fun a ↦ F (a,y)) c S x at hc
      rw [hc.derivWithin (huniq x hx),gramEnvelope,inv_pow,← div_eq_mul_inv]
      exact hcB.trans ((le_div_iff₀ (pow_pos hG _)).2
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG.le hRK 3) hA).trans (le_add_of_nonneg_right hD)))
  exact ⟨by simpa only [GramParameter.sectionFn,GramParameter.domain,GramParameter.point,derivWithin_univ]
      using hb .along, hb .time⟩

end GPFilament.LiftSize

end
