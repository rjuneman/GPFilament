/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Approximation.FarPhaseRegular

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament.FarPhase
open PhaseKernel

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem tail_reconstruct {x c : ℝ³} {r : ℝ} (hr : 0 < r)
    (hx : ‖r⁻¹ • c‖ < ‖r⁻¹ • x‖) :
    inverseSquare (x-c) = inverseSquare x+(r^3)⁻¹ • scaledTail (r⁻¹ • x,r⁻¹,c) := by
  have H := scaledTail_eq (p := (r⁻¹ • x,r⁻¹,c)) hx
  have H₀ : inverseSquare (r⁻¹ • (x-c)) =
      inverseSquare (r⁻¹ • x)+r⁻¹ • scaledTail (r⁻¹ • x,r⁻¹,c) := by
    rw [smul_sub]
    exact sub_eq_iff_eq_add'.mp H
  have E := congrArg (fun z : ℝ³ ↦ (r^2)⁻¹ • z) H₀
  rw [inverseSquare_scale (inv_pos.mpr hr),inverseSquare_scale (inv_pos.mpr hr),smul_add,
    smul_smul,smul_smul,smul_smul] at E
  have h₂ : (r^2)⁻¹ * ((r⁻¹)^2)⁻¹ = 1 := by field_simp [hr.ne']
  have h₃ : (r^2)⁻¹ * r⁻¹ = (r^3)⁻¹ := by field_simp [hr.ne']
  simpa only [h₂,h₃,one_smul] using E

theorem integral_deriv_periodic {L : ℝ} (_hL : 0 < L) {c : ℝ → ℝ³}
    (hc : ContDiff ℝ ∞ c) (hp : Periodic c L) : ∫ s in (0:ℝ)..L, deriv c s = 0 := by
  have hd := hc.differentiable (by simp)
  have hi := (hc.deriv' (n := ∞)).continuous.intervalIntegrable (μ := volume) 0 L
  rw [intervalIntegral.integral_deriv_eq_sub (fun s hs ↦ hd s) hi]
  have E := hp 0
  rw [zero_add] at E
  rw [E,sub_self]

def bsTail (L : ℝ) (c : ℝ → ℝ³) (p : ℝ³ × ℝ) : ℝ³ :=
  (1/2:ℝ) • ∫ s in (0:ℝ)..L, Field.cross (deriv c s) (scaledTail (p.1,p.2,c s))

def rateTail (L : ℝ) (c g : ℝ → ℝ³) (p : ℝ³ × ℝ) : ℝ :=
  (1/2:ℝ) * ∫ s in (0:ℝ)..L, ⟪Field.cross (g s) (scaledTail (p.1,p.2,c s)),deriv c s⟫_ℝ

def incrementTail (L : ℝ) (c g : ℝ → ℝ³) (p : ℝ³ × ℝ) : ℝ :=
  ∫ σ in (0:ℝ)..1, rateTail L (fun s ↦ c s+σ • g s) g p

def momentRate (L : ℝ) (c g : ℝ → ℝ³) : ℝ³ :=
  (1/2:ℝ) • ∫ s in (0:ℝ)..L, Field.cross (deriv c s) (g s)

def moment (L : ℝ) (c g : ℝ → ℝ³) : ℝ³ :=
  ∫ σ in (0:ℝ)..1, momentRate L (fun s ↦ c s+σ • g s) g

theorem inner_cross_cycle (a b c : ℝ³) :
    ⟪Field.cross a b,c⟫_ℝ = ⟪Field.cross c a,b⟫_ℝ := by
  simp [Field.cross_apply,PiLp.inner_apply,Fin.sum_univ_three,crossProduct]
  ring

theorem bs_exterior {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {c : ℝ → ℝ³}
    (hc : ContDiff ℝ ∞ c) (hp : Periodic c L) {x : ℝ³}
    (hx : ∀ s ∈ Icc 0 L, ‖r⁻¹ • c s‖ < ‖r⁻¹ • x‖) :
    loopBiotSavart L c x = (r^3)⁻¹ • bsTail L c (r⁻¹ • x,r⁻¹) := by
  let V := inverseSquare x
  let B : ℝ³ →L[ℝ] ℝ³ := Field.cross.flip V
  let D (s : ℝ) := Field.cross (deriv c s) (scaledTail (r⁻¹ • x,r⁻¹,c s))
  have h₁ : IntervalIntegrable (fun s ↦ B (deriv c s)) volume 0 L :=
    (B.continuous.comp (hc.deriv' (n := ∞)).continuous).intervalIntegrable _ _
  have hm : MapsTo (fun s ↦ (r⁻¹ • x,r⁻¹,c s)) (Icc 0 L) tailDomain := fun s hs ↦ hx s hs
  have hS : ContinuousOn (fun s ↦ scaledTail (r⁻¹ • x,r⁻¹,c s)) (Icc 0 L) :=
    scaledTail_smooth.continuousOn.comp
      ((continuous_const.prodMk (continuous_const.prodMk hc.continuous)).continuousOn) hm
  have h₂ : IntervalIntegrable D volume 0 L :=
    (show ContinuousOn D (uIcc 0 L) by
      rw [uIcc_of_le hL.le]
      exact (Field.cross.continuous.comp_continuousOn (hc.deriv' (n := ∞)).continuous.continuousOn).clm_apply hS).intervalIntegrable
  have hz : (∫ s in (0:ℝ)..L, B (deriv c s)) = 0 := by
    rw [B.intervalIntegral_comp_comm ((hc.deriv' (n := ∞)).continuous.intervalIntegrable _ _),
      integral_deriv_periodic hL hc hp,map_zero]
  unfold loopBiotSavart bsTail
  rw [smul_comm ((r^3)⁻¹) (1/2:ℝ)]
  congr 1
  calc
    _ = ∫ s in (0:ℝ)..L, B (deriv c s)+(r^3)⁻¹ • D s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hL.le] at hs
      change _ = _ + _
      have H := tail_reconstruct hr (hx s hs)
      dsimp only
      rw [← Field.cross_apply,← map_smul,← inverseSquare,H,map_add,map_smul]
      rfl
    _ = _ := by
      change (∫ s in (0:ℝ)..L, ((fun s ↦ B (deriv c s)) + ((r^3)⁻¹:ℝ) • D) s) =
        (r^3)⁻¹ • ∫ s in (0:ℝ)..L, D s
      have E := intervalIntegral.integral_add h₁ (h₂.smul (r^3)⁻¹)
      rw [hz,zero_add] at E
      exact E.trans (intervalIntegral.integral_smul (a := 0) (b := L) ((r^3)⁻¹ : ℝ) D)

theorem rate_exterior {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {c g : ℝ → ℝ³}
    (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) {x : ℝ³}
    (hx : ∀ s ∈ Icc 0 L, ‖r⁻¹ • c s‖ < ‖r⁻¹ • x‖) :
    loopPhaseRate L c g x = ⟪momentRate L c g,inverseSquare x⟫_ℝ+
      (r^3)⁻¹*rateTail L c g (r⁻¹ • x,r⁻¹) := by
  let V := inverseSquare x
  let B : ℝ³ →L[ℝ] ℝ := (innerSL ℝ (E := ℝ³) V)
  let D (s : ℝ) := ⟪Field.cross (g s) (scaledTail (r⁻¹ • x,r⁻¹,c s)),deriv c s⟫_ℝ
  let P (s : ℝ) := Field.cross (deriv c s) (g s)
  have hc' := (hc.deriv' (n := ∞)).continuous
  have hP : Continuous P := (Field.cross.continuous.comp hc').clm_apply hg.continuous
  have hm : MapsTo (fun s ↦ (r⁻¹ • x,r⁻¹,c s)) (Icc 0 L) tailDomain := fun s hs ↦ hx s hs
  have hS : ContinuousOn (fun s ↦ scaledTail (r⁻¹ • x,r⁻¹,c s)) (Icc 0 L) :=
    scaledTail_smooth.continuousOn.comp
      ((continuous_const.prodMk (continuous_const.prodMk hc.continuous)).continuousOn) hm
  have hD : ContinuousOn D (Icc 0 L) :=
    ((Field.cross.continuous.comp_continuousOn hg.continuous.continuousOn).clm_apply hS).inner hc'.continuousOn
  have hi : IntervalIntegrable D volume 0 L :=
    (by simpa only [uIcc_of_le hL.le] using hD : ContinuousOn D (uIcc 0 L)).intervalIntegrable
  have hPint := hP.intervalIntegrable (μ := volume) 0 L
  have hB := (B.continuous.comp hP).intervalIntegrable (μ := volume) 0 L
  unfold loopPhaseRate
  have he : (∫ s in (0:ℝ)..L, (‖x-c s‖^3)⁻¹ *
    ⟪Field.cross (g s) (x-c s),deriv c s⟫_ℝ) =
    ∫ s in (0:ℝ)..L, B (P s)+(r^3)⁻¹*D s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hL.le] at hs
    change (‖x-c s‖^3)⁻¹ * ⟪Field.cross (g s) (x-c s),deriv c s⟫_ℝ = _
    rw [← real_inner_smul_left,← map_smul,← inverseSquare,tail_reconstruct hr (hx s hs),map_add,map_smul,
      inner_add_left,real_inner_smul_left,inner_cross_cycle]
    simp only [B,innerSL_apply_apply,V,real_inner_comm (inverseSquare x),P,D]
  change (1/2:ℝ) * (∫ s in (0:ℝ)..L, (‖x-c s‖^3)⁻¹ *
    ⟪Field.cross (g s) (x-c s),deriv c s⟫_ℝ) = _
  have E := intervalIntegral.integral_add hB (hi.const_mul (r^3)⁻¹)
  change (∫ s in (0:ℝ)..L, B (P s)+(r^3)⁻¹*D s) =
    (∫ s in (0:ℝ)..L, B (P s))+(∫ s in (0:ℝ)..L, (r^3)⁻¹*D s) at E
  rw [he,E,B.intervalIntegral_comp_comm hPint,intervalIntegral.integral_const_mul]
  unfold rateTail momentRate
  rw [real_inner_smul_left]
  simp only [B,innerSL_apply_apply,V,real_inner_comm (inverseSquare x),P,D]
  ring

theorem increment_exterior {L r : ℝ} (hL : 0 < L) (hr : 0 < r) {c g : ℝ → ℝ³}
    (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) {x : ℝ³}
    (hx : ∀ σ ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc 0 L,
      ‖r⁻¹ • (c s+σ • g s)‖ < ‖r⁻¹ • x‖) :
    phaseIncrement L c g x = ⟪moment L c g,inverseSquare x⟫_ℝ+
      (r^3)⁻¹*incrementTail L c g (r⁻¹ • x,r⁻¹) := by
  let C (s σ : ℝ) := c s+σ • g s
  let B : ℝ³ →L[ℝ] ℝ := innerSL ℝ (inverseSquare x)
  let P (σ : ℝ) := momentRate L (C · σ) g
  let D (σ : ℝ) := rateTail L (C · σ) g (r⁻¹ • x,r⁻¹)
  have hc' : ContDiff ℝ ∞ (uncurry C) :=
    (hc.comp contDiff_fst).add (contDiff_snd.smul (hg.comp contDiff_fst))
  have hs : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ deriv (C · z.1) z.2)
      (Icc 0 1 ×ˢ Icc 0 L) :=
    (spatial_deriv_smooth (uniqueDiffOn_Icc zero_lt_one) hc'.contDiffOn).comp
      (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz ↦ ⟨mem_univ _,hz.1⟩)
  have hP : ContDiffOn ℝ ∞ P (Icc 0 1) := by
    apply ContDiffOn.const_smul
    exact compactInterval_smooth (convex_Icc 0 1) (uniqueDiffOn_Icc zero_lt_one) hL
      ((Field.cross.contDiff.comp_contDiffOn hs).clm_apply (hg.comp contDiff_snd).contDiffOn)
  have hK : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ scaledTail (r⁻¹ • x,r⁻¹,C z.2 z.1))
      (Icc 0 1 ×ˢ Icc 0 L) :=
    scaledTail_smooth.comp
      (contDiff_const.prodMk (contDiff_const.prodMk (hc'.comp
        (contDiff_snd.prodMk contDiff_fst)))).contDiffOn (fun _ hz ↦ hx _ hz.1 _ hz.2)
  have hD : ContDiffOn ℝ ∞ D (Icc 0 1) := by
    apply contDiffOn_const.mul
    exact compactInterval_smooth (convex_Icc 0 1) (uniqueDiffOn_Icc zero_lt_one) hL
      (((innerSL ℝ (E := ℝ³)).contDiff.comp_contDiffOn
        ((Field.cross.contDiff.comp (hg.comp contDiff_snd)).contDiffOn.clm_apply hK)).clm_apply hs)
  have hiP : IntervalIntegrable P volume 0 1 :=
    (by simpa only [uIcc_of_le zero_le_one] using hP.continuousOn : ContinuousOn P (uIcc 0 1)).intervalIntegrable
  have hiB : IntervalIntegrable (fun σ ↦ B (P σ)) volume 0 1 :=
    ((B.continuous.comp_continuousOn hP.continuousOn).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hiD : IntervalIntegrable D volume 0 1 :=
    (by simpa only [uIcc_of_le zero_le_one] using hD.continuousOn : ContinuousOn D (uIcc 0 1)).intervalIntegrable
  unfold phaseIncrement
  calc
    _ = ∫ σ in (0:ℝ)..1, B (P σ)+(r^3)⁻¹*D σ := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      rw [uIcc_of_le zero_le_one] at hσ
      have h := rate_exterior hL hr (hc.add (hg.const_smul σ)) hg (hx σ hσ)
      simpa only [B,P,D,C,innerSL_apply_apply,real_inner_comm (inverseSquare x)] using h
    _ = _ := by
      have h := intervalIntegral.integral_add hiB (hiD.const_mul (r^3)⁻¹)
      change (∫ σ in (0:ℝ)..1, B (P σ)+(r^3)⁻¹*D σ) =
        (∫ σ in (0:ℝ)..1, B (P σ))+(∫ σ in (0:ℝ)..1, (r^3)⁻¹*D σ) at h
      rw [h,B.intervalIntegral_comp_comm hiP,intervalIntegral.integral_const_mul]
      simp only [B,P,D,moment,incrementTail,innerSL_apply_apply,real_inner_comm (inverseSquare x),C]

end GPFilament.FarPhase
