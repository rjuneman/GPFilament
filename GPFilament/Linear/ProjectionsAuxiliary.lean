/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.RegionalGeometry

/-! # The auxiliary energy estimate after subtracting the core translation -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace GPFilament.Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem coeffSq_nonneg {B : FilamentData} (hε : 0 ≤ B.ε) (hL : 0 ≤ B.L) (a : ℝ → ℝ²) :
    0 ≤ B.coeffSq a := by
  unfold FilamentData.coeffSq
  exact mul_nonneg (inv_nonneg.mpr hε) (intervalIntegral.integral_nonneg hL fun _ _ ↦ sq_nonneg _)

theorem mass_sub_le {h k : ℝ³ → ℂ} (hh : IsSobolevSmooth h) (hk : IsSobolevSmooth k) :
    (∫ x, ‖h x - k x‖ ^ 2) ≤ 2 * (∫ x, ‖h x‖ ^ 2) + 2 * (∫ x, ‖k x‖ ^ 2) := by
  have hI {f : ℝ³ → ℂ} (hf : IsSobolevSmooth f) : Integrable (fun x ↦ ‖f x‖ ^ 2) := by
    simpa only [norm_iteratedFDeriv_zero] using hf.2 0
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((hI hh).const_mul _) ((hI hk).const_mul _)]
  apply integral_mono (hI (Regional.sobolevSmooth_sub hh hk)) (((hI hh).const_mul _).add ((hI hk).const_mul _))
  intro x
  change ‖h x - k x‖ ^ 2 ≤ 2 * ‖h x‖ ^ 2 + 2 * ‖k x‖ ^ 2
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖h x‖ - ‖k x‖)])

theorem auxiliary_subtraction_bound {w K B t} (hw : IsVortexProfile w)
    (H : IsStaticBackground w K B t) (hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2)
    (hlog : 1 ≤ |Real.log B.ε|) (hsmall : B.ε * |Real.log B.ε| ≤ 1)
    {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) {β : ℝ → ℝ²}
    (hk : IsSobolevSmooth (B.lift t β)) {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hmass : ∫ x, ‖B.lift t β x‖ ^ 2 ≤ A * |Real.log B.ε| * B.coeffSq β)
    (hlong : B.longForm t (B.lift t β) ≤ A * |Real.log B.ε| *
      (B.coeffSq (fun s ↦ B.ε • deriv β s) + B.ε ^ 2 * B.coeffSq β))
    (hder : B.coeffSq (fun s ↦ B.ε • deriv β s) ≤ D *
      (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + B.transverseEnergy t w (fun x ↦ h x - B.lift t β x)))) :
    let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
    let E := B.transverseEnergy t w u
    B.auxEnergy t w u ≤ (6 + 6 * A + 4 * A * D) *
      (E + |Real.log B.ε| * B.longForm t h + B.c * B.coeffSq β + B.c ^ 2 * ∫ x, ‖h x‖ ^ 2) := by
  let k := B.lift t β
  let u : ℝ³ → ℂ := fun x ↦ h x - k x
  let E := B.transverseEnergy t w u
  let L := |Real.log B.ε|
  have hL : 0 ≤ L := abs_nonneg _
  have hε := H.scales.2.2.2.1
  have hc : B.c = B.ε ^ 2 * L := rfl
  have hc₀ : 0 ≤ B.c := by rw [hc]; positivity
  have hc₁ : B.c ≤ 1 := by
    have hε₁ : B.ε ≤ 1 := (le_mul_of_one_le_right hε.le hlog).trans hsmall
    rw [hc,show B.ε ^ 2 * L = B.ε * (B.ε * L) by ring]
    exact (mul_le_of_le_one_left (mul_nonneg hε.le hL) hε₁).trans hsmall
  have hcL : B.c * L ≤ 1 := by
    rw [hc,show B.ε ^ 2 * L * L = (B.ε * L) ^ 2 by ring]
    exact pow_le_one₀ (mul_nonneg hε.le hL) hsmall
  obtain ⟨δ,hδ,hV⟩ := Regional.lower_V_off_core hw
  have hsum := Regional.longForm_add_sub H hδ (hV H hmod) hh.1 hk.1
  have hls : B.longForm t u ≤ 4 * B.longForm t h + 4 * B.longForm t k :=
    (le_add_of_nonneg_left (Regional.longForm_nonneg H (h + k))).trans hsum
  have hE := Regional.transverseEnergy_nonneg H u
  have hβ := coeffSq_nonneg hε.le H.scales.1.le β
  have hH := Regional.longForm_nonneg H h
  have hM : 0 ≤ ∫ x, ‖h x‖ ^ 2 := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hl : B.longForm t u ≤ (4 + 4 * A * D) * (L * B.longForm t h) +
      (4 * A * D + 4 * A) * (B.c * B.coeffSq β) + 4 * A * D * E := by
    calc
      _ ≤ 4 * B.longForm t h + 4 * (A * L *
        (D * (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + E)) + B.ε ^ 2 * B.coeffSq β)) :=
        hls.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (hlong.trans (mul_le_mul_of_nonneg_left (add_le_add hder le_rfl) (mul_nonneg hA hL))) (by norm_num)))
      _ = 4 * B.longForm t h + 4 * A * D * (L * B.longForm t h) +
        (4 * A * D + 4 * A) * (B.c * B.coeffSq β) + 4 * A * D * (B.c * E) := by rw [hc]; ring
      _ ≤ _ := by
        have hh' : B.longForm t h ≤ L * B.longForm t h := le_mul_of_one_le_left hH hlog
        have hE' : B.c * E ≤ E := mul_le_of_le_one_left hE hc₁
        nlinarith only [mul_le_mul_of_nonneg_left hh' (show (0 : ℝ) ≤ 4 by norm_num),
          mul_le_mul_of_nonneg_left hE' (show 0 ≤ 4 * A * D by positivity)]
  have hm : B.c ^ 2 * (∫ x, ‖u x‖ ^ 2) ≤ 2 * (B.c ^ 2 * ∫ x, ‖h x‖ ^ 2) +
      2 * A * (B.c * B.coeffSq β) := by
    calc
      _ ≤ B.c ^ 2 * (2 * (∫ x, ‖h x‖ ^ 2) + 2 * (A * L * B.coeffSq β)) :=
        mul_le_mul_of_nonneg_left ((mass_sub_le hh hk).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass (by norm_num)))) (sq_nonneg _)
      _ = 2 * (B.c ^ 2 * ∫ x, ‖h x‖ ^ 2) + (2 * A * (B.c * B.coeffSq β)) * (B.c * L) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hcL)
  change E + B.longForm t u + B.c ^ 2 * (∫ x, ‖u x‖ ^ 2) ≤ _
  refine (add_le_add (add_le_add le_rfl hl) hm).trans ?_
  have h₁ : 0 ≤ L * B.longForm t h := mul_nonneg hL hH
  have h₂ : 0 ≤ B.c * B.coeffSq β := mul_nonneg hc₀ hβ
  have h₃ : 0 ≤ B.c ^ 2 * (∫ x, ‖h x‖ ^ 2) := mul_nonneg (sq_nonneg _) hM
  change _ ≤ (6 + 6 * A + 4 * A * D) * (E + L * B.longForm t h +
    B.c * B.coeffSq β + B.c ^ 2 * (∫ x, ‖h x‖ ^ 2))
  nlinarith only [hE,h₁,h₂,h₃,
    mul_nonneg (show 0 ≤ 6 * A by positivity) hE,
    mul_nonneg (show 0 ≤ 6 * A by positivity) h₁,
    mul_nonneg (show 0 ≤ 6 * A + 4 * A * D by positivity) h₃]

end GPFilament.Projections

end
