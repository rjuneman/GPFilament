/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftData
import GPFilament.Linear.LiftEnergy
import GPFilament.Linear.ProjectionsInvertible
import GPFilament.Linear.ProjectionsDifference
import GPFilament.Linear.ProjectionsIdentities
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.ProjectionsIntegratedRate
import GPFilament.Linear.ProjectionsCoeffRate
import GPFilament.Linear.ProjectionsTransverse
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.RegionalCoreEnergy
import GPFilament.Linear.RegionalTubeEnergy

/-! # The two projections onto the translation lifts -/

@[expose] public noncomputable section

open Set Metric MeasureTheory Function
open scoped ContDiff

namespace GPFilament

open Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1500000 in
/-- L8 (`linear-eq-betaderivative`, `linear-eq-twoprojections`, `linear-eq-auxX`): the two projections to the translations. The auxiliary coefficients `β` come from the measurements in the core,
the symplectic ones, `b`, from the equation. The field `u` is `h` without its auxiliary translation. -/
theorem compare_projections {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}, IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ ε₀ → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      let β := B.coreCoeff t w χ h
      let b := B.symplecticCoeff t h
      let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
      let E := B.transverseEnergy t w u
      (∀ a ∈ ({β, b} : Set (ℝ → ℝ²)), ContDiff ℝ ∞ a ∧ Periodic a B.L) ∧ IsSobolevSmooth u ∧ (∀ j s, B.coreMoment t w χ u j s = 0) ∧ B.farForm t u = B.farForm t h ∧
        B.coeffSq (fun s ↦ β s - b s) ≤ C * |Real.log B.ε| * (E + B.farForm t h) ∧
        B.coeffSq (fun s ↦ B.ε • deriv β s) ≤ C * (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + E)) ∧
        B.auxEnergy t w u ≤ C * (E + |Real.log B.ε| * B.longForm t h + B.c * B.coeffSq β + B.c ^ 2 * ∫ x, ‖h x‖ ^ 2) := by
  obtain ⟨d₁,hd₁,hdiff⟩ := projection_difference_bound hw K P
  obtain ⟨d₂,hd₂,hrate⟩ := integrated_coreMoment_rate hw hχ hχ₀ hχ₂ K
  obtain ⟨D,hD,hinv⟩ := coreGram_uniform_inverse hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨A,henergy⟩ := lift_energy hw K P
  obtain ⟨R₀,hR₀,htrans⟩ := transverseEnergy_add_lift hw
  obtain ⟨e₀,he₀,hsmall⟩ := Regional.eventually_log_small (M := max 1 K) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  refine ⟨min 1 (min d₁ d₂),lt_min zero_lt_one (lt_min hd₁ hd₂),?_⟩
  intro d hd
  have hdA : d ∈ Ioc (0 : ℝ) 1 := ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  obtain ⟨F,hF,e₁,he₁,hf⟩ := hdiff d ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  obtain ⟨G,hG,e₂,he₂,hg⟩ := hrate d ⟨hd.1,hd.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨e₃,he₃,hi⟩ := hinv d hdA
  obtain ⟨e₄,he₄,hl⟩ := henergy d hdA
  let e₅ := 4 * d / R₀
  have he₅ : 0 < e₅ := div_pos (by positivity [hd.1]) hR₀
  let e := min (Real.exp (-1)) (min (1 / 4) (min e₀ (min e₁ (min e₂ (min e₃ (min e₄ e₅))))))
  have hep : 0 < e := lt_min (Real.exp_pos _) (lt_min (by norm_num)
    (lt_min he₀ (lt_min he₁ (lt_min he₂ (lt_min he₃ (lt_min he₄ he₅))))))
  let A₀ := max A 0
  let C₁ := (32 * D ^ 2 * G + 128 * D ^ 4) * (3 + 2 * A₀)
  let C₂ := 6 + 6 * A₀ + 4 * A₀ * C₁
  let C := max F (max C₁ C₂)
  have hA₀ : 0 ≤ A₀ := le_max_right _ _
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  refine ⟨C,e,hep,?_⟩
  intro B μ t H hBd hε h hh β b u E
  have ht := H.scales.2.2.2.2.2.2.2.2
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hεp := H.scales.2.2.2.1
  have hεL := hε.trans (min_le_left _ _)
  have hε' := hε.trans (min_le_right _ _)
  have hε₄ : B.ε ≤ 1 / 4 := hε'.trans (min_le_left _ _)
  have hε₁ : B.ε ≤ 1 := hε₄.trans (by norm_num)
  have hε'' := hε'.trans (min_le_right _ _)
  have hs := hsmall hεp (hε''.trans (min_le_left _ _))
  rw [Real.rpow_one,Real.rpow_zero,mul_one] at hs
  have hs₀ : B.ε * |Real.log B.ε| ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (le_max_left 1 K)
      (show 0 ≤ B.ε * (1 + |Real.log B.ε|) by positivity)
    nlinarith only [h,hs,hεp.le]
  have hsK : K * B.ε * |Real.log B.ε| ≤ 1 := by
    have hK := Regional.scales Hs |>.1
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 K)
      (show 0 ≤ B.ε * (1 + |Real.log B.ε|) by positivity)
    nlinarith only [h,hs,mul_nonneg hK.le hεp.le]
  have hlog : 1 ≤ |Real.log B.ε| := by
    have hh := (Real.log_le_log hεp hεL).trans_eq (Real.log_exp _)
    linarith [neg_le_abs (Real.log B.ε)]
  have he₆ := hε''.trans (min_le_right _ _)
  have hεf : B.ε ≤ e₁ := he₆.trans (min_le_left _ _)
  have he₇ := he₆.trans (min_le_right _ _)
  have hεg : B.ε ≤ e₂ := he₇.trans (min_le_left _ _)
  have he₈ := he₇.trans (min_le_right _ _)
  have hεi : B.ε ≤ e₃ := he₈.trans (min_le_left _ _)
  have he₉ := he₈.trans (min_le_right _ _)
  have hεl : B.ε ≤ e₄ := he₉.trans (min_le_left _ _)
  have hεR : B.ε ≤ e₅ := he₉.trans (min_le_right _ _)
  have hR : R₀ ≤ B.R := by
    rw [FilamentData.R,hBd]
    exact (le_div_iff₀ hεp).2 ((mul_comm R₀ B.ε).le.trans ((le_div_iff₀ hR₀).1 hεR))
  have hmod : B.ε ^ (3 / 4 : ℝ) ≤ 1 / 2 := by
    calc
      _ ≤ B.ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hεp hε₁ (by norm_num)
      _ = Real.sqrt B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hε₄
      _ = _ := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  have hInv := hi H hBd hεi hε₁ hmod hsK
  obtain ⟨hβ,hβp⟩ := coreCoeff_regular hw H hmod hχ hχ₀ hh.1 (fun s ↦ (hInv s).1)
  have hk := lift_sobolev_slice H.toIsMovingTube ht hβ hβp
  obtain ⟨hb,hbp,hf'⟩ := hf H hBd hεf hε₄ hεL hmod hh
  obtain ⟨hu,hfar,hcomp⟩ := hf' hβ hβp
  have hzero (j : Fin 2) (s : ℝ) :=
    coreMoment_sub_coreCoeff hw H hmod hχ hh.1 (fun v ↦ (hInv v).1) hβp j s
  have hE : 0 ≤ E := Regional.transverseEnergy_nonneg Hs u
  have hFar := Regional.farForm_nonneg Hs h
  have hlong := Regional.longForm_nonneg Hs h
  have hcoef (a : ℝ → ℝ²) : 0 ≤ B.coeffSq a := coeffSq_nonneg hεp.le H.scales.1.le a
  obtain ⟨hmass,htransβ,hlongβ⟩ := hl H hBd hεl hβ hβp
  have htransh : B.transverseEnergy t w h ≤ 2 * E + 2 * (A₀ * B.coeffSq β) := by
    have hhEq : h = fun x ↦ u x + B.lift t β x := funext fun x ↦ (sub_add_cancel _ _).symm
    calc
      B.transverseEnergy t w h =
          B.transverseEnergy t w (fun x ↦ u x + B.lift t β x) :=
        congrArg (B.transverseEnergy t w) hhEq
      _ ≤ 2 * E + 2 * B.transverseEnergy t w (B.lift t β) :=
        htrans H hR hmod hu.1 hβp hk.1
      _ ≤ 2 * E + 2 * (A₀ * B.coeffSq β) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (htransβ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hcoef β))) (by norm_num))
  have hrateβ : B.coeffSq (fun s ↦ B.ε • deriv β s) ≤
      (32 * D ^ 2 * G + 128 * D ^ 4) *
        (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + B.transverseEnergy t w h)) :=
    coreCoeff_rate_from_measurements hw H hmod hχ hχ₀ hh.1 hD hG hInv
      (hg (P := P) H hBd hεg hε₁ hmod hh)
  have hder : B.coeffSq (fun s ↦ B.ε • deriv β s) ≤
      C₁ * (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + E)) := by
    have hbase : B.longForm t h + B.ε ^ 2 * (B.coeffSq β + B.transverseEnergy t w h) ≤
        (3 + 2 * A₀) * (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + E)) := by
      have hh := mul_le_mul_of_nonneg_left (add_le_add (le_refl (B.coeffSq β)) htransh)
        (sq_nonneg B.ε)
      nlinarith only [hh,
        mul_nonneg (show 0 ≤ (2 + 2 * A₀) by positivity) hlong,
        mul_nonneg (show 0 ≤ B.ε ^ 2 * (1 + 2 * A₀) by positivity) hE,
        mul_nonneg (sq_nonneg B.ε) (hcoef β)]
    calc
      _ ≤ _ := hrateβ
      _ ≤ (32 * D ^ 2 * G + 128 * D ^ 4) *
          ((3 + 2 * A₀) * (B.longForm t h + B.ε ^ 2 * (B.coeffSq β + E))) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = _ := by unfold C₁; ring
  have hmass' := hmass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left A 0) (abs_nonneg _)) (hcoef β))
  have hlong' := hlongβ.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left A 0) (abs_nonneg _))
    (add_nonneg (hcoef _) (mul_nonneg (sq_nonneg _) (hcoef β))))
  have haux := auxiliary_subtraction_bound hw Hs hmod hlog hs₀ hh hk hA₀ hC₁ hmass' hlong' hder
  refine ⟨?_,hu,hzero,hfar,?_,?_,?_⟩
  · intro a ha
    simp only [mem_insert_iff,mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · exact ⟨hβ,hβp⟩
    · exact ⟨hb,hbp⟩
  · exact hcomp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)) (add_nonneg hE hFar))
  · exact hder.trans (mul_le_mul_of_nonneg_right
      ((le_max_left C₁ C₂).trans (le_max_right F _))
      (add_nonneg hlong (mul_nonneg (sq_nonneg _) (add_nonneg (hcoef β) hE))))
  · refine haux.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C₁ C₂).trans (le_max_right F _)) ?_)
    exact add_nonneg
      (add_nonneg (add_nonneg hE (mul_nonneg (abs_nonneg _) hlong))
        (mul_nonneg (by unfold FilamentData.c; positivity) (hcoef β)))
      (mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ ↦ sq_nonneg _)))

end GPFilament

end
