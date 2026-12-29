/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PositiveFormIdentities
public import GPFilament.Linear.EnergyPartsNorm
import GPFilament.Linear.PositiveFormAlgebra
import GPFilament.Linear.Projections
import GPFilament.Linear.ProjectionsRegular
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.LiftEnergy
import GPFilament.Linear.RegionalComparison
import GPFilament.Linear.RegionalLongitudinal
import GPFilament.Linear.EnergyPartsDensity

/-! # The diagonal lower bound from the static lift estimate -/

@[expose] public noncomputable section

open Set MeasureTheory Function
open scoped ContDiff

namespace GPFilament.PositiveForm

open Regional Projections EnergyParts

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

theorem log_minor {η : ℝ} (hη : 0 < η) :
    ∃ e₀ > 0, ∀ {e : ℝ}, 0 < e → e ≤ e₀ →
      e ≤ 1 ∧ 1 ≤ |Real.log e| ∧ e^(1/16:ℝ)*|Real.log e| ≤ η ∧ e*|Real.log e| ≤ η := by
  obtain ⟨e₁,he₁,h⟩ := Regional.eventually_log_small (M := 1) (η := η)
    (p := 1/16) (q := 0) hη (by norm_num)
  refine ⟨min e₁ (Real.exp (-1)),lt_min he₁ (Real.exp_pos _),?_⟩
  intro e he hes
  have heL := hes.trans (min_le_right _ _)
  have he₀ : e ≤ 1 := heL.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hl := (Real.log_le_log he heL).trans_eq (Real.log_exp _)
  have hl₁ : 1 ≤ |Real.log e| := by linarith only [hl,neg_le_abs (Real.log e)]
  have hw := h he (hes.trans (min_le_left _ _))
  simp only [one_mul,Real.rpow_zero,mul_one] at hw
  have h₀ : e^(1/16:ℝ)*|Real.log e| ≤ η :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg he.le _)).trans hw
  have hp : e ≤ e^(1/16:ℝ) := by
    nth_rw 1 [← Real.rpow_one e]
    exact Real.rpow_le_rpow_of_exponent_ge he he₀ (by norm_num)
  exact ⟨he₀,hl₁,h₀,(mul_le_mul_of_nonneg_right hp (abs_nonneg _)).trans h₀⟩

set_option maxHeartbeats 900000 in
theorem static_diagonal_lower {w χ : ℝ → ℝ} (hw : IsVortexProfile w)
    (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ}
    (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ k > 0, ∃ C > 0, ∃ e₀ > 0,
      ∀ {B μ t}, IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ e₀ →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      let β := B.coreCoeff t w χ h
      let b := B.symplecticCoeff t h
      let u := h-B.lift t β
      let X := B.transverseEnergy t w u + B.longForm t h
      k*X-C*(B.c*B.coeffSq β+B.c^2*mass h) ≤
          movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h ∧
        B.coeffSq (β-b) ≤ C*|Real.log B.ε| *X ∧ Continuous β ∧ Continuous b := by
  obtain ⟨κ,hκ,C₀,d₀,hd₀,hReg⟩ := regional_estimates hw hχ hχ₀ hχ₁ hχ₂ K
  obtain ⟨d₁,hd₁,hProj⟩ := compare_projections hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨d₂,hd₂,hStatic⟩ := lift_static hw K P
  obtain ⟨A,hEnergy⟩ := lift_energy hw K P
  obtain ⟨m,hm,hV⟩ := Regional.lower_V_off_core hw
  obtain ⟨e₃,he₃,hScale⟩ := small_scales
  refine ⟨min 1 (min d₀ (min d₁ d₂)),lt_min zero_lt_one (lt_min hd₀ (lt_min hd₁ hd₂)),?_⟩
  intro d hd
  have hdR := hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdP := hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdS := hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨eR,heR,hR⟩ := hReg d ⟨hd.1,hdR⟩
  obtain ⟨D,eP,heP,hP⟩ := hProj d ⟨hd.1,hdP⟩
  obtain ⟨F,eS,heS,hS⟩ := hStatic d ⟨hd.1,hdS⟩
  obtain ⟨eE,heE,hE⟩ := hEnergy d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  let M := max 1 (max C₀ (max D (max F A)))
  let r := min 1 κ
  let J := 6+6*M+4*M*M
  have hr : 0 < r := lt_min zero_lt_one hκ
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hM₁ : 1 ≤ M := le_max_left _ _
  have hM := zero_le_one.trans hM₁
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hC₀M : C₀ ≤ M := le_max_of_le_right (le_max_left _ _)
  have hDM : D ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hFM : F ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  have hAM : A ≤ M := le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  let C := max M (errorConstant r M J)
  obtain ⟨eL,heL,hL⟩ := log_minor (errorMargin_pos hr hM hJ)
  let e := min eR (min eP (min eS (min eE (min e₃ eL))))
  refine ⟨r/2, by positivity,C,(zero_lt_one.trans_le hM₁).trans_le (le_max_left _ _),e,
    lt_min heR (lt_min heP (lt_min heS (lt_min heE (lt_min he₃ heL)))),?_⟩
  intro B μ t H hBd he h hh β b u X
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hε := H.scales.2.2.2.1
  have he' := he.trans (min_le_right _ _)
  have he'' := he'.trans (min_le_right _ _)
  have he''' := he''.trans (min_le_right _ _)
  have he'''' := he'''.trans (min_le_right _ _)
  obtain ⟨hc₀,hc₁,hmod,_⟩ := hScale hε (he''''.trans (min_le_left _ _))
  obtain ⟨he₁,hlog,hq,hz⟩ := hL hε (he''''.trans (min_le_right _ _))
  let L := |Real.log B.ε|
  let l := B.lift t β
  let E := B.transverseEnergy t w u
  let S := B.longForm t h
  let c := B.c
  let a := B.coeffSq β
  let z := B.coeffSq (fun s ↦ B.ε • deriv β s)
  let q := B.ε^(1/16:ℝ)
  let m₁ := c^2*mass h
  let m₀ := c^2*mass u
  let b₀ := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
  have hL₀ : 0 ≤ L := abs_nonneg _
  have hc : 0 ≤ c := hc₀.le
  have hec : B.ε^2 ≤ c := le_mul_of_one_le_right (sq_nonneg _) hlog
  have hz₁ : B.ε*L ≤ 1 := by
    refine hz.trans ?_
    have hden : 1 ≤ 16*(1+M+J+M^2) := by nlinarith only [hM,hJ,sq_nonneg M]
    exact (div_le_one (zero_lt_one.trans_le hden)).2 (hr₁.trans hden)
  have hcL : c*L ≤ 1 := by
    change B.ε^2*L*L ≤ 1
    rw [show B.ε^2*L*L = (B.ε*L)^2 by ring]
    exact pow_le_one₀ (mul_nonneg hε.le hL₀) hz₁
  have hproj := hP H hBd (he'.trans (min_le_left _ _)) hh
  have hβ : ContDiff ℝ ∞ β ∧ Periodic β B.L := hproj.1 β (by simp [β])
  have hb : ContDiff ℝ ∞ b := (hproj.1 b (by simp [b])).1
  have hu : IsSobolevSmooth u := hproj.2.1
  have hl : IsSobolevSmooth l :=
    lift_sobolev_slice H.toIsMovingTube H.scales.2.2.2.2.2.2.2.2 hβ.1 hβ.2
  have ha : 0 ≤ a := coeffSq_nonneg hε.le H.scales.1.le _
  have hz₀ : 0 ≤ z := coeffSq_nonneg hε.le H.scales.1.le _
  have hE₀ : 0 ≤ E := transverseEnergy_nonneg Hs u
  have hS₀ : 0 ≤ S := longForm_nonneg Hs h
  have hX : 0 ≤ X := add_nonneg hE₀ hS₀
  have hmU : 0 ≤ mass u := integral_nonneg fun _ ↦ sq_nonneg _
  have hmass₀ : 0 ≤ mass h := integral_nonneg fun _ ↦ sq_nonneg _
  have hmass₁ : 0 ≤ m₁ := mul_nonneg (sq_nonneg _) hmass₀
  have hV₁ := hV Hs hmod
  have hfar : 0 ≤ B.farForm t h := Regional.farForm_nonneg Hs h
  have hfarS : B.farForm t h ≤ S := farForm_le_longForm Hs hm hV₁ hh.1
  have hfarEq : B.farForm t u = B.farForm t h := hproj.2.2.2.1
  have hfar' : E+B.farForm t u ≤ X := by
    rw [hfarEq]
    exact add_le_add_right hfarS E
  have hfar₀ : 0 ≤ E+B.farForm t u := by rw [hfarEq]; positivity
  have hReg' := (hR Hs hBd (he.trans (min_le_left _ _)) hu).1
  have hmoment (j : Fin 2) (s : ℝ) : B.coreMoment t w χ u j s = 0 := hproj.2.2.1 j s
  simp only [hmoment,zero_pow (by decide : (2:ℕ) ≠ 0),
    intervalIntegral.integral_zero,Finset.sum_const_zero,mul_zero,sub_zero] at hReg'
  have hReg₀ : r*E-q*B.longForm t u-M*m₀ ≤ b₀ u u-B.longForm t u := by
    have h₀ := mul_le_mul_of_nonneg_right (min_le_right 1 κ) hE₀
    have h₁ := mul_le_mul_of_nonneg_right hC₀M (show 0 ≤ m₀ from mul_nonneg (sq_nonneg c) hmU)
    change κ*E-q*B.longForm t u-C₀*c^2*mass u ≤ b₀ u u-B.longForm t u at hReg'
    dsimp only [m₀] at h₁ ⊢
    nlinarith only [hReg',h₀,h₁]
  obtain ⟨hDiag,hMix⟩ := hS H hBd (he''.trans (min_le_left _ _)) hβ.1 hβ.2
  obtain ⟨hml,_,hll⟩ := hE H hBd (he'''.trans (min_le_left _ _)) hβ.1 hβ.2
  have hml' : mass l ≤ M*L*a :=
    hml.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAM hL₀) ha)
  have hll' : B.longForm t l ≤ M*L*(z+B.ε^2*a) :=
    hll.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAM hL₀) (by positivity))
  have hdz : z ≤ M*(S+B.ε^2*(a+E)) :=
    hproj.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hDM (show 0 ≤ S+B.ε^2*(a+E) by positivity))
  have hdz' : z ≤ M*(X+c*a) := by
    refine hdz.trans (mul_le_mul_of_nonneg_left ?_ hM)
    have h₀ := mul_le_mul_of_nonneg_right hec ha
    have h₁ : B.ε^2*E ≤ E := mul_le_of_le_one_left hE₀ (pow_le_one₀ hε.le he₁)
    change S+B.ε^2*(a+E) ≤ E+S+c*a
    nlinarith only [h₀,h₁]
  have haux := auxiliary_subtraction_bound hw Hs hmod hlog hz₁ hh hl hM hM hml' hll' hdz
  have hSu : B.longForm t u ≤ J*(L*X+c*a+m₁) := by
    have hPos : 0 ≤ E + c^2*mass u := add_nonneg hE₀ (mul_nonneg (sq_nonneg _) hmU)
    have hSaux : B.longForm t u ≤ B.auxEnergy t w u := by
      unfold FilamentData.auxEnergy
      linarith only [hPos]
    refine (hSaux.trans haux).trans ?_
    have hEL : E ≤ L*E := le_mul_of_one_le_left hE₀ hlog
    have hY := mul_le_mul_of_nonneg_left (show E+L*S+c*a+m₁ ≤ L*X+c*a+m₁ by
      change _ ≤ L*(E+S)+c*a+m₁
      nlinarith only [hEL]) hJ
    exact hY
  have hm₀' : m₀ ≤ 2*m₁+2*M*(c*a) := by
    have hhₘ := mul_le_mul_of_nonneg_left
      ((mass_sub_le hh hl).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hml' (by norm_num)))) (sq_nonneg c)
    have ht := mul_le_of_le_one_right (show 0 ≤ 2*M*(c*a) by positivity) hcL
    change m₀ ≤ c^2*(2*mass h+2*(M*L*a)) at hhₘ
    dsimp only [m₁] at *
    nlinarith only [hhₘ,ht]
  have hMix' : |b₀ l u-B.longPairing t l u| ≤ M*B.ε*(√a+L*√z)*√X := by
    refine (hMix hu).trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFM hε.le) (by positivity))
      (Real.sqrt_le_sqrt hfar') (Real.sqrt_nonneg _) (by positivity)
  have hDiag' : |b₀ l l-B.longForm t l| ≤ M*(c*a+B.ε*√a*√z) := by
    refine hDiag.trans ?_
    rw [Real.sq_sqrt ha]
    exact mul_le_mul_of_nonneg_right hFM (by positivity)
  have hsplit := static_split Hs hu hl (show h = l+u by
    change h = l+(h-l)
    abel)
  have hb₀ : r*X-q*B.longForm t u-M*m₀-2*M*B.ε*(√a+L*√z)*√X-
      M*(c*a+B.ε*√a*√z) ≤ b₀ h h := by
    change b₀ h h-S = b₀ u u-B.longForm t u+(b₀ l l-B.longForm t l)+
      2*(b₀ l u-B.longPairing t l u) at hsplit
    have h₀ := (neg_abs_le (b₀ l u-B.longPairing t l u)).trans' (neg_le_neg hMix')
    have h₁ := (neg_abs_le (b₀ l l-B.longForm t l)).trans' (neg_le_neg hDiag')
    have hhS : r*S ≤ S := mul_le_of_le_one_left hS₀ hr₁
    dsimp only [X]
    nlinarith only [hsplit,h₀,h₁,hReg₀,hhS]
  have hFinal := absorb_static_errors hr hr₁ hM₁ hJ hε.le hlog hc
    (Real.rpow_nonneg hε.le _) hX ha hz₀ hmass₁ hec hz hq hSu hm₀' hdz' hb₀
  refine ⟨(sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg (mul_nonneg hc ha) hmass₁)) _).trans hFinal,?_,hβ.1.continuous,hb.continuous⟩
  refine hproj.2.2.2.2.1.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hDM.trans (le_max_left _ _)) hL₀)
    (by change E+B.farForm t h ≤ E+S; exact add_le_add_right hfarS E) (add_nonneg hE₀ hfar)
    (by dsimp only [C]; positivity)

end GPFilament.PositiveForm

end
