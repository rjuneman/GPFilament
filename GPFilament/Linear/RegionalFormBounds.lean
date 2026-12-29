/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.RegionalFormSplit
public import GPFilament.Linear.RegionalExteriorForm
public import GPFilament.Linear.RegionalDiscForm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Combining the tube and exterior bounds -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function Filter
open scoped ContDiff Topology
open GPFilament.DiscPhase

namespace GPFilament.Regional

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def tubePart (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) : ℝ :=
  ∫ s in (0:ℝ)..B.L, ∫ y in ball 0 B.R,
    jac B t (s,y) * splitDensity B t h (B.point t s y) - longDensity B t h (s,y)

/-- Uniform comparison between the tube contribution and the reference disc form. -/
def TubeComparison (w : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ η > 0, ∃ d₀ > 0, ∃ C ≥ 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ},
    IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
    ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      |tubePart B t h - discPart B t w h| ≤ η*B.transverseEnergy t w h +
        (1/2:ℝ)*B.ε^(1/16:ℝ)*B.longForm t h + C*B.c^2*(∫ x, ‖h x‖^2)

theorem eventually_small_rpow {p : ℝ} (hp : 0 < p) {C η : ℝ} (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → C*ε^p ≤ η := by
  let ε₀ := (η/(1+|C|))^p⁻¹
  have ha : 0 < η/(1+|C|) := div_pos hη (by positivity)
  have he₀ : 0 < ε₀ := Real.rpow_pos_of_pos ha _
  have hx : ε₀^p = η/(1+|C|) := by
    dsimp only [ε₀]
    rw [← Real.rpow_mul ha.le,inv_mul_cancel₀ hp.ne',Real.rpow_one]
  refine ⟨ε₀,he₀,?_⟩
  intro ε he he'
  have h := Real.rpow_le_rpow he.le he' hp.le
  rw [hx] at h
  have hC : C*ε^p ≤ (1+|C|)*ε^p := mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self C]) (Real.rpow_nonneg he.le _)
  exact hC.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp))

theorem regional_bounds_of_comparison {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ)
    (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0)
    (K : ℝ) (hComparison : TubeComparison w K) :
    ∃ κ > 0, ∃ C, ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ ε₀ > 0, ∀ {B : FilamentData} {t : ℝ}, IsStaticBackground w K B t → B.d = d → B.ε ≤ ε₀ →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
        let N := B.transverseEnergy t w h
        let S := B.longForm t h
        let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h
        κ * N - B.ε ^ (1 / 16 : ℝ) * S - C * (B.ε⁻¹ * ∑ j, ∫ s in (0 : ℝ)..B.L, B.coreMoment t w χ h j s ^ 2) - C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 ≤ b - S ∧
          |b - S| ≤ C * N + B.ε ^ (1 / 16 : ℝ) * S + C * B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 := by
  obtain ⟨k,hk,Cd,hCd,Rd,hRd,hDisc⟩ := discPart_bounds hw hχ hχ₀ hχ₁ hχ₂ K
  obtain ⟨Ce,hCe,hExt⟩ := exteriorPart_bounds hw K
  obtain ⟨Ri,hRi,hI⟩ := splitEnergy_integrable hw
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  let k₀ := min k (1/6:ℝ)
  let η := k₀/4
  have hk₀ : 0 < k₀ := lt_min hk (by norm_num)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨d₀,hd₀,Ct,hCt,hTube⟩ := hComparison η hη
  obtain ⟨εa,hεa,hSmallA⟩ := eventually_small_rpow (show (0:ℝ) < 3/4 by norm_num) (C := 6)
    (show (0:ℝ) < 1/12 by norm_num)
  obtain ⟨εb,hεb,hSmallB⟩ := eventually_small_rpow (show (0:ℝ) < 1/12 by norm_num) (C := Ce) hη
  obtain ⟨εc,hεc,hSmallC⟩ := eventually_small_rpow (show (0:ℝ) < 1/48 by norm_num) (C := Ce)
    (show (0:ℝ) < 1/2 by norm_num)
  let C := Cd+Ce+Ct+4+2*η
  refine ⟨k₀/2,by positivity,C,d₀,hd₀,?_⟩
  intro d hd
  obtain ⟨εd,hεd,hTube'⟩ := hTube d hd
  let R₀ := max Rd Ri
  have hR₀ : 0 < R₀ := hRd.trans_le (le_max_left _ _)
  let ε₀ := min (4*d/R₀) (min εd (min εa (min εb εc)))
  have hε₀ : 0 < ε₀ := lt_min (div_pos (by positivity [hd.1]) hR₀) (lt_min hεd (lt_min hεa (lt_min hεb hεc)))
  refine ⟨ε₀,hε₀,?_⟩
  intro B t H hdB hε h hh
  have he := (scales H).2.1
  have hR := (scales H).2.2.2.1
  have hRd' : R₀ ≤ B.R := by
    have Hε := hε.trans (min_le_left _ _)
    rw [le_div_iff₀ hR₀] at Hε
    unfold FilamentData.R
    rw [hdB,le_div_iff₀ he,mul_comm]
    exact Hε
  have hεe := hSmallA he (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεb' := hSmallB he (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))))
  have hεc' := hSmallC he (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))))
  have hsmall : B.ε^(3/4:ℝ) ≤ 1/2 := by linarith
  have hV := hA H hsmall
  have hGain : Ce*B.ε^(1/12:ℝ) ≤ (1/2:ℝ)*B.ε^(1/16:ℝ) := by
    have hpow : B.ε^(1/12:ℝ) = B.ε^(1/48:ℝ)*B.ε^(1/16:ℝ) := by
      rw [← Real.rpow_add he]; norm_num
    rw [hpow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hεc' (Real.rpow_nonneg he.le _)
  obtain ⟨Z,hZ,hZZ⟩ := extend_reduced H hw hsmall hh.1
  have hEi : IntervalIntegrable (fun s ↦ splitEnergy w B.R (B.reduced t w h s)) volume 0 B.L := by
    have H := hI ((le_max_right Rd Ri).trans hRd') hZ B.L H.scales.1.le
    simpa only [splitEnergy_agree hR (hZZ _)] using H
  let N := B.transverseEnergy t w h
  let N₁ := inEnergy B t w h
  let N₂ := outEnergy B t h
  let S := B.longForm t h
  let F := B.farForm t h
  let P := discPart B t w h
  let E := exteriorPart B t h
  let T := tubePart B t h
  let M := B.c^2*(∫ x, ‖h x‖^2)
  let J := B.ε⁻¹ * ∑ j, ∫ s in (0:ℝ)..B.L, B.coreMoment t w χ h j s^2
  let b := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h h
  let δ := B.ε^(1/16:ℝ)
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hJ : 0 ≤ J := mul_nonneg (inv_nonneg.mpr he.le) (Finset.sum_nonneg fun _ _ ↦
    intervalIntegral.integral_nonneg H.scales.1.le fun _ _ ↦ sq_nonneg _)
  have hN := transverseEnergy_nonneg (w := w) H h
  have hNF : 0 ≤ F := farForm_nonneg H h
  have hN₁ := inEnergy_nonneg H h
  have hN₂ := outEnergy_nonneg B t h
  have hSum : N = N₁+N₂ := transverseEnergy_eq B t w h
  obtain ⟨hPl,hPu⟩ := hDisc H ((le_max_left Rd Ri).trans hRd') hsmall hh
  obtain ⟨hEl,hEu⟩ := hExt H hεe hh hEi
  have hTu := hTube' H hdB (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hh
  have hEq : b-S = T+E := tube_form_split H ha hV hh
  have hFS : F ≤ S := farForm_le_longForm H ha hV hh.1
  change k*N₁-Cd*J ≤ P at hPl
  change |P| ≤ Cd*N₁ at hPu
  rw [mul_assoc Ce (B.c^2)] at hEl hEu
  rw [mul_assoc Ct (B.c^2)] at hTu
  change (1/6:ℝ)*N₂-(Ce*B.ε^(1/12:ℝ)*(N+F)+Ce*M) ≤ E at hEl
  change |E| ≤ 4*N₂+(Ce*B.ε^(1/12:ℝ)*(N+F)+Ce*M) at hEu
  change |T-P| ≤ η*N + (1/2:ℝ)*δ*S + Ct*M at hTu
  have hE' : Ce*B.ε^(1/12:ℝ)*(N+F) ≤ η*N+(1/2:ℝ)*δ*S := by
    rw [mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hεb' hN) ?_
    exact mul_le_mul hGain hFS hNF (by dsimp only [δ]; positivity)
  have hk₁ : k₀*N ≤ k*N₁+(1/6:ℝ)*N₂ := by
    rw [hSum,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hN₁)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hN₂)
  have hcJ : Cd*J ≤ C*J := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hJ
  have hcM : (Ce+Ct)*M ≤ C*M := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hM
  change (k₀/2)*N-δ*S-C*J-C*B.c^2*(∫ x, ‖h x‖^2) ≤ b-S ∧ |b-S| ≤ C*N+δ*S+C*B.c^2*(∫ x, ‖h x‖^2)
  simp only [mul_assoc C (B.c^2)]
  change (k₀/2)*N-δ*S-C*J-C*M ≤ b-S ∧ |b-S| ≤ C*N+δ*S+C*M
  rw [hEq]
  constructor
  · have hTl := (abs_le.mp hTu).1
    dsimp only [η] at *
    linarith only [hE',hPl,hEl,hTl,hk₁,hcJ,hcM]
  · have hR : Cd*N₁+4*N₂+2*η*N ≤ C*N := by
      have hN₁' : N₁ ≤ N := by rw [hSum]; linarith
      have hN₂' : N₂ ≤ N := by rw [hSum]; linarith
      have h := add_le_add (mul_le_mul_of_nonneg_left hN₁' hCd)
        (mul_le_mul_of_nonneg_left hN₂' (by norm_num : (0:ℝ) ≤ 4))
      have hc : (Cd+4+2*η)*N ≤ C*N := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN
      linarith only [h,hc]
    rw [show T+E = (T-P)+P+E by ring]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    linarith only [hTu,hPu,hEu,hE',hR,hcM]

end GPFilament.Regional

end
