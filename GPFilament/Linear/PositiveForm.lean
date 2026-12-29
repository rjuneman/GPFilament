/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.PositiveFormPolar
import GPFilament.Linear.PositiveFormStatic
import GPFilament.Linear.EnergyParts
import GPFilament.Linear.EnergyPartsDensity
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalAuxiliary
import GPFilament.Linear.SymplecticDeriv

/-! # Positivity of the corrected energy -/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace GPFilament

open PositiveForm Regional EnergyParts Projections

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1300000 in
/-- L15 (`linear-eq-Qstrong`, `linear-eq-Qintrocomparisons`): the full energy is positive. It controls the complement, the derivative along the filament and the translations, and lies between `c²` times
the square of the norm of `H¹` and this square. -/
theorem positive_form {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ g > 0, ∃ C > 0, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ}, IsLiftBackground w K P B μ t → (∀ x, B.c * |B.θ x t| ≤ K) → B.d = d → B.ε ≤ ε₀ →
      ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
        let β := B.coreCoeff t w χ h
        let u : ℝ³ → ℂ := fun x ↦ h x - B.lift t β x
        let Q : ℝ := B.fullEnergy t g h
        B.transverseEnergy t w u + B.longForm t h + B.c * (B.coeffSq β + B.coeffSq (B.symplecticCoeff t h)) + B.c ^ 2 * ∫ x, ‖h x‖ ^ 2 ≤ C * Q ∧
          B.c ^ 2 * hNorm 1 h ^ 2 ≤ C * Q ∧ Q ≤ C * hNorm 1 h ^ 2 ∧
          ∀ {k : ℝ³ → ℂ}, IsSobolevSmooth k → |movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) h k| ≤ C * √Q * hNorm 1 k := by
  obtain ⟨d₀,hd₀,hStatic⟩ := static_diagonal_lower hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨_,_,R,d₁,hd₁,hReg⟩ := regional_form hw hχ hχ₀ hχ₁ hχ₂ K
  obtain ⟨A,d₂,hd₂,hAux⟩ := aux_comparison hw K
  obtain ⟨d₃,hd₃,hSymp⟩ := symplectic_deriv hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨e₀,he₀,hScale⟩ := small_scales
  refine ⟨min d₀ (min d₁ (min d₂ d₃)),lt_min hd₀ (lt_min hd₁ (lt_min hd₂ hd₃)),?_⟩
  intro d hd
  have hdS := hd.2.trans (min_le_left _ _)
  have hdR := hd.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdA := hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdM := hd.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨k,hk,C₁,hC₁,e₁,he₁,hS⟩ := hStatic d ⟨hd.1,hdS⟩
  obtain ⟨eR,heR,hR⟩ := hReg d ⟨hd.1,hdR⟩
  obtain ⟨eA,heA,hA⟩ := hAux d ⟨hd.1,hdA⟩
  obtain ⟨C₂,eM,heM,hM⟩ := hSymp d ⟨hd.1,hdM⟩
  let D := max 1 C₁
  let η := min 1 (min (1/(2*D)) (k/(4*D^2)))
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hη : 0 < η := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  obtain ⟨eL,heL,hL⟩ := log_minor hη
  let g := 2*D+1
  let J := 4/k+3
  let U := 1+max 0 R*max 0 A+g*(max 0 C₂+1)
  let N := 6+(1+6*(13+|K|))*J
  let P₀ := 2*(1+g*J)*√U
  let C := 1+J+U+N+P₀
  let e := min e₀ (min e₁ (min eR (min eA (min eM eL))))
  have hg : 0 < g := by dsimp only [g]; positivity
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hP₀ : 0 ≤ P₀ := by dsimp only [P₀]; positivity
  refine ⟨g,hg,C,by dsimp only [C]; positivity,e,
    lt_min he₀ (lt_min he₁ (lt_min heR (lt_min heA (lt_min heM heL)))),?_⟩
  intro B μ t H hθ hBd he
  have Hs := H.toIsRateBackground.toIsStaticBackground
  have hε := H.scales.2.2.2.1
  have heS := he.trans (min_le_right _ _)
  have heReg := heS.trans (min_le_right _ _)
  have heAux := heReg.trans (min_le_right _ _)
  have heSym := heAux.trans (min_le_right _ _)
  obtain ⟨hc₀,hc₁,hmod,hcore⟩ := hScale hε (he.trans (min_le_left _ _))
  have hc : 0 ≤ B.c := hc₀.le
  obtain ⟨_,_,_,hz⟩ := hL hε (heSym.trans (min_le_right _ _))
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hη₂ : η ≤ 1/(2*D) := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ k/(4*D^2) := (min_le_right _ _).trans (min_le_right _ _)
  let L := |Real.log B.ε|
  have hsmall : B.c*L ≤ η := by
    change B.ε^2*L*L ≤ η
    rw [show B.ε^2*L*L = (B.ε*L)^2 by ring]
    exact (pow_le_pow_left₀ (by positivity) hz 2).trans
      (by simpa only [pow_two] using mul_le_of_le_one_left hη.le hη₁)
  have hcL : B.c*L ≤ 1 := hsmall.trans hη₁
  have hscale₁ : 2*D*(B.c*L) ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < 2*D by positivity)).1 (hsmall.trans hη₂)
    nlinarith only [h]
  have hscale₂ : 2*D^2*(B.c*L) ≤ k/2 := by
    have h := (le_div_iff₀ (show 0 < 4*D^2 by positivity)).1 (hsmall.trans hη₃)
    nlinarith only [h]
  let b₀ := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t)
  have hB (h : ℝ³ → ℂ) : 0 ≤ B.c*B.coeffSq (B.symplecticCoeff t h) :=
    mul_nonneg hc (coeffSq_nonneg hε.le H.scales.1.le _)
  have hMass (h : ℝ³ → ℂ) : 0 ≤ B.c^2*mass h := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hStrong {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
      let β := B.coreCoeff t w χ h
      let u := h-B.lift t β
      let X := B.transverseEnergy t w u+B.longForm t h
      let a := B.c*B.coeffSq β
      let b := B.c*B.coeffSq (B.symplecticCoeff t h)
      let m := B.c^2*mass h
      let Q := B.fullEnergy t g h
      0 ≤ Q ∧ X+a+b+m ≤ J*Q := by
    intro β u X a b m Q
    have hX : 0 ≤ X := add_nonneg (transverseEnergy_nonneg Hs u) (longForm_nonneg Hs h)
    have ha : 0 ≤ a := mul_nonneg hc (coeffSq_nonneg hε.le H.scales.1.le _)
    have hb : 0 ≤ b := hB h
    have hm : 0 ≤ m := hMass h
    obtain ⟨hstat,hproj,hβ,hbC⟩ := hS H hBd (heS.trans (min_le_left _ _)) hh
    let bf := B.symplecticCoeff t h
    have hdiff : Continuous (β-bf) := hβ.sub hbC
    have hβa : a ≤ 2*b+2*D*(B.c*L)*X := by
      have hbβ := coeffSq_add_le hε.le H.scales.1.le (a := bf) (b := β-bf) hbC hdiff
      rw [show bf+(β-bf) = β by abel] at hbβ
      have h := mul_le_mul_of_nonneg_left hbβ hc
      have hp : B.coeffSq (β-bf) ≤ D*L*X :=
        hproj.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) hX)
      have hd := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*B.c by positivity)
      change B.c*B.coeffSq β ≤ _
      dsimp only [b,bf,L] at h hd ⊢
      nlinarith only [h,hd]
    have hβ₁ : a ≤ 2*b+X := hβa.trans
      (add_le_add_right (mul_le_of_le_one_left hX hscale₁) _)
    have hstat' : k*X-D*(a+m) ≤ b₀ h h :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg ha hm)) _).trans hstat
    have hm' := mul_le_mul_of_nonneg_left hβa hD.le
    have hX' := mul_le_mul_of_nonneg_right hscale₂ hX
    have hQ : k/2*X+b+m ≤ Q := by
      have hg' : g = 2*D+1 := rfl
      have hq : Q = b₀ h h+g*b+g*m := by unfold Q b₀ b m FilamentData.fullEnergy; ring
      rw [hq,hg']
      nlinarith only [hstat',hm',hX',mul_nonneg hD.le hm]
    have hQ₀ : 0 ≤ Q := (by positivity : 0 ≤ k/2*X+b+m).trans hQ
    have hXQ : X ≤ (2/k)*Q := by
      rw [show 2/k*Q = (2*Q)/k by ring]
      apply (le_div_iff₀ hk).2
      nlinarith only [hQ,hb,hm]
    have hBM : b+m ≤ Q := by linarith only [hQ,mul_nonneg (show 0 ≤ k/2 by positivity) hX]
    refine ⟨hQ₀,?_⟩
    calc
      _ ≤ 2*X+3*(b+m) := by linarith only [hβ₁,hm]
      _ ≤ 2*((2/k)*Q)+3*Q := add_le_add
        (mul_le_mul_of_nonneg_left hXQ (by norm_num))
        (mul_le_mul_of_nonneg_left hBM (by norm_num))
      _ = _ := by dsimp only [J]; ring
  have hUpper {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) : B.fullEnergy t g h ≤ U*hNorm 1 h^2 := by
    have hAux' := (hA Hs hθ hBd (heAux.trans (min_le_left _ _)) hh).2.1
    have hAux₀ := auxEnergy_nonneg Hs h
    have hhN := sq_nonneg (hNorm 1 h)
    have hdiag := (hR Hs hBd (heReg.trans (min_le_left _ _))).1 hh hh
    rw [mul_assoc, ← pow_two,Real.sq_sqrt hAux₀] at hdiag
    have hdiag' : b₀ h h ≤ max 0 R * (max 0 A * hNorm 1 h^2) :=
      (le_abs_self _).trans (hdiag.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hAux₀).trans
        (mul_le_mul_of_nonneg_left (hAux'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hhN)) (le_max_left _ _))))
    have hm := mass_le_hNorm h
    have hm₀ : 0 ≤ mass h := integral_nonneg fun _ ↦ sq_nonneg _
    have hcoef := (hM H hBd (heSym.trans (min_le_left _ _)) hh).2
    have hcb : B.c*B.coeffSq (B.symplecticCoeff t h) ≤ max 0 C₂*hNorm 1 h^2 := by
      refine (mul_le_mul_of_nonneg_left hcoef hc).trans ?_
      calc
        _ ≤ B.c*(max 0 C₂*L*mass h) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)) hm₀) hc
        _ = max 0 C₂*((B.c*L)*mass h) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hm₀ hcL).trans hm) (le_max_left _ _)
    have hcm : B.c^2*mass h ≤ hNorm 1 h^2 := (mul_le_of_le_one_left hm₀ (pow_le_one₀ hc hc₁)).trans hm
    have h₀ := mul_le_mul_of_nonneg_left hcb hg.le
    have h₁ := mul_le_mul_of_nonneg_left hcm hg.le
    unfold FilamentData.fullEnergy U
    nlinarith only [hdiag',h₀,h₁,hhN]
  intro h hh β u Q
  obtain ⟨hQ,hstrong⟩ := hStrong hh
  have hE := transverseEnergy_nonneg Hs u
  have hS₀ := longForm_nonneg Hs h
  have hβ₀ := mul_nonneg hc (coeffSq_nonneg hε.le H.scales.1.le β)
  have hm : B.c^2*mass h ≤ J*Q := by
    change B.transverseEnergy t w u+B.longForm t h+B.c*B.coeffSq β+
      B.c*B.coeffSq (B.symplecticCoeff t h)+B.c^2*mass h ≤ J*Q at hstrong
    linarith only [hstrong,hE,hS₀,hβ₀,hB h]
  have hb₀ : b₀ h h ≤ Q := by
    have hq : Q = b₀ h h+g*(B.c*B.coeffSq (B.symplecticCoeff t h))+g*(B.c^2*mass h) := by
      unfold Q b₀ FilamentData.fullEnergy
      ring
    linarith only [hq,mul_nonneg hg.le (hB h),mul_nonneg hg.le (hMass h)]
  have hLower : B.c^2*hNorm 1 h^2 ≤ N*Q := by
    have hhD := (diagonal_bounds hw Hs hc hθ hmod hcore hh).1
    change derivativeEnergy h ≤ 6*(b₀ h h+(13+|K|)*mass h) at hhD
    have hq : B.c^2*Q ≤ Q := mul_le_of_le_one_left hQ (pow_le_one₀ hc hc₁)
    have hh' := mul_le_mul_of_nonneg_left hhD (sq_nonneg B.c)
    have hbh := (mul_le_mul_of_nonneg_left hb₀ (sq_nonneg B.c)).trans hq
    have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+6*(13+|K|) by positivity)
    rw [hNorm_one_sq]
    change _ ≤ (6+(1+6*(13+|K|))*J)*Q
    nlinarith only [hh',hbh,hm']
  have hJQ {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) :
      B.c*B.coeffSq (B.symplecticCoeff t h)+B.c^2*mass h ≤ J*B.fullEnergy t g h := by
    have hhS := (hStrong hh).2
    have hz := add_nonneg (transverseEnergy_nonneg Hs (h-B.lift t (B.coreCoeff t w χ h))) (longForm_nonneg Hs h)
    have ha := mul_nonneg hc (coeffSq_nonneg hε.le H.scales.1.le (B.coreCoeff t w χ h))
    linarith only [hhS,hz,ha]
  have hcoef {h : ℝ³ → ℂ} (hh : IsSobolevSmooth h) : Continuous (B.symplecticCoeff t h) :=
    (hS H hBd (heS.trans (min_le_left _ _)) hh).2.2.2
  have hCJ : J ≤ C := by dsimp only [C]; linarith
  have hCU : U ≤ C := by dsimp only [C]; linarith
  have hCN : N ≤ C := by dsimp only [C]; linarith
  have hCP : P₀ ≤ C := by dsimp only [C]; linarith
  refine ⟨?_,hLower.trans (mul_le_mul_of_nonneg_right hCN hQ),
    (hUpper hh).trans (mul_le_mul_of_nonneg_right hCU (sq_nonneg _)),?_⟩
  · have hh' := hstrong.trans (mul_le_mul_of_nonneg_right hCJ hQ)
    change B.transverseEnergy t w u+B.longForm t h+B.c*B.coeffSq β+
      B.c*B.coeffSq (B.symplecticCoeff t h)+B.c^2*mass h ≤ C*Q at hh'
    convert hh' using 1
    ring
  · intro j hj
    have hp := fullEnergy_polar Hs H.toIsMovingTube hg.le hc hJ hU
      (fun hh ↦ (hStrong hh).1) hcoef hJQ hUpper hh hj
    exact hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCP (Real.sqrt_nonneg _)) (Sobolev.hNorm_nonneg _ _))

end GPFilament

end
