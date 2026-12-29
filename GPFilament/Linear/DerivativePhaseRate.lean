/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.DerivativeAlgebra
public import GPFilament.Linear.DerivativeExterior

/-! # The bound for the phase part of the coefficient derivative -/

@[expose] public noncomputable section

open MeasureTheory Set Metric Function
open scoped ContDiff InnerProductSpace

namespace GPFilament.Derivative

open Regional

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "e" => fun i : Fin 3 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ³)
variable {w : ℝ → ℝ} {K : ℝ} {B : FilamentData} {t : ℝ}

abbrev phaseRate (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) :=
  phaseRateDensity B.c B.T B.V B.Y B.θ t (ψ B t h)

theorem upper_off_core (H : IsStaticBackground w K B t) (hw : IsVortexProfile w)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) {x : ℝ³} (hx : B.r₁ ≤ B.dist t x) : ‖V B t x‖ ≤ 2 := by
  by_cases hr : B.R ≤ B.dist t x
  · exact (H.outside x hr).1.2
  · have hRR : B.R < radius B := by rw [(scales H).2.2.2.2.1]; linarith [(scales H).2.2.2.1]
    obtain ⟨s,_,y,hy,rfl⟩ := exists_coords H ((lt_of_not_ge hr).trans hRR)
    rw [dist_point H s hy] at hx
    exact (point_modulus_error H hw he s hy hx).1

theorem norm_ψ_le (B : FilamentData) (t : ℝ) (h : ℝ³ → ℂ) (x : ℝ³) {a : ℝ}
    (ha : 0 < a) (hv : a ≤ ‖V B t x‖) : ‖ψ B t h x‖ ≤ a⁻¹*‖h x‖ := by
  unfold ψ quotient
  rw [norm_div,norm_mul,Complex.norm_I,one_mul,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (ha.trans_le hv) ha).2 hv) (norm_nonneg _)

set_option maxHeartbeats 1000000 in
theorem phase_point_majorant (H : IsRateBackground w K B t) (hw : IsVortexProfile w)
    (he : B.ε^(3/4:ℝ) ≤ 1/2) (h : ℝ³ → ℂ) (x : ℝ³) (hx : B.r₁ ≤ B.dist t x)
    {b p : ℝ} (hb : 0 ≤ b) (_hp : 0 ≤ p)
    (hMixed : |mixedRate B.c B.T B.V B.Y B.θ x t| ≤ b)
    (hGrad : ‖fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x‖ ≤ b)
    (hPot : |potentialRate B.c B.T B.V B.Y B.θ x t| ≤ p) :
    let u := ψ B t h x
    let F := fderiv ℝ (ψ B t h) x
    |phaseRate B t h x| ≤ 4*(20*K*(‖F‖^2+u.im^2)+b*‖u‖*(‖F‖+|u.im|)+p*‖u‖^2) := by
  intro u F
  have hK := (scales H.toIsStaticBackground).1.le
  have hv := upper_off_core H.toIsStaticBackground hw he hx
  have hv₂ : ‖V B t x‖^2 ≤ 4 := (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq (by norm_num)
  let σ := strainEnergy (fderiv ℝ (B.Y · t) x) F
  let Q := ∑ i, driftRate B.c B.T B.V B.Y B.θ x t (e i)*(F (e i)).re
  let M := mixedRate B.c B.T B.V B.Y B.θ x t
  let P := potentialRate B.c B.T B.V B.Y B.θ x t
  let L := ∑ i, fderiv ℝ (densityMotion B.T B.V B.Y B.θ · t) x (e i)* ⟪u,F (e i)⟫_ℝ
  let D := densityMotion B.T B.V B.Y B.θ x t-fieldDivergence (B.Y · t) x
  let ρ := ‖V B t x‖
  have hs : |σ| ≤ 3*K*‖F‖^2 :=
    (strainEnergy_global _ F (H.strain x)).trans ((mul_le_mul_of_nonneg_left (sum_jet_le F) hK).trans_eq (by ring))
  have hQ : |Q| ≤ 3*K*‖F‖ := by
    unfold Q
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hQj (i : Fin 3) : |driftRate B.c B.T B.V B.Y B.θ x t (e i)*(F (e i)).re| ≤ K*‖F‖ := by
      have hei : ‖e i‖ = 1 := by
        simpa only [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i
      rw [abs_mul]
      have hd := H.driftRate_le x hx (e i)
      rw [hei,mul_one] at hd
      have hF := F.le_opNorm (e i)
      rw [hei,mul_one] at hF
      exact mul_le_mul hd ((Complex.abs_re_le_norm _).trans hF) (abs_nonneg _) hK
    exact (Finset.sum_le_sum (fun i _ ↦ hQj i)).trans_eq (by simp [mul_assoc])
  have hL : |L| ≤ b*‖u‖*‖F‖ :=
    (abs_linear_sum _ F u).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGrad (norm_nonneg _))
      (norm_nonneg _)).trans_eq (by ring))
  have hM : |M*(u.re*u.im)| ≤ b*‖u‖*|u.im| := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul hMixed (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
      (by positivity) hb).trans_eq (by ring)
  have hP : |P*‖u‖^2| ≤ p*‖u‖^2 := by rw [abs_mul,abs_of_nonneg (sq_nonneg ‖u‖)]; exact mul_le_mul_of_nonneg_right hPot (sq_nonneg _)
  have hD₁ : |2*ρ^2*D*u.im^2| ≤ 8*K*u.im^2 := by
    simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num,abs_of_nonneg (sq_nonneg ρ),abs_of_nonneg (sq_nonneg u.im)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hv₂ (by norm_num : (0:ℝ) ≤ 2))
      (H.density x hx) (abs_nonneg _) (by norm_num)) (sq_nonneg _)).trans_eq (by ring)
  change |ρ^2*(-2*σ+2*Q*u.im+M*(u.re*u.im)+P*‖u‖^2-L+2*ρ^2*D*u.im^2)| ≤ _
  rw [abs_mul,abs_of_nonneg (sq_nonneg ρ)]
  apply mul_le_mul hv₂ _ (abs_nonneg _) (by norm_num)
  refine ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans ?_
  simp only [abs_mul,show |(-2:ℝ)| = 2 by norm_num,show |(2:ℝ)| = 2 by norm_num] at hM hP hD₁ ⊢
  have hq := mul_le_mul_of_nonneg_right hQ (abs_nonneg u.im)
  have hg := mul_nonneg hK (sq_nonneg (‖F‖-|u.im|))
  have hsq := congrArg (K * ·) (sq_abs u.im)
  nlinarith only [hs,hq,hL,hM,hP,hD₁,hg,hsq,mul_nonneg hK (sq_nonneg ‖F‖),mul_nonneg hK (sq_nonneg u.im)]

private theorem two_products (a b s : ℝ) : s*(a+|b|) ≤ s^2+(a^2+b^2)/2 := by
  nlinarith only [sq_nonneg (s-a),sq_nonneg (s-|b|),sq_abs b]

set_option maxHeartbeats 1500000 in
theorem phase_rate_bound (hw : IsVortexProfile w) (K : ℝ) {Cg Cm : ℝ}
    (hCg : 0 ≤ Cg) (hCm : 0 ≤ Cm) :
    ∃ C ≥ 0, ∀ {B : FilamentData} {t : ℝ}, IsRateBackground w K B t →
      B.ε^(3/4:ℝ) ≤ 1/2 → ∀ {h : ℝ³ → ℂ}, IsSobolevSmooth h →
      (∫ x, phaseCar B t h x) ≤ Cg*energy B t w h →
      B.ε^(3/4:ℝ)*(∫ x in headSet B t, ‖h x‖^2) ≤ Cm*energy B t w h →
      |∫ x, aSpace B t x*phaseRate B t h x| ≤ C*B.auxEnergy t w h := by
  obtain ⟨a,ha,hA⟩ := lower_V_off_core hw
  obtain ⟨Cs,hCs,hSob⟩ := exterior_weighted hw K
  let P := 100*(1+|K| +K^2)*(1+a⁻¹^2)
  let C := P*(1+Cg+Cm+2*Cs*Cg)
  have hP₀ : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro B t H he h hh heG heM
  let Hs := H.toIsStaticBackground
  let e₀ := B.ε^(3/4:ℝ)
  let E := energy B t w h
  let F := (headSet B t)ᶜ
  let m (x : ℝ³) := ‖h x‖^2
  let u := ψ B t h
  let a₀ := aSpace B t
  let G := phaseCar B t h
  have hE := energy_nonneg Hs h
  have hε : 0 ≤ e₀ := Real.rpow_nonneg (scales Hs).2.1.le _
  have hε₁ : e₀ ≤ 1 := he.trans (by norm_num)
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hK := (scales Hs).1
  have hV := hA Hs he
  have hF : F = {x | 4*B.r₁ ≤ B.dist t x} := by ext x; change (¬ B.dist t x < 4*B.r₁) ↔ _; exact not_lt
  have hFm : MeasurableSet F := headSet_measurable.compl
  obtain ⟨g,hg,hgM,hgI,hgB,hgC⟩ := H.mixed
  obtain ⟨v,hv,hvM,hvI,hvB,hvC⟩ := H.potential
  have hgPow (x : ℝ³) : (g x^2)^(3/2:ℝ) = g x^3 := by
    rw [← Real.rpow_natCast_mul (hg x)]
    norm_num [Real.rpow_natCast]
  have hgPowI : Integrable (fun x ↦ (g x^2)^(3/2:ℝ)) := by simpa only [hgPow] using hgI
  have hgPowB : (∫ x, (g x^2)^(3/2:ℝ)) ≤ K := by simpa only [hgPow] using hgB
  obtain ⟨hgL,hgL'⟩ := hSob Hs he hh (g := fun x ↦ g x^2) (fun _ ↦ sq_nonneg _) (hgM.pow_const 2) hgPowI hgPowB
  obtain ⟨hvL,hvL'⟩ := hSob Hs he hh hv hvM hvI hvB
  have hmassI : Integrable m := by
    have hi := (Moving.l2 hh).integrable_norm_rpow (by norm_num) (by norm_num)
    norm_num [m,Real.rpow_two] at hi ⊢
    exact hi
  have hGI : Integrable G := phaseCar_integrable Hs ha hV hh
  let mH := (headSet B t).indicator m
  let gF := F.indicator (fun x ↦ g x^2*‖u x‖^2)
  let vF := F.indicator (fun x ↦ v x*‖u x‖^2)
  have hmH : Integrable mH := (integrable_indicator_iff headSet_measurable).2 hmassI.integrableOn
  have hgF : Integrable gF := (integrable_indicator_iff hFm).2 (hF.symm ▸ hgL)
  have hvF : Integrable vF := (integrable_indicator_iff hFm).2 (hF.symm ▸ hvL)
  let Q (x : ℝ³) := G x+e₀*mH x+gF x+vF x+B.c^2*m x
  have hQI : Integrable Q := ((((hGI.add (hmH.const_mul e₀)).add hgF).add hvF).add (hmassI.const_mul _))
  have hPoint (x : ℝ³) : |a₀ x*phaseRate B t h x| ≤ P*Q x := by
    let A := fderiv ℝ u x
    let J := (u x).im
    let Z := ‖u x‖
    let L := ‖A‖^2+J^2
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have ha₀ : 0 ≤ a₀ x := (cut_mem B _).1
    have ha₁ : a₀ x ≤ 1 := (cut_mem B _).2
    have hQc : 0 ≤ Q x := by
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (phaseCar_nonneg h x)
        (mul_nonneg hε (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)))
        (indicator_nonneg (fun _ _ ↦ by positivity) _))
        (indicator_nonneg (fun z _ ↦ mul_nonneg (hv z) (sq_nonneg _)) _)) (by dsimp [m]; positivity)
    rw [abs_mul,abs_of_nonneg ha₀]
    by_cases hx : B.r₁ ≤ B.dist t x
    · have hU : Z ≤ a⁻¹*‖h x‖ := norm_ψ_le B t h x ha (hV x hx)
      have hU₂ : Z^2 ≤ a⁻¹^2*m x := (pow_le_pow_left₀ (norm_nonneg _) hU 2).trans_eq (by dsimp [m]; ring)
      have hP₁ : 4*(20*K+1) ≤ P := by
        dsimp only [P]; rw [abs_of_pos hK]
        nlinarith only [hK.le,sq_nonneg K,sq_nonneg a⁻¹,mul_nonneg hK.le (sq_nonneg a⁻¹),mul_nonneg (sq_nonneg K) (sq_nonneg a⁻¹)]
      by_cases hnear : x ∈ headSet B t
      · have hnear' : B.dist t x < 4*B.r₁ := hnear
        obtain ⟨_,hM,hP,hGrad⟩ := H.annulus x hx hnear'.le
        have hPoint := phase_point_majorant H hw he h x hx hε hε hM hGrad hP
        change _ ≤ 4*(20*K*L+e₀*Z*(‖A‖+|J|)+e₀*Z^2) at hPoint
        have hYoung : e₀*Z*(‖A‖+|J|)+e₀*Z^2 ≤ L+2*e₀*Z^2 := by
          have h₁ : Z*(‖A‖+|J|) ≤ Z^2+L/2 := two_products ‖A‖ J Z
          have h₂ := mul_le_mul_of_nonneg_left h₁ hε
          nlinarith only [h₂,mul_le_of_le_one_left hL hε₁,hL]
        have hP₂ : 8*a⁻¹^2 ≤ P := by
          dsimp only [P]; nlinarith only [abs_nonneg K,sq_nonneg K,sq_nonneg a⁻¹,
            mul_nonneg (abs_nonneg K) (sq_nonneg a⁻¹),mul_nonneg (sq_nonneg K) (sq_nonneg a⁻¹)]
        have hNearBound : |phaseRate B t h x| ≤ P*(L+e₀*m x) := by
          refine hPoint.trans ?_
          nlinarith only [hYoung,mul_le_mul_of_nonneg_right hP₁ hL,
            mul_le_mul_of_nonneg_right hP₂ (mul_nonneg hε (sq_nonneg ‖h x‖)),
            mul_le_mul_of_nonneg_left hU₂ hε]
        have hFar : x ∉ F := by simpa only [F,mem_compl_iff,not_not] using hnear
        have hQ : Q x = G x+e₀*m x+B.c^2*m x := by
          unfold Q mH gF vF
          rw [indicator_of_mem hnear,indicator_of_notMem hFar,indicator_of_notMem hFar,add_zero,add_zero]
        rw [hQ]
        change _ ≤ P*(a₀ x*L+e₀*m x+B.c^2*m x)
        have hh₁ := mul_le_mul_of_nonneg_left hNearBound ha₀
        have hh₂ := mul_le_of_le_one_left (show 0 ≤ P*(e₀*m x) by dsimp only [m]; positivity) ha₁
        nlinarith only [hh₁,hh₂,show 0 ≤ P*(B.c^2*m x) by dsimp only [m]; positivity]
      · have hFar : x ∈ F := hnear
        have hFar' : 4*B.r₁ ≤ B.dist t x := le_of_not_gt hnear
        have hOne : a₀ x = 1 := cut_one Hs ((by linarith [(scales Hs).2.2.1] : 2*B.r₁ ≤ 4*B.r₁).trans hFar')
        obtain ⟨hMixed,hGrad⟩ := hgC x hx
        let b := g x+K*B.c
        let p := v x+K*B.c^2
        have hb : 0 ≤ b := add_nonneg (hg x) (mul_nonneg hK.le hc)
        have hp : 0 ≤ p := add_nonneg (hv x) (mul_nonneg hK.le (sq_nonneg _))
        have hPoint := phase_point_majorant H hw he h x hx hb hp hMixed hGrad (hvC x hx)
        change _ ≤ 4*(20*K*L+b*Z*(‖A‖+|J|)+p*Z^2) at hPoint
        have hYoung : b*Z*(‖A‖+|J|) ≤ L+b^2*Z^2 := by
          have h₁ : b*Z*(‖A‖+|J|) ≤ (b*Z)^2+L/2 := two_products ‖A‖ J (b*Z)
          nlinarith only [h₁,hL]
        have hb₂ : b^2 ≤ 2*g x^2+2*K^2*B.c^2 := by dsimp only [b]; nlinarith only [sq_nonneg (g x-K*B.c)]
        have hP₂ : 8 ≤ P := by
          dsimp only [P]
          nlinarith only [abs_nonneg K,sq_nonneg K,sq_nonneg a⁻¹,
            mul_nonneg (abs_nonneg K) (sq_nonneg a⁻¹),mul_nonneg (sq_nonneg K) (sq_nonneg a⁻¹)]
        have hP₃ : 4*(2*K^2+K)*a⁻¹^2 ≤ P := by
          dsimp only [P]; rw [abs_of_pos hK]
          nlinarith only [hK.le,sq_nonneg K,sq_nonneg a⁻¹,mul_nonneg hK.le (sq_nonneg a⁻¹),mul_nonneg (sq_nonneg K) (sq_nonneg a⁻¹)]
        have hQ : Q x = L+g x^2*Z^2+v x*Z^2+B.c^2*m x := by
          unfold Q mH gF vF G phaseCar
          rw [indicator_of_notMem hnear,indicator_of_mem hFar,indicator_of_mem hFar,
            show aSpace B t x = 1 from hOne,one_mul,mul_zero,add_zero]
        rw [hQ,hOne,one_mul]
        refine hPoint.trans ?_
        dsimp only [p]
        nlinarith only [hYoung,mul_le_mul_of_nonneg_right hb₂ (sq_nonneg Z),mul_le_mul_of_nonneg_left hU₂
          (show 0 ≤ 4*(2*K^2+K)*B.c^2 by positivity),mul_le_mul_of_nonneg_right hP₁ hL,
          mul_le_mul_of_nonneg_right hP₂ (mul_nonneg (sq_nonneg (g x)) (sq_nonneg Z)),
          mul_le_mul_of_nonneg_right hP₂ (mul_nonneg (hv x) (sq_nonneg Z)),
          mul_le_mul_of_nonneg_right hP₃ (show 0 ≤ B.c^2*m x by dsimp only [m]; positivity),
          mul_nonneg (hv x) (sq_nonneg Z)]
    · have h0 : a₀ x = 0 := cut_zero Hs (show 0 ≤ B.dist t x from infDist_nonneg) (le_of_not_ge hx)
      rw [h0,zero_mul]
      exact mul_nonneg hP₀ hQc
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (hQI.const_mul P) (.of_forall hPoint)).trans ?_)
  rw [integral_const_mul]
  change _ ≤ (P*(1+Cg+Cm+2*Cs*Cg))*B.auxEnergy t w h
  rw [mul_assoc P]
  apply mul_le_mul_of_nonneg_left _ hP₀
  unfold Q
  have h₁ : Integrable (fun x ↦ G x+e₀*mH x) := hGI.add (hmH.const_mul e₀)
  have h₂ : Integrable (fun x ↦ G x+e₀*mH x+gF x) := h₁.add hgF
  have h₃ : Integrable (fun x ↦ G x+e₀*mH x+gF x+vF x) := h₂.add hvF
  rw [integral_add h₃ (hmassI.const_mul _),integral_add h₂ hvF,integral_add h₁ hgF,
    integral_add hGI (hmH.const_mul _),integral_const_mul,integral_const_mul]
  rw [show (∫ x, mH x) = ∫ x in headSet B t, m x from integral_indicator headSet_measurable]
  have hgl : (∫ x, gF x) ≤ Cs*Cg*E := by
    unfold gF
    rw [integral_indicator hFm,hF]
    exact hgL'.trans ((mul_le_mul_of_nonneg_left heG hCs).trans_eq (by ring))
  have hvl : (∫ x, vF x) ≤ Cs*Cg*E := by
    unfold vF
    rw [integral_indicator hFm,hF]
    exact hvL'.trans ((mul_le_mul_of_nonneg_left heG hCs).trans_eq (by ring))
  change _ ≤ (1+Cg+Cm+2*Cs*Cg)*(E+B.c^2*(∫ x, m x))
  nlinarith only [heM,heG,hgl,hvl,hE,mul_nonneg hCg (show 0 ≤ B.c^2*(∫ x, m x) by
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)),
    mul_nonneg hCm (show 0 ≤ B.c^2*(∫ x, m x) by exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)),
    mul_nonneg (mul_nonneg hCs hCg) (show 0 ≤ B.c^2*(∫ x, m x) by
      exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))]

end GPFilament.Derivative

end
