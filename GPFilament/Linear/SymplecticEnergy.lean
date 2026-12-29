/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.SymplecticEnergyStatic
public import GPFilament.Linear.StaticLift
public import GPFilament.Linear.SymplecticDeriv
import GPFilament.Linear.LiftTime
import GPFilament.Linear.LiftGram
import GPFilament.Linear.LiftEnergy
import GPFilament.Linear.Projections
import GPFilament.Linear.ProjectionsAuxiliary
import GPFilament.Linear.RegionalComparison

/-! # The energy of the symplectic coefficients along the linearised equation -/

@[expose] public noncomputable section

open Set Function MeasureTheory
open scoped ContDiff InnerProductSpace

namespace GPFilament

open SymplecticEnergy Moving
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace SymplecticEnergy

/-- Uniform in the background, at a fixed tube radius and all sufficiently small scales. -/
def UniformStaticBounds (w : ℝ → ℝ) (K : ℝ) (P : ℕ) : Prop :=
  ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ e > 0,
    ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {t : ℝ},
      IsLiftBackground w K P B μ t → B.d = d → B.ε ≤ e → StaticBounds B t w C

theorem StaticBounds.mono {B : FilamentData} {t : ℝ} {w : ℝ → ℝ} {C C' : ℝ}
    (h : StaticBounds B t w C) (hC : C ≤ C') (hε : 0 ≤ B.ε) :
    StaticBounds B t w C' := by
  intro a ha hp A A' Q
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  obtain ⟨h₁,h₂⟩ := h ha hp
  refine ⟨h₁.trans (mul_le_mul_of_nonneg_right hC (by positivity)),?_⟩
  intro u hu
  exact (h₂ hu).trans (by gcongr)

end SymplecticEnergy

set_option maxHeartbeats 850000 in
/-- The coefficient energy estimate from the diagonal and mixed static lift estimates. -/
theorem symplectic_energy_from_static {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ)
    (hStatic : UniformStaticBounds w K P) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {F Φ : ℝ³ → ℝ → ℂ}, (∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) → B.d = d → B.ε ≤ ε₀ →
      IsSlabSobolev B.T F → IsSlabSobolev B.T Φ → IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2) (fun x t ↦ -B.V x t ^ 2) F Φ → ∀ t ∈ Icc 0 B.T,
        let β := B.coreCoeff t w χ (Φ · t)
        let b := B.symplecticCoeff t (Φ · t)
        let u : ℝ³ → ℂ := fun x ↦ Φ x t - B.lift t β x
        ∃ D : ℝ, HasDerivWithinAt (fun t ↦ B.coeffSq (B.symplecticCoeff t (Φ · t))) D (Icc 0 B.T) t ∧
          B.c * |D| ≤ C * (|Real.log B.ε| * (B.transverseEnergy t w u + B.longForm t (Φ · t) + B.c * (B.coeffSq β + B.coeffSq b))
            + √(|Real.log B.ε| * B.coeffSq b) * √(∫ x, ‖F x t‖ ^ 2)) := by
  obtain ⟨dS,hdS,hS⟩ := hStatic
  obtain ⟨dD,hdD,hD⟩ := symplectic_deriv hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨dP,hdP,hP⟩ := compare_projections hw hχ hχ₀ hχ₁ hχ₂ K P
  obtain ⟨dT,hdT,hT⟩ := lift_time hw K P
  obtain ⟨G,hG,hGram⟩ := lift_gram hw K P
  obtain ⟨Ce,hEnergy⟩ := lift_energy hw K P
  obtain ⟨m,hm,hLower⟩ := Regional.lower_V_off_core hw
  obtain ⟨eL,heL,hLogSmall⟩ := Regional.eventually_log_small (M := 1) (η := 1)
    (p := 1/2) (q := 0) zero_lt_one (by norm_num)
  let d₀ := min 1 (min (min dS dD) (min dP dT))
  refine ⟨d₀,lt_min zero_lt_one (lt_min (lt_min hdS hdD) (lt_min hdP hdT)),?_⟩
  intro d hd
  have ⟨hd₁,⟨⟨hdS',hdD'⟩,hdP',hdT'⟩⟩ : d ≤ 1 ∧ (d ≤ dS ∧ d ≤ dD) ∧ d ≤ dP ∧ d ≤ dT := by
    simpa only [d₀,le_min_iff] using hd.2
  obtain ⟨Cs,eS,heS,hStatic⟩ := hS d ⟨hd.1,hdS'⟩
  obtain ⟨Cd,eD,heD,hDeriv⟩ := hD d ⟨hd.1,hdD'⟩
  obtain ⟨Cp,eP,heP,hProj⟩ := hP d ⟨hd.1,hdP'⟩
  obtain ⟨Ct,eT,heT,hTime⟩ := hT d ⟨hd.1,hdT'⟩
  obtain ⟨eG,heG,hGram'⟩ := hGram d ⟨hd.1,hd₁⟩
  obtain ⟨eE,heE,hEnergy'⟩ := hEnergy d ⟨hd.1,hd₁⟩
  let e := min (min (min eS eD) (min eP eT))
    (min (min eG eE) (min eL (min (1/4) (Real.exp (-1)))))
  have he : 0 < e := lt_min (lt_min (lt_min heS heD) (lt_min heP heT))
    (lt_min (lt_min heG heE) (lt_min heL (lt_min (by norm_num) (Real.exp_pos _))))
  let S := max 1 Cs
  let E := max 1 Ce
  let T := max 1 Ct
  let D := max 1 Cd
  let P₀ := max 1 Cp
  let M := 1+G^2+2*G^2*D+2*G^6+P₀
  let N := (E+1)*(M+G^2+1)
  let J := (T+E)*(G^2+1)
  let Q := E*G^2+1
  let C := 2*(N+5*S*N+T*N+J+G^2+Q)
  have hS₁ : 1 ≤ S := le_max_left _ _
  have hE₁ : 1 ≤ E := le_max_left _ _
  have hT₁ : 1 ≤ T := le_max_left _ _
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hP₁ : 1 ≤ P₀ := le_max_left _ _
  have hS₀ : 0 ≤ S := by linarith
  have hE₀ : 0 ≤ E := by linarith
  have hT₀ : 0 ≤ T := by linarith
  have hD₀ : 0 ≤ D := by linarith
  have hP₀ : 0 ≤ P₀ := by linarith
  have hG₀ : 0 ≤ G := by linarith
  have hM : 1 ≤ M := by dsimp [M]; nlinarith only [sq_nonneg G,
    show 0 ≤ 2*G^2*D from by positivity, show 0 ≤ 2*G^6 from by positivity,hP₀]
  have hM₀ : 0 ≤ M := by linarith
  have hMN : M ≤ N := by
    dsimp [N]
    nlinarith only [mul_nonneg hE₀ hM₀,mul_nonneg hE₀ (sq_nonneg G),sq_nonneg G,hE₀]
  have hN : 1 ≤ N := hM.trans hMN
  have hN₀ : 0 ≤ N := by linarith
  refine ⟨C,e,he,?_⟩
  intro B μ F Φ HB hBd heB hF hΦ hEq t ht β b u
  have ⟨⟨⟨heS',heD'⟩,heP',heT'⟩,⟨heG',heE'⟩,heL',he₄,heexp⟩ :
      ((B.ε ≤ eS ∧ B.ε ≤ eD) ∧ B.ε ≤ eP ∧ B.ε ≤ eT) ∧
        (B.ε ≤ eG ∧ B.ε ≤ eE) ∧ B.ε ≤ eL ∧ B.ε ≤ 1/4 ∧ B.ε ≤ Real.exp (-1) := by
    simpa only [e,le_min_iff] using heB
  have H := HB t ht
  have Hs := H.toIsRateBackground.toIsStaticBackground
  obtain ⟨hBL,hBT,hε,_⟩ := H.toIsMovingTube.positive
  let ℓ := |Real.log B.ε|
  have hℓ : 1 ≤ ℓ := by
    have hh := (Real.log_le_log hε heexp).trans_eq (Real.log_exp _)
    change 1 ≤ |Real.log B.ε|
    linarith only [hh,neg_le_abs (Real.log B.ε)]
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hε₁ : B.ε ≤ 1 := he₄.trans (by norm_num)
  have hεsq : B.ε^2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hc : 0 < B.c := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hℓ)
  have hεc : B.ε^2 ≤ B.c := le_mul_of_one_le_right (sq_nonneg _) hℓ
  have hmod : B.ε^(3/4:ℝ) ≤ 1/2 := by
    calc
      _ ≤ B.ε^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
      _ = Real.sqrt B.ε := (Real.sqrt_eq_rpow _).symm
      _ ≤ Real.sqrt (1/4) := Real.sqrt_le_sqrt he₄
      _ = _ := by norm_num
  have hsmall : B.ε^2*ℓ^3 ≤ 1 := by
    have H := hLogSmall hε heL'
    rw [one_mul,Real.rpow_zero,mul_one,← Real.sqrt_eq_rpow] at H
    have hs : 0 ≤ Real.sqrt B.ε*(1+ℓ) := by positivity
    have hp := pow_le_one₀ hs H (n := 4)
    rw [mul_pow,show (Real.sqrt B.ε)^4 = B.ε^2 from by
      rw [show (4:ℕ) = 2*2 from by decide,pow_mul,Real.sq_sqrt hε.le]] at hp
    have hpow : ℓ^3 ≤ (1+ℓ)^4 := by
      nlinarith only [hℓ₀,pow_nonneg hℓ₀ 4,pow_nonneg hℓ₀ 3,pow_nonneg hℓ₀ 2]
    exact (mul_le_mul_of_nonneg_left hpow (sq_nonneg B.ε)).trans hp
  let h := (Φ · t)
  let X := B.transverseEnergy t w u + B.longForm t h + B.c*(B.coeffSq β+B.coeffSq b)
  let ZZ (a : ℝ → ℝ²) := (movingDeriv B.T B.Y B.θ (fun x r ↦ B.lift r a x) · t)
  let U := B.transverseEnergy t w u+B.farForm t u
  have hh : IsSobolevSmooth h := slab_smooth_slice hBT hΦ ht
  have hFF := l2 (slab_smooth_slice hBT hF ht)
  obtain ⟨hCoeffs,hu,_,hfar,_,hβd,_⟩ := hProj H hBd heP' hh
  obtain ⟨hβ,hβp⟩ := hCoeffs β (by
    simp only [mem_insert_iff,mem_singleton_iff]
    exact Or.inl rfl)
  have hcoef (a : ℝ → ℝ²) : 0 ≤ B.coeffSq a := Projections.coeffSq_nonneg hε.le hBL.le _
  have hη := Regional.transverseEnergy_nonneg Hs u
  have hS0 := Regional.longForm_nonneg Hs h
  change B.farForm t u = B.farForm t h at hfar
  have hUS : U ≤ B.transverseEnergy t w u+B.longForm t h := by
    dsimp [U]
    rw [hfar]
    exact add_le_add_right (Regional.farForm_le_longForm Hs hm (hLower Hs hmod) hh.1) _
  have hU₀ : 0 ≤ U := add_nonneg hη (Regional.farForm_nonneg Hs u)
  have hcoeff₀ := add_nonneg (hcoef β) (hcoef b)
  have hX : 0 ≤ X := add_nonneg (add_nonneg hη hS0) (mul_nonneg hc.le hcoeff₀)
  have hUV : U ≤ X := hUS.trans (le_add_of_nonneg_right (mul_nonneg hc.le hcoeff₀))
  have hSX : B.longForm t h ≤ X := by
    dsimp [X]
    linarith only [hη,mul_nonneg hc.le hcoeff₀]
  let a (s : ℝ) := (-(B.liftGram t s 0 1)⁻¹) • NormalKernel.rotR (b s)
  obtain ⟨ha,hap,hAa,hAd,V,Mt,hMt,hPower,hPair⟩ :=
    gram_time_identity H.toIsMovingTube hΦ hG (fun r hr ↦ hGram' (HB r hr) hBd heG') ht
  let Aa := B.coeffSq a
  let Ad := B.coeffSq (fun s ↦ B.ε • deriv a s)
  let Bd := B.coeffSq (fun s ↦ B.ε • deriv β s)
  have hBX : B.c*(B.coeffSq β+B.coeffSq b) ≤ X :=
    le_add_of_nonneg_left (add_nonneg hη hS0)
  have hbX : B.c*B.coeffSq b ≤ X :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hcoef β)) hc.le).trans hBX
  have haCX : B.c*Aa ≤ G^2*X := by
    calc
      _ ≤ B.c*(G^2*B.coeffSq b) := mul_le_mul_of_nonneg_left hAa hc.le
      _ = G^2*(B.c*B.coeffSq b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbX (sq_nonneg _)
  have hca : B.c*(Aa+B.coeffSq β) ≤ N*X := by
    have hβX : B.c*B.coeffSq β ≤ X :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hcoef b)) hc.le).trans hBX
    have hle : G^2+1 ≤ N := by
      apply le_trans _ hMN
      dsimp [M]
      linarith only [show 0 ≤ 2*G^2*D from by positivity,show 0 ≤ 2*G^6 from by positivity,hP₀]
    rw [mul_add]
    exact (add_le_add haCX hβX).trans (by
      calc
        _ = (G^2+1)*X := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hle hX)
  have hsd := (hDeriv H hBd heD' hh).1
  have hdb : B.coeffSq (fun s ↦ B.ε • deriv b s) ≤ D*ℓ*X := by
    refine hsd.trans ?_
    have he := mul_le_mul_of_nonneg_right (le_max_right 1 Cd) (mul_nonneg hℓ₀ hX)
    dsimp [X,ℓ,h]
    convert he using 1 <;> ring
  have hBdX : Bd ≤ P₀*X := by
    have h₁ : B.longForm t h + B.ε^2*(B.coeffSq β+B.transverseEnergy t w u) ≤ X := by
      have ha := mul_le_mul_of_nonneg_right hεc (hcoef β)
      have hb := mul_le_of_le_one_left hη hεsq
      dsimp [X]
      nlinarith only [ha,hb,mul_nonneg hc.le (hcoef b)]
    refine hβd.trans ((mul_le_mul_of_nonneg_right (le_max_right 1 Cp) ?_).trans
      (mul_le_mul_of_nonneg_left h₁ hP₀))
    exact add_nonneg hS0 (mul_nonneg (sq_nonneg _) (add_nonneg (hcoef β) hη))
  have hAdX : Ad+Bd ≤ M*ℓ*X := by
    have he := (mul_le_mul_of_nonneg_right hεc (hcoef b)).trans hbX
    have h₁ := mul_le_mul_of_nonneg_left hdb (show 0 ≤ 2*G^2 from by positivity)
    have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*G^6 from by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hℓ (show 0 ≤ (2*G^6+P₀)*X from by positivity)
    change Ad ≤ 2*G^2*B.coeffSq (fun s ↦ B.ε • deriv b s)+2*G^6*B.ε^2*B.coeffSq b at hAd
    dsimp [M]
    nlinarith only [hAd,hBdX,h₁,h₂,h₃,mul_nonneg hℓ₀ hX,mul_nonneg (sq_nonneg G) (mul_nonneg hℓ₀ hX)]
  have hAdN : Ad+Bd ≤ N*ℓ*X :=
    hAdX.trans (by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_right hMN (mul_nonneg hℓ₀ hX))
  have hEa := hEnergy' H hBd heE' ha hap
  have hEβ := hEnergy' H hBd heE' hβ hβp
  have hLin : B.longForm t (B.lift t a) ≤ N*ℓ^2*X := by
    have hAd' : Ad ≤ M*ℓ*X := (le_add_of_nonneg_right (hcoef _)).trans hAdX
    have hAa' := (mul_le_mul_of_nonneg_right hεc (hcoef a)).trans haCX
    have hle : E*(M+G^2) ≤ N := by dsimp [N]; nlinarith only [hM₀,hE₀,sq_nonneg G]
    calc
      _ ≤ E*ℓ*(Ad+B.ε^2*Aa) := hEa.2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 Ce) hℓ₀)
        (add_nonneg (hcoef _) (mul_nonneg (sq_nonneg _) (hcoef a))))
      _ ≤ E*ℓ*(M*ℓ*X+G^2*X) := mul_le_mul_of_nonneg_left (add_le_add hAd' hAa') (by positivity)
      _ ≤ E*ℓ*(M*ℓ*X+G^2*ℓ*X) := by
        gcongr
        exact le_mul_of_one_le_right (sq_nonneg G) hℓ
      _ = (E*(M+G^2))*(ℓ^2*X) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
  have hl := slab_smooth_slice hBT (lift_slab H.toIsMovingTube hβ hβp) ht
  have hdecomp : h = u+B.lift t β := funext fun _ ↦ (sub_add_cancel _ _).symm
  have hForm := static_form_control H hm (hLower Hs hmod) hS₀ hN hX hℓ hsmall
    (StaticBounds.mono (hStatic H hBd heS') (le_max_right 1 Cs) hε.le)
    ha hap hβ hβp hh hu hdecomp hca hAdN hUV hSX hLin
  obtain ⟨hZ,hZm,hZu⟩ := hTime H hBd heT' ha hap
  have hLm : (∫ x, ‖B.lift t a x‖^2) ≤ (E*G^2)*(ℓ*B.coeffSq b) := by
    calc
      _ ≤ E*ℓ*Aa := hEa.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right 1 Ce) hℓ₀) (hcoef a))
      _ ≤ (E*ℓ)*(G^2*B.coeffSq b) := mul_le_mul_of_nonneg_left hAa (mul_nonneg hE₀ hℓ₀)
      _ = _ := by ring
  have hForce : |∫ x, ⟪B.lift t a x,F x t⟫_ℝ| ≤ Q*(
      √(ℓ*B.coeffSq b)*√(∫ x, ‖F x t‖^2)) := by
    have hk := slab_smooth_slice hBT (lift_slab H.toIsMovingTube ha hap) ht
    refine (integral_inner_le_sqrt (l2 hk) hFF).trans ?_
    have H := Real.sqrt_le_sqrt hLm
    rw [Real.sqrt_mul (show 0 ≤ E*G^2 from by positivity)] at H
    have hQ : √(E*G^2) ≤ Q := by
      have ht : 0 ≤ E*G^2 := by positivity
      have h : (√(E*G^2))^2 ≤ Q^2 := by
        rw [Real.sq_sqrt ht]
        dsimp [Q]
        nlinarith only [ht,sq_nonneg (E*G^2)]
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by dsimp [Q]; positivity) h
    exact ((mul_le_mul_of_nonneg_right (H.trans
      (mul_le_mul_of_nonneg_right hQ (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hMoveU : B.c*|∫ x, ⟪Complex.I*ZZ a x,u x⟫_ℝ| ≤ T*N*X := by
    have hY := mul_sqrt_le_add (add_nonneg hη (Regional.farForm_nonneg Hs _))
      (show (B.ε*√Aa)^2 ≤ N*X from by
        rw [mul_pow,Real.sq_sqrt (hcoef a)]
        exact ((mul_le_mul_of_nonneg_right hεc (hcoef a)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hcoef β)) hc.le)).trans hca)
      (hUV.trans (le_mul_of_one_le_left hX hN))
    calc
      _ ≤ Ct*B.ε*√Aa*√U := hZu hu
      _ ≤ T*(B.ε*√Aa*√U) := by
        rw [← mul_assoc T,← mul_assoc]
        gcongr
        exact le_max_right _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hY hT₀).trans_eq (by ring)
  have hMoveLift : B.c*|∫ x, ⟪Complex.I*ZZ a x,B.lift t β x⟫_ℝ| ≤ J*ℓ*X := by
    have hZi := (l2 hZ).const_mul Complex.I
    have hiZ : (∫ x, ‖Complex.I*ZZ a x‖^2) = ∫ x, ‖ZZ a x‖^2 := by
      simp only [norm_mul,Complex.norm_I,one_mul]
    have hmz : (∫ x, ‖ZZ a x‖^2) ≤ T*ℓ*Aa := hZm.trans
      (by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right 1 Ct) (mul_nonneg hℓ₀ (hcoef a)))
    have hml : (∫ x, ‖B.lift t β x‖^2) ≤ E*ℓ*B.coeffSq β := hEβ.1.trans
      (by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right 1 Ce) (mul_nonneg hℓ₀ (hcoef β)))
    have hf := integral_inner_le_sqrt hZi (l2 hl)
    rw [hiZ] at hf
    have ha := (mul_le_mul_of_nonneg_left hmz hc.le).trans (by
      calc
        _ = (T*ℓ)*(B.c*Aa) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left haCX (by positivity))
    have hb : B.c*(∫ x, ‖B.lift t β x‖^2) ≤ (E*ℓ)*X := calc
      _ ≤ B.c*(E*ℓ*B.coeffSq β) := mul_le_mul_of_nonneg_left hml hc.le
      _ = (E*ℓ)*(B.c*B.coeffSq β) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hcoef b)) hc.le).trans hBX) (by positivity)
    let A₁ : ℝ := ∫ x, ‖ZZ a x‖^2
    let A₂ : ℝ := ∫ x, ‖B.lift t β x‖^2
    have h₁ : 0 ≤ A₁ := integral_nonneg (fun _ ↦ sq_nonneg _)
    have h₂ : 0 ≤ A₂ := integral_nonneg (fun _ ↦ sq_nonneg _)
    have hYoung : √A₁*√A₂ ≤ (A₁+A₂)/2 := by
      nlinarith only [sq_nonneg (√A₁-√A₂), Real.sq_sqrt h₁, Real.sq_sqrt h₂]
    refine (mul_le_mul_of_nonneg_left hf hc.le).trans ((mul_le_mul_of_nonneg_left hYoung hc.le).trans ?_)
    change B.c*((A₁+A₂)/2) ≤ _
    dsimp only [A₁,A₂]
    dsimp [J]
    nlinarith only [ha,hb,mul_nonneg hE₀ (mul_nonneg (sq_nonneg G) (mul_nonneg hℓ₀ hX)),
      mul_nonneg hT₀ (mul_nonneg hℓ₀ hX),mul_nonneg hE₀ (mul_nonneg hℓ₀ hX)]
  have hMove : B.c*|∫ x, ⟪Complex.I*ZZ a x,h x⟫_ℝ| ≤ (T*N+J)*ℓ*X := by
    have hZuI := l1_inner ((l2 hZ).const_mul Complex.I) (l2 hu)
    have hZlI := l1_inner ((l2 hZ).const_mul Complex.I) (l2 hl)
    rw [hdecomp]
    simp only [Pi.add_apply,inner_add_right]
    rw [integral_add hZuI hZlI]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hc.le).trans ?_
    nlinarith only [hMoveU,hMoveLift,mul_le_mul_of_nonneg_right hℓ (show 0 ≤ T*N*X from by positivity)]
  let W := √(ℓ*B.coeffSq b)*√(∫ x, ‖F x t‖^2)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  let f := movingForm B.c (B.V · t) (B.Y · t) (B.θ · t) (B.lift t a) h
  let j := ∫ x, ⟪Complex.I*ZZ a x,h x⟫_ℝ
  let p := ∫ x, ⟪B.lift t a x,F x t⟫_ℝ
  have hd := pairing_deriv hc hBT Hs.data (lift_slab H.toIsMovingTube ha hap) hΦ hF hEq ht
  have he : (V+Mt)*B.c = B.c*j-f-p := (eq_div_iff hc.ne').mp (by
    let q (r : ℝ) := ∫ x, ⟪Complex.I*B.lift r a x,Φ x r⟫_ℝ
    have hu := uniqueDiffOn_Icc hBT t ht
    calc
      V+Mt = derivWithin q (Icc 0 B.T) t := (hPair.derivWithin hu).symm
      _ = _ := hd.derivWithin hu)
  have hMg : B.c*|Mt| ≤ G^2*X :=
    ((mul_le_mul_of_nonneg_left hMt hc.le).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hbX (sq_nonneg _))
  have hFin : B.c*|2*V| ≤ C*(ℓ*X+W) := by
    have h₀ : B.c*V = B.c*j-f-p-B.c*Mt := by linarith only [he]
    have hsum : |B.c*j-f-p-B.c*Mt| ≤ B.c*|j|+|f|+|p|+B.c*|Mt| := by
      refine ((abs_sub (B.c*j-f-p) (B.c*Mt)).trans
        (add_le_add ((abs_sub (B.c*j-f) p).trans
          (add_le_add (abs_sub (B.c*j) f) le_rfl)) le_rfl)).trans_eq ?_
      rw [abs_mul B.c j,abs_mul B.c Mt,abs_of_pos hc]
    have hGm := hMg.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hX hℓ) (sq_nonneg G))
    have hBound : B.c*|j|+|f|+|p|+B.c*|Mt| ≤
        (T*N+J)*ℓ*X + (N+5*S*N)*ℓ*X + Q*W + G^2*(ℓ*X) :=
      add_le_add (add_le_add (add_le_add hMove hForm) hForce) hGm
    calc
      _ = 2*|B.c*V| := by rw [abs_mul 2 V,abs_mul B.c V,abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos hc,mul_left_comm B.c]
      _ = 2*|B.c*j-f-p-B.c*Mt| := by rw [h₀]
      _ ≤ 2*((T*N+J)*ℓ*X+(N+5*S*N)*ℓ*X+Q*W+G^2*(ℓ*X)) :=
        mul_le_mul_of_nonneg_left (hsum.trans hBound) (by norm_num)
      _ ≤ _ := by
        dsimp [C]
        nlinarith only [show 0 ≤ (N+5*S*N+T*N+J+G^2)*W from by positivity,
          show 0 ≤ Q*(ℓ*X) from by positivity]
  exact ⟨2*V,hPower,hFin⟩

/-- L14 (Lemma 8.11, `linear-eq-projectedenergy`), with a forcing: the symplectic coefficients change slowly along the linearised equation. -/
theorem symplectic_energy {w χ : ℝ → ℝ} (hw : IsVortexProfile w) (hχ : Continuous χ) (hχ₀ : ∀ r, 0 ≤ χ r) (hχ₁ : 0 < χ 0) {ϱ : ℝ} (hχ₂ : ∀ r, ϱ ≤ r → χ r = 0) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C, ∃ ε₀ > 0, ∀ {B : FilamentData} {μ : ℝ → ℝ² → ℝ → ℂ} {F Φ : ℝ³ → ℝ → ℂ}, (∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) → B.d = d → B.ε ≤ ε₀ →
      IsSlabSobolev B.T F → IsSlabSobolev B.T Φ → IsSchrodingerSolution B.c B.T (fun x t ↦ 1 - 2 * ‖B.V x t‖ ^ 2) (fun x t ↦ -B.V x t ^ 2) F Φ → ∀ t ∈ Icc 0 B.T,
        let β := B.coreCoeff t w χ (Φ · t)
        let b := B.symplecticCoeff t (Φ · t)
        let u : ℝ³ → ℂ := fun x ↦ Φ x t - B.lift t β x
        ∃ D : ℝ, HasDerivWithinAt (fun t ↦ B.coeffSq (B.symplecticCoeff t (Φ · t))) D (Icc 0 B.T) t ∧
          B.c * |D| ≤ C * (|Real.log B.ε| * (B.transverseEnergy t w u + B.longForm t (Φ · t) + B.c * (B.coeffSq β + B.coeffSq b))
            + √(|Real.log B.ε| * B.coeffSq b) * √(∫ x, ‖F x t‖ ^ 2)) :=
  symplectic_energy_from_static hw hχ hχ₀ hχ₁ hχ₂ K P (lift_static hw K P)

end GPFilament

end
