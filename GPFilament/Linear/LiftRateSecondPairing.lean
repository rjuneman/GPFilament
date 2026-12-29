/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateEnvelopes
public import GPFilament.Linear.LiftRateSecondCore
public import GPFilament.Linear.LiftRateSecondExterior
public import GPFilament.Linear.LiftRateSupport
import GPFilament.Linear.LiftStaticPairing
import GPFilament.Linear.PairingEnvelopes
import GPFilament.Linear.LiftMeasure
import GPFilament.Linear.LiftTimeSupport
import GPFilament.Linear.RegionalGeometry
import GPFilament.Linear.RegionalComparison

/-! # The mixed pairing with the twice-differentiated material lift -/

@[expose] public noncomputable section

open Set Metric Function MeasureTheory
open scoped ContDiff InnerProductSpace Interval

namespace GPFilament.LiftRate

open LiftSize LiftStatic TubePairing

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The twice-differentiated lift, with the factor `ic` from the form operator. -/
def secondMaterialSource (B : FilamentData) (a : ℝ → ℝ²) (t : ℝ) (x : ℝ³) : ℂ :=
  Complex.I * (B.c : ℂ) * movingDeriv B.T B.Y B.θ (timeLift B a) x t

theorem second_material_smooth {w K P B μ t} (H : IsLiftBackground w K P B μ t)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    ContDiff ℝ ∞ (secondMaterialSource B a t) := by
  have hT := H.toIsMovingTube.positive.2.1
  have hs := movingDeriv_sobolev hT H.data (timeLift_slab H ha hp)
  exact contDiff_const.mul (Moving.slab_smooth_slice hT hs H.scales.2.2.2.2.2.2.2.2).1

theorem second_material_envelope {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ C ≥ 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d ≤ 1 → B.ε ≤ 1 →
      K*B.ε*|Real.log B.ε| ≤ 1 →
      HasSourceEnvelope B t
        (fun s y ↦ (B.area t s y : ℂ)*secondMaterialSource B a t (B.point t s y)) a
        (C*B.c) (fun r ↦ C*secondPhase B.ε r) (fun r ↦ C*secondAmplitude B.ε r) := by
  obtain ⟨A,hA,hAB⟩ := second_material_lift_core_bound hw K
  obtain ⟨D,hD,hDB⟩ := second_material_lift_exterior_bound hw K P
  let k := max 0 K
  let N := max A D
  let C := (3/2)*k*N
  have hN : 0 ≤ N := hA.trans (le_max_left _ _)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro B μ H t ht a ha hp hd he hsmall
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have he₀ := Ht.scales.2.2.2.1
  have hk : k = K := max_eq_right (zero_le_one.trans (gram_background_K Ht))
  have hK : 0 ≤ K := zero_le_one.trans (gram_background_K Ht)
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  let G (s : ℝ) (y : ℝ²) := (B.area t s y : ℂ)*secondMaterialSource B a t (B.point t s y)
  have harea := (LiftGeometry.area_smooth Ht.toIsMovingTube).continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun p : ℝ × ℝ² ↦ ⟨mem_univ p,ht⟩)
  have hG : Continuous (fun p : ℝ × ℝ² ↦ G p.1 p.2) := (Complex.ofRealCLM.continuous.comp harea).mul
    ((second_material_smooth Ht ha hp).continuous.comp (Regional.point_smooth Hs).continuous)
  have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
    continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hP : ContinuousOn (fun r ↦ C*secondPhase B.ε r) (Icc 1 B.R) := by
    unfold secondPhase
    simpa only [div_eq_mul_inv,Pi.add_apply,Pi.pow_apply,FilamentData.c] using
      ((((hi.pow 2).add (hi.const_mul (B.ε^(1/8:ℝ)))).add continuousOn_const).const_mul B.c).const_mul C
  have hQ : ContinuousOn (fun r ↦ C*secondAmplitude B.ε r) (Icc 1 B.R) := by
    unfold secondAmplitude
    exact ((hi.add continuousOn_const).const_mul B.c).const_mul C
  refine ⟨mul_nonneg hC hc,hG.continuousOn,hP,hQ,?_,?_,?_⟩
  · intro r hr
    have hr₀ := zero_lt_one.trans_le hr.1
    unfold secondPhase secondAmplitude
    exact ⟨by positivity,by positivity⟩
  · intro s y hy
    have hy' : y ∈ ball 0 B.R := mem_ball_zero_iff.mpr (hy.trans_lt (by
      linarith only [Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]))
    change ‖G s y‖ ≤ _
    dsimp only [G]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hh := hAB H ht ha hp hd he hsmall s y hy
    change ‖secondMaterialSource B a t (B.point t s y)‖ ≤ _ at hh
    have hAN : A ≤ N := le_max_left A D
    have h := mul_le_mul (gram_area_value Ht s (mem_ball_zero_iff.mp hy').le).1
      (hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAN hc) (norm_nonneg (a s))))
      (norm_nonneg _) (by positivity)
    exact h.trans_eq (by unfold C; rw [hk]; ring)
  · intro s y hr hy
    let V := B.V (B.point t s y) t
    have hr₀ : 0 < ‖y‖ := by linarith only [hr,Ht.scales.2.2.2.2.2.1]
    change |⟪Complex.I*V,G s y⟫_ℝ| ≤ _ ∧ |⟪V,G s y⟫_ℝ| ≤ _
    by_cases hlt : ‖y‖ < B.R
    · have hY := mem_ball_zero_iff.mpr hlt
      have h := hDB H ht ha hp hd he s y (by linarith only [hr,Ht.scales.2.2.2.2.2.1]) hY
      have one {W : ℂ} {e : ℝ} (he' : 0 ≤ e)
          (hb : |⟪W,secondMaterialSource B a t (B.point t s y)⟫_ℝ| ≤ D*B.c*‖a s‖*e) :
          |⟪W,G s y⟫_ℝ| ≤ C*(B.c*e)*‖a s‖ := by
        dsimp only [G]
        rw [← Complex.real_smul,real_inner_smul_right,abs_mul]
        have hdom := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right A D) hc) (norm_nonneg (a s))) he'
        have h' := mul_le_mul (gram_area_value Ht s hy).1 (hb.trans hdom) (abs_nonneg _) (by positivity)
        exact h'.trans_eq (by unfold C; rw [hk]; ring)
      exact ⟨one (by positivity) h.1,one (by positivity) h.2⟩
    · have hr' : ‖y‖ = B.R := le_antisymm hy (le_of_not_gt hlt)
      have heq : B.dist t (B.point t s y) = B.R := by
        rw [Regional.dist_point Hs s _,hr']
        rw [Regional.radius,LiftGeometry.radius_eq]
        linarith [LiftGeometry.radius_pos Ht.toIsMovingTube]
      have hz : G s y = 0 := by simp [G,secondMaterialSource,second_material_lift_zero H ht hp heq.ge]
      rw [hz,inner_zero_right,inner_zero_right,abs_zero]
      unfold secondPhase secondAmplitude
      exact ⟨by positivity,by positivity⟩

theorem second_material_pairing_eq {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) {u : ℝ³ → ℂ} (hu : Continuous u) :
    (∫ x, ⟪secondMaterialSource B a t x,u x⟫_ℝ) = sourcePairing B t
      (fun s y ↦ (B.area t s y : ℂ)*secondMaterialSource B a t (B.point t s y)) u := by
  have Ht := H t ht
  have h : Continuous (fun x ↦ ⟪secondMaterialSource B a t x,u x⟫_ℝ) :=
    (second_material_smooth Ht ha hp).continuous.inner hu
  rw [LiftTime.tube_integral Ht.toIsMovingTube ht h (fun x hx ↦ by
    simp [secondMaterialSource,second_material_lift_zero H ht hp hx])]
  unfold sourcePairing
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  dsimp only
  rw [← Complex.real_smul,real_inner_smul_left]

theorem second_material_pairing_bound {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ) :
    ∃ d₀ > 0, ∀ d ∈ Ioc 0 d₀, ∃ C ≥ 0, ∃ ε₀ > 0, ∀ {B μ}
      (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (_ht : t ∈ Icc 0 B.T)
      {a : ℝ → ℝ²}, ContDiff ℝ ∞ a → Periodic a B.L → B.d = d → B.ε ≤ ε₀ →
      ∀ {u : ℝ³ → ℂ}, IsSobolevSmooth u →
        |∫ x, ⟪secondMaterialSource B a t x,u x⟫_ℝ| ≤ C*B.ε*√(B.coeffSq a)*
          √(B.transverseEnergy t w u + B.farForm t u) := by
  obtain ⟨d₀,hd₀,hPair⟩ := sourcePairing_bound hw K
  obtain ⟨A,hA,hEnv⟩ := second_material_envelope hw K P
  obtain ⟨D,hD,e₂,he₂,hSize⟩ := second_sizes
  obtain ⟨e₃,he₃,hSmall⟩ := Regional.eventually_log_small (M := max K 0) (η := 1)
    (p := 1) (q := 0) zero_lt_one zero_lt_one
  refine ⟨min 1 d₀,lt_min zero_lt_one hd₀,?_⟩
  intro d hd
  obtain ⟨M,hM,e,he,hBound⟩ := hPair d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  refine ⟨M*A*D,by positivity,min 1 (min e (min e₂ e₃)),
    lt_min zero_lt_one (lt_min he (lt_min he₂ he₃)),?_⟩
  intro B μ H t ht a ha hp hBd hε u hu
  have Ht := H t ht
  have he₀ := Ht.scales.2.2.2.1
  have he₁ := hε.trans (min_le_left _ _)
  have hd₁ : B.d ≤ 1 := hBd.trans_le (hd.2.trans (min_le_left _ _))
  have hsmall : K*B.ε*|Real.log B.ε| ≤ 1 := by
    have h := hSmall he₀ (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    rw [Real.rpow_one,Real.rpow_zero,mul_one] at h
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) he₀.le)
      (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) (by positivity)).trans h
  have hR : 1 ≤ B.R := by linarith only [Ht.scales.2.2.2.2.2.1,Ht.scales.2.2.2.2.2.2.2.1]
  have hsize := hSize he₀
    (hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    Ht.scales.2.2.2.2.1 hd₁ hR
  have hG := hEnv H ht ha hp hd₁ he₁ hsmall
  have h := hBound Ht.toIsRateBackground.toIsStaticBackground hBd
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) hu ha.continuous hG
  have hc : 0 ≤ B.c := by unfold FilamentData.c; positivity
  have hcontP : ContinuousOn (secondPhase B.ε) (Icc 1 B.R) := by
    have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
      continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
    change ContinuousOn (fun r ↦ B.c*(r⁻¹^2+B.ε^(1/8:ℝ)/r+B.ε^(9/8:ℝ))) (Icc 1 B.R)
    simpa only [div_eq_mul_inv,Pi.add_apply,Pi.pow_apply] using
      (((hi.pow 2).add (hi.const_mul (B.ε^(1/8:ℝ)))).add continuousOn_const).const_mul B.c
  have hcontQ : ContinuousOn (secondAmplitude B.ε) (Icc 1 B.R) := by
    have hi : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 B.R) :=
      continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
    exact (hi.add continuousOn_const).const_mul B.c
  have hnonP (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ secondPhase B.ε r := by
    have hr₀ := zero_lt_one.trans_le hr.1
    unfold secondPhase
    positivity
  have hnonQ (r : ℝ) (hr : r ∈ Icc 1 B.R) : 0 ≤ secondAmplitude B.ε r := by
    have hr₀ := zero_lt_one.trans_le hr.1
    unfold secondAmplitude
    positivity
  rw [second_material_pairing_eq H ht ha hp hu.1.continuous]
  rw [((pairing_size_calculus hR hcontP hcontP hnonP hnonP).2.1 A hA).1,
    ((pairing_size_calculus hR hcontQ hcontQ hnonQ hnonQ).2.1 A hA).2] at h
  refine h.trans ?_
  change B.c*√|Real.log B.ε|+phaseSize B.R (secondPhase B.ε)+amplitudeSize B.R (secondAmplitude B.ε) ≤
    D*B.ε at hsize
  have hb := mul_le_mul_of_nonneg_left hsize (show 0 ≤ M*A*√(B.coeffSq a)*
    √(B.transverseEnergy t w u+B.farForm t u) by positivity)
  nlinarith only [hb]

end GPFilament.LiftRate

end
