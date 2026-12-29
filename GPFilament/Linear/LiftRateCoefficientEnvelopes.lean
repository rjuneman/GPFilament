/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateFirstPointwise
public import GPFilament.Linear.LiftRateFirstMixed
import GPFilament.Linear.LiftRateRemainderTangential
import GPFilament.Linear.LiftStaticLiftBounds
import GPFilament.Linear.LiftTube

/-! # The mixed bounds for the undifferentiated and first differentiated coefficients -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped Topology
open scoped ContDiff InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

def coefficientSource (u : Fin 2 → Q → ℂ) (b : ℝ → ℝ²) (s : ℝ) (y : ℝ²) : ℂ :=
  ∑ i : Fin 2, (b s i : ℂ)*u i (s,y)

theorem coefficientSource_continuous {u : Fin 2 → Q → ℂ} {b : ℝ → ℝ²}
    (hu : ∀ i, Continuous (u i)) (hb : Continuous b) : Continuous (uncurry (coefficientSource u b)) := by
  have hg (j : Fin 2) : Continuous (fun p : Q ↦ ((b p.1 j : ℝ):ℂ)*u j p) :=
    (Complex.continuous_ofReal.comp ((EuclideanSpace.proj j).continuous.comp (hb.comp continuous_fst))).mul (hu j)
  have h : uncurry (coefficientSource u b) = fun p ↦ ((b p.1 0 : ℝ):ℂ)*u 0 p+((b p.1 1 : ℝ):ℂ)*u 1 p := by
    funext p
    rcases p with ⟨s,y⟩
    unfold coefficientSource uncurry
    dsimp only
    rw [Fin.sum_univ_two]
  rw [h]
  exact (hg 0).add (hg 1)

theorem coefficientSource_norm_le {u : Fin 2 → Q → ℂ} {s : ℝ} {y : ℝ²} {b : ℝ → ℝ²} {D : ℝ}
    (_hD : 0 ≤ D) (h : ∀ i, ‖u i (s,y)‖ ≤ D) : ‖coefficientSource u b s y‖ ≤ 2*D*‖b s‖ := by
  have hh (i : Fin 2) : ‖(b s i:ℂ)*u i (s,y)‖ ≤ ‖b s‖*D := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (h i) (norm_nonneg _) (norm_nonneg _)
  unfold coefficientSource
  rw [Fin.sum_univ_two]
  exact ((norm_add_le ..).trans (add_le_add (hh 0) (hh 1))).trans_eq (by ring)

theorem coefficientSource_inner_le {u : Fin 2 → Q → ℂ} {s : ℝ} {y : ℝ²} {b : ℝ → ℝ²} {D : ℝ} (z : ℂ)
    (_hD : 0 ≤ D) (h : ∀ i, |⟪z,u i (s,y)⟫_ℝ| ≤ D) : |⟪z,coefficientSource u b s y⟫_ℝ| ≤ 2*D*‖b s‖ := by
  have hh (i : Fin 2) : |⟪z,(b s i:ℂ)*u i (s,y)⟫_ℝ| ≤ ‖b s‖*D := by
    rw [← Complex.real_smul,real_inner_smul_right,abs_mul]
    exact mul_le_mul (EuclideanSpace.abs_apply_le_norm _ _) (h i) (abs_nonneg _) (norm_nonneg _)
  unfold coefficientSource
  rw [Fin.sum_univ_two,inner_add_right]
  exact ((abs_add_le ..).trans (add_le_add (hh 0) (hh 1))).trans_eq (by ring)

theorem continuous_le_closedBall {F G : ℝ² → ℝ} {R : ℝ} (hR : 0 < R)
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ y ∈ ball (0:ℝ²) R, F y ≤ G y) : ∀ y ∈ closedBall (0:ℝ²) R, F y ≤ G y := by
  intro y hy
  have hc : y ∈ closure (ball (0:ℝ²) R) := by rwa [closure_ball _ hR.ne']
  exact ContinuousWithinAt.closure_le hc hF.continuousWithinAt hG.continuousWithinAt h

/-- The basis source, using the globally smooth chart representative. -/
def rateBasisSource (B : FilamentData) (t : ℝ) (a : ℝ → ℝ²) (s : ℝ) (y : ℝ²) : ℂ :=
  coefficientSource (fun i ↦ chartRateSource B t (fun _ ↦ e i)) a s y

/-- The first coefficient derivative, using the globally smooth chart representative. -/
def rateFirstSource (B : FilamentData) (t : ℝ) (b : ℝ → ℝ²) (s : ℝ) (y : ℝ²) : ℂ :=
  coefficientSource (chartFirstRate B t) b s y

set_option maxHeartbeats 850000 in
theorem first_rate_source_envelope {w : ℝ → ℝ} (hw : IsVortexProfile w) (K : ℝ) (P : ℕ)
    (d : ℝ) (hd : d ∈ Ioc 0 (1/4)) :
    ∃ C ≥ 0, ∀ {B μ} (_H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ},
      t ∈ Icc 0 B.T → B.d = d → B.ε ≤ 1 → B.c ≤ B.ε → 1 ≤ |Real.log B.ε| →
      K*B.ε*|Real.log B.ε| ≤ 1 → B.ε^(3/4:ℝ) ≤ 1/2 → B.ε^(1/8:ℝ)*|Real.log B.ε| ≤ 1 →
      ∀ {b : ℝ → ℝ²}, Continuous b →
        HasSourceEnvelope B t (rateFirstSource B t b) b (C*(B.ε*|Real.log B.ε|))
          (fun r ↦ C*rateFirstPhase B.ε r) (fun r ↦ C*rateFirstAmplitude B.ε r) := by
  obtain ⟨A,hA,hAB⟩ := first_rate_pointwise hw K P d hd
  let C := 8*A
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B μ H t ht hBd he hc hl hs hm hpow b hb
  let R := B.R
  let ε := B.ε
  let ℓ := |Real.log B.ε|
  let U := chartFirstRate B t
  let G := rateFirstSource B t b
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have hε := Ht.scales.2.2.2.1
  have hR := LiftGeometry.radius_pos Ht.toIsMovingTube
  have hd' := hBd.trans_le (hd.2.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hC : 0 ≤ C := by unfold C; positivity
  have hℓ : 0 ≤ ℓ := abs_nonneg _
  have hrad : ContinuousOn (fun r : ℝ ↦ r⁻¹) (Icc 1 R) := continuousOn_id.inv₀ (fun _ hr ↦ (zero_lt_one.trans_le hr.1).ne')
  have hphase : ContinuousOn (fun r ↦ C*rateFirstPhase ε r) (Icc 1 R) :=
    ((hrad.const_mul ε).add ((hrad.pow 2).const_mul (ε*ℓ))).const_mul C
  have hamp : ContinuousOn (fun r ↦ C*rateFirstAmplitude ε r) (Icc 1 R) := (hrad.const_mul (ε*ℓ)).const_mul C
  have hG : Continuous (uncurry G) := coefficientSource_continuous (fun i ↦ (chartFirstRate_smooth H ht i).continuous) hb
  have hwide (s : ℝ) (y : ℝ²) (hy : y ∈ ball 0 R) : ‖G s y‖ ≤ 4*A*(ε*ℓ)/(1+‖y‖)*‖b s‖ := by
    have hb (i : Fin 2) : ‖U i (s,y)‖ ≤ 2*A*(ε*ℓ)/(1+‖y‖) := by
      obtain ⟨h₁,h₂,heq,_⟩ := hAB H ht hBd he hc hl hs hm hpow s y hy i
      change ‖chartFirstRate B t i (s,y)‖ ≤ _
      rw [heq]
      refine ((norm_add_le ..).trans (add_le_add h₁ h₂)).trans ?_
      have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε.le hl) hA) (by positivity : 0 ≤ 1+‖y‖)
      exact (add_le_add hh le_rfl).trans_eq (by simp only [div_eq_mul_inv]; ring)
    exact (coefficientSource_norm_le (by positivity) hb).trans_eq (by simp only [div_eq_mul_inv]; ring)
  have hcore (s : ℝ) (y : ℝ²) (hy : ‖y‖ ≤ 2*B.r₁) : ‖G s y‖ ≤ C*(ε*ℓ)*‖b s‖ := by
    have hy' : y ∈ ball 0 R := mem_ball_zero_iff.mpr (by unfold R; linarith [Ht.scales.2.2.2.2.2.2.2.1])
    have h := div_le_self (by positivity : 0 ≤ 4*A*(ε*ℓ)) (by linarith [norm_nonneg y] : 1 ≤ 1+‖y‖)
    refine (hwide s y hy').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)) |>.trans ?_
    unfold C
    nlinarith only [show 0 ≤ A*(ε*ℓ)*‖b s‖ by positivity]
  refine ⟨by positivity,hG.continuousOn,hphase,hamp,?_,hcore,?_⟩
  · intro r hr
    have hr₀ := inv_nonneg.mpr (zero_le_one.trans hr.1)
    unfold rateFirstPhase rateFirstAmplitude
    constructor <;> positivity
  · intro s y hy hyR
    have hr₀ : 0 < 2*B.r₁ := by linarith [Ht.scales.2.2.2.2.2.1]
    have hAt (z : ℝ²) (hz : z ∈ ball 0 R) (hz₀ : 2*B.r₁ ≤ ‖z‖) :
        |⟪Complex.I*B.V (B.point t s z) t,G s z⟫_ℝ| ≤ C*rateFirstPhase ε ‖z‖*‖b s‖ ∧
          |⟪B.V (B.point t s z) t,G s z⟫_ℝ| ≤ C*rateFirstAmplitude ε ‖z‖*‖b s‖ := by
      let V := B.V (B.point t s z) t
      have hV := (remainder_outer_V hw Ht hd' hm s (by linarith [Ht.scales.2.2.2.2.2.1]) hz).2
      have hIV : ‖Complex.I*V‖ ≤ 2 := by rw [norm_mul,Complex.norm_I,one_mul]; exact hV
      have hr : 0 < ‖z‖ := hr₀.trans_le hz₀
      constructor
      · have hb (i : Fin 2) : |⟪Complex.I*V,U i (s,z)⟫_ℝ| ≤ 2*A*rateFirstPhase ε ‖z‖ := by
          obtain ⟨h₁,_,heq,hp⟩ := hAB H ht hBd he hc hl hs hm hpow s z hz i
          change |⟪Complex.I*V,chartFirstRate B t i (s,z)⟫_ℝ| ≤ _
          rw [heq,inner_add_right]
          refine ((abs_add_le ..).trans (add_le_add ((abs_real_inner_le_norm ..).trans
            (mul_le_mul hIV h₁ (norm_nonneg _) (by norm_num))) (hp (by linarith [Ht.scales.2.2.2.2.2.1])))).trans ?_
          have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ A*ε) hr (by linarith : ‖z‖ ≤ 1+‖z‖)
          refine (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl).trans ?_
          unfold rateFirstPhase
          simp only [div_eq_mul_inv,inv_pow]
          nlinarith only [show 0 ≤ A*(ε*ℓ)*(‖z‖^2)⁻¹ by positivity]
        exact (coefficientSource_inner_le _ (by unfold rateFirstPhase; positivity) hb).trans (by
          unfold C rateFirstPhase
          nlinarith only [show 0 ≤ A*(ε*‖z‖⁻¹+ε*ℓ*‖z‖⁻¹^2)*‖b s‖ by positivity])
      · rw [rateFirstAmplitude]
        refine (abs_real_inner_le_norm ..).trans ((mul_le_mul hV (hwide s z hz) (norm_nonneg _) (by norm_num)).trans ?_)
        have h := inv_anti₀ hr (show ‖z‖ ≤ 1+‖z‖ by linarith)
        unfold C
        simp only [div_eq_mul_inv]
        have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 8*A*(ε*ℓ)*‖b s‖)
        convert hh using 1 <;> ring
    by_cases hlt : ‖y‖ < R
    · exact hAt y (mem_ball_zero_iff.mpr hlt) hy
    have hy' : ‖y‖ < Regional.radius B := by rw [Regional.radius,LiftGeometry.radius_eq]; linarith
    have hb' (i : Fin 2) : chartFirstRate B t i (s,y) = 0 := chartFirstRate_zero H ht i (le_of_not_gt hlt) hy'
    have hz : G s y = 0 := by
      unfold G rateFirstSource coefficientSource
      simp only [hb',mul_zero,Finset.sum_const_zero]
    change rateFirstSource B t b s y = 0 at hz
    rw [hz,inner_zero_right,inner_zero_right,abs_zero]
    have hr := hr₀.trans_le hy
    unfold rateFirstPhase rateFirstAmplitude
    constructor <;> positivity

end GPFilament.LiftRate

end
