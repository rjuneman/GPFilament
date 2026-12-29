/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateWeightedDerivative
public import GPFilament.Linear.LiftRateDriftEnvelope
import GPFilament.Linear.LiftEnergyTangentBounds
import GPFilament.Linear.SymplecticDerivBounds
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftRateSupport

/-! # Smooth chart representatives for the zeroth and first coefficient derivatives -/

@[expose] public noncomputable section

open Set Metric Function
open scoped ContDiff

namespace GPFilament.LiftRate

open LiftStatic LiftSize Moving

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The area-weighted derivative of the commutator for a fixed coefficient. -/
def chartRateSource (B : FilamentData) (t : ℝ) (a : ℝ → ℝ²) (p : Q) : ℂ :=
  (B.area t p.1 p.2 : ℂ)*movingDeriv B.T B.Y B.θ (jacobiComm B a) (B.point t p.1 p.2) t

theorem chartRateSource_smooth {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) :
    ContDiff ℝ ∞ (chartRateSource B t a) := by
  have Ht := H t ht
  have Hs := Ht.toIsRateBackground.toIsStaticBackground
  have hT := Ht.toIsMovingTube.positive.2.1
  have hd := (slab_smooth_slice hT (movingDeriv_sobolev hT Ht.data (jacobiComm_slab H ht ha hp)) ht).1
  have harea : ContDiff ℝ ∞ (fun p : Q ↦ B.area t p.1 p.2) :=
    SymplecticDeriv.area_smooth_slice Ht.toIsMovingTube ht
  exact (Complex.ofRealCLM.contDiff.comp harea).mul (hd.comp (Regional.point_smooth Hs))

theorem chartRateSource_zero {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    {a : ℝ → ℝ²} (ha : ContDiff ℝ ∞ a) (hp : Periodic a B.L) {p : Q}
    (h₀ : B.R ≤ ‖p.2‖) (h₁ : ‖p.2‖ < Regional.radius B) : chartRateSource B t a p = 0 := by
  have Ht := H t ht
  have hd : B.R/2 < B.dist t (B.point t p.1 p.2) := by
    rw [Regional.dist_point Ht.toIsRateBackground.toIsStaticBackground _ h₁]
    linarith only [h₀,LiftGeometry.radius_pos Ht.toIsMovingTube]
  have h := movingDeriv_zero_of_dist Ht.toIsMovingTube ht (r := B.R/2)
    (fun r hr z hz ↦ jacobiComm_zero_of_dist H hr ha hp hz) hd
  unfold chartRateSource
  rw [h,mul_zero]

/-- A sine and cosine at the fundamental frequency recover the first coefficient derivative. -/
def coeffFrequency (B : FilamentData) : ℝ := 2*Real.pi/B.L

def axialSin (B : FilamentData) (i : Fin 2) (s : ℝ) : ℝ² := Real.sin (coeffFrequency B*s) • e i

def axialCos (B : FilamentData) (i : Fin 2) (s : ℝ) : ℝ² := Real.cos (coeffFrequency B*s) • e i

theorem axialSin_smooth (B : FilamentData) (i : Fin 2) : ContDiff ℝ ∞ (axialSin B i) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const

theorem axialCos_smooth (B : FilamentData) (i : Fin 2) : ContDiff ℝ ∞ (axialCos B i) :=
  (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const

theorem axialSin_periodic {B : FilamentData} (hL : B.L ≠ 0) (i : Fin 2) : Periodic (axialSin B i) B.L := by
  intro s
  unfold axialSin
  rw [mul_add,show coeffFrequency B*B.L = 2*Real.pi by unfold coeffFrequency; field_simp [hL],Real.sin_add_two_pi]

theorem axialCos_periodic {B : FilamentData} (hL : B.L ≠ 0) (i : Fin 2) : Periodic (axialCos B i) B.L := by
  intro s
  unfold axialCos
  rw [mul_add,show coeffFrequency B*B.L = 2*Real.pi by unfold coeffFrequency; field_simp [hL],Real.cos_add_two_pi]

/-- The smooth extension of the sum of the two first-coefficient rates. -/
def chartFirstRate (B : FilamentData) (t : ℝ) (i : Fin 2) (p : Q) : ℂ :=
  let freq := coeffFrequency B
  ((Real.cos (freq*p.1) : ℂ)*chartRateSource B t (axialSin B i) p-
    (Real.sin (freq*p.1) : ℂ)*chartRateSource B t (axialCos B i) p)/((B.ε*freq:ℝ):ℂ)

theorem chartFirstRate_smooth {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T) (i : Fin 2) :
    ContDiff ℝ ∞ (chartFirstRate B t i) := by
  have hL := (H t ht).scales.1.ne'
  have hs := chartRateSource_smooth H ht (axialSin_smooth B i) (axialSin_periodic hL i)
  have hc := chartRateSource_smooth H ht (axialCos_smooth B i) (axialCos_periodic hL i)
  let freq := coeffFrequency B
  have hv : ContDiff ℝ ∞ (fun p : Q ↦ (Real.cos (freq*p.1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (contDiff_const.mul contDiff_fst))
  have hu : ContDiff ℝ ∞ (fun p : Q ↦ (Real.sin (freq*p.1) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst))
  exact ((hv.mul hs).sub (hu.mul hc)).div_const ((B.ε*freq:ℝ):ℂ)

theorem chartFirstRate_zero {w K P B μ}
    (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t) {t : ℝ} (ht : t ∈ Icc 0 B.T)
    (i : Fin 2) {p : Q} (h₀ : B.R ≤ ‖p.2‖) (h₁ : ‖p.2‖ < Regional.radius B) : chartFirstRate B t i p = 0 := by
  have hL := (H t ht).scales.1.ne'
  unfold chartFirstRate
  dsimp only
  rw [chartRateSource_zero H ht (axialSin_smooth B i) (axialSin_periodic hL i) h₀ h₁,
    chartRateSource_zero H ht (axialCos_smooth B i) (axialCos_periodic hL i) h₀ h₁,mul_zero,mul_zero,sub_zero,zero_div]

theorem chartRateSource_const_eq {w K P B μ}
    (hw : IsVortexProfile w) (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) (i : Fin 2)
    (hD : ∀ i j, DifferentiableWithinAt ℝ (commutatorPaths B i (s,y) j) (Icc 0 B.T) t) :
    chartRateSource B t (fun _ ↦ e i) (s,y) = chartWeightedRate B t (s,y) (commutatorPaths B i (s,y) 0) := by
  have h := weighted_commutator_rate_split hw H ht hm (a := fun _ ↦ e i) contDiff_const (fun _ ↦ rfl) s hy hD
  change chartRateSource B t (fun _ ↦ e i) (s,y) = _ at h
  fin_cases i <;> simpa [EuclideanSpace.single,Fin.sum_univ_two] using h

theorem axialSin_deriv (B : FilamentData) (i : Fin 2) (s : ℝ) :
    deriv (axialSin B i) s = (coeffFrequency B*Real.cos (coeffFrequency B*s)) • e i := by
  have h := (Real.hasDerivAt_sin (coeffFrequency B*s)).comp s ((hasDerivAt_id s).const_mul (coeffFrequency B))
  have he : HasDerivAt (fun r ↦ Real.sin (coeffFrequency B*r)) (coeffFrequency B*Real.cos (coeffFrequency B*s)) s := by
    change HasDerivAt (fun r ↦ Real.sin (coeffFrequency B*r)) (Real.cos (coeffFrequency B*s)*(coeffFrequency B*1)) s at h
    simpa only [one_mul,mul_comm (coeffFrequency B)] using h
  exact (he.smul_const (e i)).deriv

theorem axialCos_deriv (B : FilamentData) (i : Fin 2) (s : ℝ) :
    deriv (axialCos B i) s = (-coeffFrequency B*Real.sin (coeffFrequency B*s)) • e i := by
  have h := (Real.hasDerivAt_cos (coeffFrequency B*s)).comp s ((hasDerivAt_id s).const_mul (coeffFrequency B))
  have he : HasDerivAt (fun r ↦ Real.cos (coeffFrequency B*r)) (-coeffFrequency B*Real.sin (coeffFrequency B*s)) s := by
    change HasDerivAt (fun r ↦ Real.cos (coeffFrequency B*r)) (-Real.sin (coeffFrequency B*s)*(coeffFrequency B*1)) s at h
    simpa only [one_mul,neg_mul,mul_comm (coeffFrequency B)] using h
  exact (he.smul_const (e i)).deriv

set_option maxHeartbeats 850000 in
theorem chartFirstRate_eq {w K P B μ}
    (hw : IsVortexProfile w) (H : ∀ t ∈ Icc 0 B.T, IsLiftBackground w K P B μ t)
    {t : ℝ} (ht : t ∈ Icc 0 B.T) (hm : B.ε^(3/4:ℝ) ≤ 1/2)
    (s : ℝ) {y : ℝ²} (hy : y ∈ ball 0 B.R) (i : Fin 2)
    (hD : ∀ i j, DifferentiableWithinAt ℝ (commutatorPaths B i (s,y) j) (Icc 0 B.T) t) :
    chartFirstRate B t i (s,y) = chartWeightedRate B t (s,y) (commutatorPaths B i (s,y) 1)+
      chartWeightedRate B t (s,y) (commutatorPaths B i (s,y) 2) := by
  let freq := coeffFrequency B
  let u := Real.sin (freq*s)
  let v := Real.cos (freq*s)
  let Z (i : Fin 2) (j : Fin 4) := chartWeightedRate B t (s,y) (commutatorPaths B i (s,y) j)
  have Ht := H t ht
  have hL := Ht.scales.1
  have he := Ht.scales.2.2.2.1
  have hfreq : 0 < freq := div_pos (by positivity [Real.pi_pos]) hL
  have hs := weighted_commutator_rate_split hw H ht hm (axialSin_smooth B i) (axialSin_periodic hL.ne' i) s hy hD
  have hc := weighted_commutator_rate_split hw H ht hm (axialCos_smooth B i) (axialCos_periodic hL.ne' i) s hy hD
  let bs (r : ℝ) := B.ε • deriv (axialSin B i) r
  let bc (r : ℝ) := B.ε • deriv (axialCos B i) r
  have hbs : bs s = (B.ε*freq*v) • e i := by unfold bs; rw [axialSin_deriv,smul_smul,mul_assoc]
  have hbc : bc s = (-(B.ε*freq*u)) • e i := by unfold bc; rw [axialCos_deriv,smul_smul]; congr 1; unfold freq u; ring
  have hbs' : deriv bs s = -(B.ε*freq^2*u) • e i := by
    have h : bs = fun r ↦ (B.ε*freq*Real.cos (freq*r)) • e i := by
      funext r
      unfold bs
      rw [axialSin_deriv,smul_smul,mul_assoc]
    rw [h]
    have he := (Real.hasDerivAt_cos (freq*s)).comp s ((hasDerivAt_id s).const_mul freq)
    have H := ((he.const_mul (B.ε*freq)).smul_const (e i)).deriv
    change deriv (fun r ↦ (B.ε*freq*Real.cos (freq*r)) • e i) s = (B.ε*freq*(-u*(freq*1))) • e i at H
    rw [H]
    congr 1
    ring
  have hbc' : deriv bc s = -(B.ε*freq^2*v) • e i := by
    have h : bc = fun r ↦ (-(B.ε*freq)*Real.sin (freq*r)) • e i := by
      funext r
      unfold bc
      rw [axialCos_deriv,smul_smul]
      congr 1
      unfold freq
      ring
    rw [h]
    have he := (Real.hasDerivAt_sin (freq*s)).comp s ((hasDerivAt_id s).const_mul freq)
    have H := ((he.const_mul (-(B.ε*freq))).smul_const (e i)).deriv
    change deriv (fun r ↦ (-(B.ε*freq)*Real.sin (freq*r)) • e i) s = (-(B.ε*freq)*(v*(freq*1))) • e i at H
    rw [H]
    congr 1
    ring
  have hS : chartRateSource B t (axialSin B i) (s,y) =
      (u:ℂ)*Z i 0+(B.ε*freq*v:ℝ)*(Z i 1+Z i 2)+(B.ε*freq^2*u:ℝ)*Z i 3 := by
    change chartRateSource B t (axialSin B i) (s,y) = ∑ j : Fin 2,
      ((axialSin B i s j:ℂ)*Z j 0+(bs s j:ℂ)*(Z j 1+Z j 2)-(deriv bs s j:ℂ)*Z j 3) at hs
    rw [hbs,hbs'] at hs
    fin_cases i <;> simpa [axialSin,freq,u,v,EuclideanSpace.single,Fin.sum_univ_two,sub_neg_eq_add] using hs
  have hC : chartRateSource B t (axialCos B i) (s,y) =
      (v:ℂ)*Z i 0-(B.ε*freq*u:ℝ)*(Z i 1+Z i 2)+(B.ε*freq^2*v:ℝ)*Z i 3 := by
    change chartRateSource B t (axialCos B i) (s,y) = ∑ j : Fin 2,
      ((axialCos B i s j:ℂ)*Z j 0+(bc s j:ℂ)*(Z j 1+Z j 2)-(deriv bc s j:ℂ)*Z j 3) at hc
    rw [hbc,hbc'] at hc
    fin_cases i <;> simpa [axialCos,freq,u,v,EuclideanSpace.single,Fin.sum_univ_two,sub_neg_eq_add,sub_eq_add_neg] using hc
  change ((v:ℂ)*chartRateSource B t (axialSin B i) (s,y)-(u:ℂ)*chartRateSource B t (axialCos B i) (s,y))/((B.ε*freq:ℝ):ℂ) = Z i 1+Z i 2
  rw [hS,hC]
  have hfreq' : ((B.ε*freq:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos he hfreq).ne'
  have htrig : (u:ℂ)^2+(v:ℂ)^2 = 1 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add]
    exact congrArg Complex.ofReal (Real.sin_sq_add_cos_sq (freq*s))
  field_simp [hfreq']
  push_cast
  linear_combination ((B.ε:ℂ)*(freq:ℂ)*(Z i 1+Z i 2))*htrig

end GPFilament.LiftRate

end
