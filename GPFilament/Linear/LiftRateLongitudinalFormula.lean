/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.LiftRateTransverseSplit
import GPFilament.Linear.LiftStaticLongDifference
import GPFilament.Linear.LiftStaticFlux
import GPFilament.Linear.LiftStaticTangentSquare
public import GPFilament.Linear.LiftStaticGeometryBounds
import GPFilament.Linear.LiftTube
import GPFilament.Linear.LiftEnergyTangentBounds

/-! # The axial coefficient derivatives in the longitudinal operator -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace GPFilament.LiftRate

open LiftStatic LiftSize

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => ℝ × ℝ²
local notation "e" => fun i : Fin 2 ↦ (EuclideanSpace.single i (1 : ℝ) : ℝ²)

/-- The signed longitudinal term removed when passing to the transverse source. -/
def chartLongitudinal (B : FilamentData) (t : ℝ) (f : Q → ℂ) (p : Q) : ℂ :=
  let T := tangentDirection B t
  let V := (B.V · t) ∘ uncurry (B.point t)
  along T (along T f) p+(B.cut ‖p.2‖ : ℂ)*longitudinalCorrection T V f p

theorem chartLongitudinal_congr {B : FilamentData} {t : ℝ} {f g : Q → ℂ} {p : Q}
    (h : f =ᶠ[𝓝 p] g) : chartLongitudinal B t f p = chartLongitudinal B t g p := by
  let V := (B.V · t) ∘ uncurry (B.point t)
  let T := tangentDirection B t
  have he : (fun q ↦ f q/V q) =ᶠ[𝓝 p] fun q ↦ g q/V q := h.div EventuallyEq.rfl
  have h₀ : along (tangentDirection B t) f =ᶠ[𝓝 p] along (tangentDirection B t) g := by
    filter_upwards [h.eventuallyEq_nhds] with x hx
    exact along_congr_nhds hx
  change along T (along T f) p+_ = along T (along T g) p+_
  rw [along_congr_nhds h₀]
  unfold longitudinalCorrection
  change _+(B.cut ‖p.2‖:ℂ)*(_*(f p/V p)-_*along T (fun q ↦ f q/V q) p) =
    _+(B.cut ‖p.2‖:ℂ)*(_*(g p/V p)-_*along T (fun q ↦ g q/V q) p)
  rw [h.eq_of_nhds,along_congr_nhds he]

theorem chartLongitudinal_add {B : FilamentData} {t : ℝ} {f g : Q → ℂ} {p : Q}
    (hT : ContDiffAt ℝ ∞ (tangentDirection B t) p) (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g p)
    (hV : DifferentiableAt ℝ ((B.V · t) ∘ uncurry (B.point t)) p)
    (hn : B.cut ‖p.2‖ ≠ 0 → B.V (B.point t p.1 p.2) t ≠ 0) :
    chartLongitudinal B t (fun q ↦ f q+g q) p = chartLongitudinal B t f p+chartLongitudinal B t g p := by
  let T := tangentDirection B t
  let V := (B.V · t) ∘ uncurry (B.point t)
  have hAdd : along T (fun q ↦ f q+g q) =ᶠ[𝓝 p] fun q ↦ along T f q+along T g q := by
    filter_upwards [(hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num),
      (hg.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by norm_num)] with q hfq hgq
    unfold along
    rw [fderiv_fun_add (hfq.differentiableAt (by simp)) (hgq.differentiableAt (by simp))]
    rfl
  have h₂ : along T (along T (fun q ↦ f q+g q)) p = along T (along T f) p+along T (along T g) p := by
    rw [along_congr_nhds hAdd]
    have h := fderiv_fun_add ((along_smooth hT hf).differentiableAt (by simp))
      ((along_smooth hT hg).differentiableAt (by simp))
    exact congrArg (fun A : Q →L[ℝ] ℂ ↦ A (T p)) h
  unfold chartLongitudinal
  change along T (along T (fun q ↦ f q+g q)) p + _ = _
  rw [h₂]
  by_cases hc : B.cut ‖p.2‖ = 0
  · simp [hc,T]
  let h (q : Q) := f q/V q
  let k (q : Q) := g q/V q
  have hn' : V p ≠ 0 := hn hc
  have hi := (((hasFDerivAt_inv hn').restrictScalars ℝ).comp p hV.hasFDerivAt).differentiableAt
  have hh : DifferentiableAt ℝ h p := by unfold h; simp only [div_eq_mul_inv]; exact (hf.differentiableAt (by simp)).mul hi
  have hk : DifferentiableAt ℝ k p := by unfold k; simp only [div_eq_mul_inv]; exact (hg.differentiableAt (by simp)).mul hi
  have hE : (fun q ↦ (f q+g q)/V q) = fun q ↦ h q+k q := funext fun _ ↦ add_div ..
  unfold longitudinalCorrection
  dsimp only
  change _ + (B.cut ‖p.2‖:ℂ)*(_*((f p+g p)/V p)-_*along T (fun q ↦ (f q+g q)/V q) p) = _
  rw [congrFun hE p,hE]
  have hD : along T (fun q ↦ h q+k q) p = along T h p+along T k p := by
    unfold along
    rw [fderiv_fun_add hh hk]
    rfl
  rw [hD]
  change _ = (along T (along T f) p+(B.cut ‖p.2‖:ℂ)*(_*h p-_*along T h p))+
    (along T (along T g) p+(B.cut ‖p.2‖:ℂ)*(_*k p-_*along T k p))
  ring

theorem tangent_axial_coeff {B : FilamentData} {t : ℝ} {p : Q} {a : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a p.1) :
    along (tangentDirection B t) (fun q ↦ a q.1) p = inverseMetric B t p*deriv a p.1 := by
  have h := (ha.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ ℝ²).hasFDerivAt).fderiv
  unfold along
  change fderiv ℝ (a ∘ Prod.fst) p (tangentDirection B t p) = _
  rw [h,ContinuousLinearMap.comp_apply]
  have hfst : (ContinuousLinearMap.fst ℝ ℝ ℝ²) (tangentDirection B t p) = inverseMetric B t p := by
    simp [tangentDirection,inverseMetric,horizontal,Prod.smul_def]
  rw [hfst]
  change fderiv ℝ a p.1 (inverseMetric B t p) = _
  have h := (fderiv ℝ a p.1).map_smul (inverseMetric B t p) (1:ℝ)
  simpa only [smul_eq_mul,mul_one,← fderiv_apply_one_eq_deriv] using h

/-- The first and second axial derivatives in the longitudinal term applied to a product. -/
theorem chartLongitudinal_coeff {w K B t} (H : IsStaticBackground w K B t)
    {f : Q → ℂ} {a : ℝ → ℝ} {p : Q} (hp : ‖p.2‖ < Regional.radius B)
    (hf : ContDiffAt ℝ ∞ f p) (ha : ContDiff ℝ ∞ a)
    (hn : B.cut ‖p.2‖ ≠ 0 → B.V (B.point t p.1 p.2) t ≠ 0) :
    let T := tangentDirection B t
    let V := (B.V · t) ∘ uncurry (B.point t)
    let g := inverseMetric B t
    let b := B.cut ‖p.2‖
    chartLongitudinal B t (fun q ↦ a q.1 • f q) p = a p.1 • chartLongitudinal B t f p+
      (2*g p*deriv a p.1) • (along T f p-Complex.I*(b:ℂ)*((along T V p/V p).im:ℂ)*f p)+
      (along T g p*deriv a p.1+g p^2*deriv (deriv a) p.1) • f p := by
  intro T V g b
  let a₀ (q : Q) := a q.1
  let a₁ (q : Q) := deriv a q.1
  have hT : ContDiffAt ℝ ∞ T p :=
    (smoothTangentDirection_smooth H).contDiffAt.congr_of_eventuallyEq (tangentDirection_eq_nhds H hp).symm
  have hV : DifferentiableAt ℝ V p :=
    ((Regional.slice_smooth H).comp (Regional.point_smooth H)).differentiable (by simp) p
  have h₀ : ContDiffAt ℝ ∞ a₀ p := (ha.comp contDiff_fst).contDiffAt
  have ha₁ : ContDiff ℝ ∞ (deriv a) := ha.deriv' (n := ∞)
  have h₁ : DifferentiableAt ℝ a₁ p := (ha₁.comp contDiff_fst).differentiable (by simp) p
  have hg : DifferentiableAt ℝ g p := ((contDiff_const.mul (tubeMetric_smooth H)).contDiffAt.inv
    (mul_ne_zero H.tube.framed.pos.ne' (tubeMetric_pos H hp.le).ne')).differentiableAt (by simp)
  have hA : along T a₀ = fun q ↦ g q*a₁ q := funext fun q ↦ tangent_axial_coeff (ha.differentiable (by simp) q.1)
  have hAA : along T (along T a₀) p = along T g p*deriv a p.1+g p^2*deriv (deriv a) p.1 := by
    rw [hA,along_real_mul hg h₁]
    have he : along T a₁ p = g p*deriv (deriv a) p.1 := tangent_axial_coeff (ha₁.differentiable (by simp) p.1)
    rw [he]
    unfold a₁
    ring
  have hQ : let U := (B.cut ‖p.2‖ : ℂ)
      U*longitudinalCorrection T V (fun q ↦ a₀ q • f q) p =
        a p.1 • (U*longitudinalCorrection T V f p)-
          U*(2*Complex.I*((along T V p/V p).im:ℂ)*((along T a₀ p:ℝ):ℂ))*f p := by
    intro U
    by_cases h : B.cut ‖p.2‖ = 0
    · change (B.cut ‖p.2‖:ℂ)*_ = _
      simp [U,h]
    rw [longitudinalCorrection_coeff hV (hf.differentiableAt (by simp)) (h₀.differentiableAt (by simp)) (hn h)]
    simp only [Complex.real_smul]
    unfold a₀
    ring
  change along T (along T (fun q ↦ a₀ q • f q)) p+(B.cut ‖p.2‖:ℂ)*
    longitudinalCorrection T V (fun q ↦ a₀ q • f q) p = _
  rw [along_square_smul hT h₀ hf,hQ,hAA,congrFun hA p]
  unfold chartLongitudinal
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_ofNat]
  dsimp only [T,V,a₀,a₁,b]
  ring

end GPFilament.LiftRate

end
