/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Linear.GaugeFieldGeometry
public import GPFilament.Approximation.FarPhaseDirections
import GPFilament.Linear.TerminalOuterPhase
import GPFilament.Approximation.ModulationTime

/-! # The angular derivative of a nonzero complex field -/

@[expose] public noncomputable section

open Set Function Filter ContinuousLinearMap
open scoped ContDiff InnerProductSpace Topology

namespace GPFilament.GaugeField

open FarPhase

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Slab" T => Set.prod (univ : Set ℝ³) (Icc (0 : ℝ) T)

def angular (z w : ℂ) : ℝ := ⟪Complex.I*z,w⟫_ℝ / ‖z‖^2

theorem angular_im (z w : ℂ) : angular z w = (w * z⁻¹).im := by
  rw [angular,Complex.inner,Complex.inv_def,Complex.normSq_eq_norm_sq,
    ← mul_assoc,Complex.ofReal_inv,← div_eq_mul_inv,Complex.div_ofReal_im]
  congr 1
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add]
  ring

theorem angular_add (z a b : ℂ) : angular z (a+b) = angular z a + angular z b := by
  simp only [angular_im,add_mul,Complex.add_im]

theorem angular_exp (z : ℂ) (hz : z ≠ 0) (a b : ℝ) :
    angular z (z*(Complex.I*(a : ℂ)+(b : ℂ))) = a := by
  rw [angular_im,show z*(Complex.I*(a : ℂ)+(b : ℂ))*z⁻¹ =
    (Complex.I*(a : ℂ)+(b : ℂ))*(z*z⁻¹) by ring,mul_inv_cancel₀ hz,mul_one]
  simp [Complex.mul_im]

def rate (T : ℝ) (V : ℝ³ → ℝ → ℂ) (x : ℝ³) (t : ℝ) : ℝ :=
  angular (V x t) (derivWithin (V x) (Icc 0 T) t)

def materialPhase (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) : ℝ :=
  angular (V x t) (derivWithin (V x) (Icc 0 T) t + fderiv ℝ (V · t) x (Y x t))

theorem materialPhase_eq (T : ℝ) (V : ℝ³ → ℝ → ℂ) (Y : ℝ³ → ℝ → ℝ³) (x : ℝ³) (t : ℝ) :
    materialPhase T V Y x t = rate T V x t + phaseSlope (V · t) x (Y x t) := by
  unfold materialPhase rate phaseSlope
  exact angular_add .. 

theorem phaseMotion_eq {T : ℝ} {V : ℝ³ → ℝ → ℂ} {Y : ℝ³ → ℝ → ℝ³}
    {θ : ℝ³ → ℝ → ℝ} {x : ℝ³} {t : ℝ} (hV : V x t ≠ 0) :
    phaseMotion T V Y θ x t = materialPhase T V Y x t-θ x t := by
  change angular (V x t) (backgroundDefect T V Y θ x t) = _
  unfold backgroundDefect materialPhase
  simp only [angular_im,sub_mul,Complex.sub_im]
  congr 1
  have H := angular_exp (V x t) hV (θ x t) 0
  rw [angular_im,Complex.ofReal_zero,add_zero] at H
  convert H using 2
  ring

private def phaseDirection (T : ℝ) (V : ℝ³ → ℝ → ℂ) (u : ℝ³ × ℝ) (p : ℝ³ × ℝ) : ℝ :=
  angular (V p.1 p.2) (directionWithin (Slab T) u (uncurry V) p)

private theorem phaseDirection_hasFDeriv {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    (hV : ContDiffOn ℝ ∞ (uncurry V) (Slab T)) {p : ℝ³ × ℝ} (hp : p ∈ Slab T)
    (hn : V p.1 p.2 ≠ 0) (u : ℝ³ × ℝ) :
    HasFDerivWithinAt (phaseDirection T V u)
      (Complex.imCLM.comp ((V p.1 p.2)⁻¹ • fderivWithin ℝ (directionWithin (Slab T) u (uncurry V)) (Slab T) p -
        (directionWithin (Slab T) u (uncurry V) p * (V p.1 p.2)⁻¹^2) •
          fderivWithin ℝ (uncurry V) (Slab T) p)) (Slab T) p := by
  let S := Slab T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let W := directionWithin S u (uncurry V)
  let ev : ((ℝ³ × ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ u
  have hW : ContDiffOn ℝ ∞ W S :=
    ev.contDiff.comp_contDiffOn (hV.fderivWithin hS (by simp : (∞:ℕ∞ω)+1 ≤ ∞))
  have hD := ((hV p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hInv := ((hasDerivAt_inv hn).hasFDerivAt.restrictScalars ℝ).comp_hasFDerivWithinAt p hD
  have hMul := ((hW p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt.mul hInv
  have H := Complex.imCLM.hasFDerivAt.comp_hasFDerivWithinAt p hMul
  have hFn : phaseDirection T V u = fun q ↦ (W q * (V q.1 q.2)⁻¹).im :=
    funext fun _ ↦ angular_im _ _
  rw [hFn]
  convert H using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro v
    change (((V p.1 p.2)⁻¹ * fderivWithin ℝ W S p v) -
      (W p * (V p.1 p.2)⁻¹^2) * fderivWithin ℝ (uncurry V) S p v).im =
      Complex.im (_ + _)
    congr 1
    change _ = W p * ((fderivWithin ℝ (uncurry V) S p v) * (-((V p.1 p.2)^2)⁻¹)) +
      (V p.1 p.2)⁻¹ * fderivWithin ℝ W S p v
    rw [← inv_pow]
    ring

private theorem angular_commute {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    (hV : ContDiffOn ℝ ∞ (uncurry V) (Slab T)) {p : ℝ³ × ℝ} (hp : p ∈ Slab T)
    (hn : V p.1 p.2 ≠ 0) (u v : ℝ³ × ℝ) :
    directionWithin (Slab T) u (phaseDirection T V v) p =
      directionWithin (Slab T) v (phaseDirection T V u) p := by
  let S := Slab T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hc : p ∈ closure (interior S) := by
    change p ∈ closure (interior ((univ : Set ℝ³) ×ˢ Icc 0 T))
    rw [interior_prod_eq,closure_prod_eq,interior_univ,closure_univ,closure_interior_Icc hT.ne]
    exact hp
  have H := direction_commute hS hV hp hc u v
  change fderivWithin ℝ (directionWithin S v (uncurry V)) S p u =
    fderivWithin ℝ (directionWithin S u (uncurry V)) S p v at H
  unfold directionWithin
  rw [(phaseDirection_hasFDeriv hT hV hp hn v).fderivWithin (hS p hp),
    (phaseDirection_hasFDeriv hT hV hp hn u).fderivWithin (hS p hp)]
  change Complex.im ((V p.1 p.2)⁻¹ * fderivWithin ℝ (directionWithin S v (uncurry V)) S p u -
      directionWithin S v (uncurry V) p * (V p.1 p.2)⁻¹^2 * directionWithin S u (uncurry V) p) =
    Complex.im ((V p.1 p.2)⁻¹ * fderivWithin ℝ (directionWithin S u (uncurry V)) S p v -
      directionWithin S u (uncurry V) p * (V p.1 p.2)⁻¹^2 * directionWithin S v (uncurry V) p)
  rw [H]
  congr 1
  ring

theorem rate_gradient {T : ℝ} (hT : 0 < T) {V : ℝ³ → ℝ → ℂ}
    (hV : ContDiffOn ℝ ∞ (uncurry V) (Slab T)) {x : ℝ³} {t : ℝ}
    (ht : t ∈ Icc 0 T) (hn : V x t ≠ 0) (u : ℝ³) :
    fderiv ℝ (rate T V · t) x u =
      derivWithin (fun τ ↦ phaseSlope (V · τ) x u) (Icc 0 T) t := by
  let S := Slab T
  have hp : (x,t) ∈ S := ⟨mem_univ _,ht⟩
  have hSpace (y : ℝ³) : rate T V y t = phaseDirection T V (0,1) (y,t) :=
    congrArg (angular (V y t)) (time_slice hT hV ht y)
  have hTime (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
      phaseSlope (V · τ) x u = phaseDirection T V (u,0) (x,τ) := by
    change angular (V x τ) (fderiv ℝ (V · τ) x u) =
      angular (V x τ) (directionWithin S (u,0) (uncurry V) (x,τ))
    apply congrArg (angular (V x τ))
    have H := direction_slice uniqueDiffOn_univ (uniqueDiffOn_Icc hT) hV (mem_univ x) hτ u
    rwa [directionWithin,fderivWithin_univ] at H
  have hFs : HasFDerivAt (fun y : ℝ³ ↦ (y,t)) (inl ℝ ℝ³ ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have hTs : HasDerivWithinAt (fun τ : ℝ ↦ (x,τ)) (0,1) (Icc 0 T) t :=
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hA := (phaseDirection_hasFDeriv hT hV hp hn (0,1)).comp x hFs.hasFDerivWithinAt
    (show MapsTo (fun y : ℝ³ ↦ (y,t)) univ S from fun _ _ ↦ ⟨mem_univ _,ht⟩)
  have hB := (phaseDirection_hasFDeriv hT hV hp hn (u,0)).comp_hasDerivWithinAt t hTs
    (fun τ hτ ↦ show (x,τ) ∈ S from ⟨mem_univ _,hτ⟩)
  rw [funext hSpace,derivWithin_congr hTime (hTime t ht)]
  have HA := hA.fderivWithin (uniqueDiffWithinAt_univ (𝕜 := ℝ))
  have HB := hB.derivWithin (uniqueDiffOn_Icc hT t ht)
  change fderivWithin ℝ (fun y ↦ phaseDirection T V (0,1) (y,t)) univ x = _ at HA
  change derivWithin (fun τ ↦ phaseDirection T V (u,0) (x,τ)) (Icc 0 T) t = _ at HB
  rw [← fderivWithin_univ,HA,HB]
  have hc := angular_commute hT hV hp hn (u,0) (0,1)
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  rwa [directionWithin,directionWithin,
    (phaseDirection_hasFDeriv hT hV hp hn (0,1)).fderivWithin (hS _ hp),
    (phaseDirection_hasFDeriv hT hV hp hn (u,0)).fderivWithin (hS _ hp)] at hc

end GPFilament.GaugeField
