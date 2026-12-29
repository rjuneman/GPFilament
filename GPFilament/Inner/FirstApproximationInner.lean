/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationNormalize
public import GPFilament.Inner.FirstApproximationExpansion
public import GPFilament.Inner.FirstApproximationCarrier
public import GPFilament.Approximation.SeedSource
import GPFilament.Approximation.SeedCurveInner

import GPFilament.Approximation.TubeComparisonBackground

/-! # Inner symbol bounds for the same phase and correction at every order -/

@[expose] public noncomputable section

open Set Metric Function ContinuousLinearMap
open scoped ContDiff

namespace GPFilament.FirstApproximation

open TubeComparison PhaseKernel ProfileUpdate CurveStep TubeStep InnerField SeedCurve ModulationTime

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 1300000 in
theorem inner_estimates {w : ℝ → ℝ} (hw : IsVortexProfile w) {L m₀ ρ₀ : ℝ}
    [Fact (0 < L)] (hm₀ : 0 < m₀) (hρ₀ : 0 < ρ₀) (M C₀ : ℕ → ℝ) :
    ∃ d > 0, ∀ n : ℕ, ∃ (p : ℕ) (C : ℝ), 1 ≤ C ∧
      ∀ {ε R R₁ T G : ℝ} {lam : ℝ → ℝ} {γ e₁ e₂ : ℝ → ℝ → ℝ³}
        {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ},
        0 < T → ε ≤ 1/2 → |Real.log ε| ≤ G → R ≤ R₁ → ε*R₁ ≤ d →
        IsStageScale G ε R (Icc 0 T) →
        (∀ j, IsTubeFamily L j M m₀ (Icc 0 T) lam γ e₁ e₂) →
        IsRelativePhase L ρ₀ (Icc 0 T) γ e₁ e₂ Φ β →
        (∀ j, IsPhaseBounded L ρ₀ j (C₀ j) (Icc 0 T) lam γ e₁ e₂ Φ β) →
        (∀ s t, t ∈ Icc 0 T →
          curveDefect w L (lam t) ε R₁ (γ · t) (e₁ · t) (e₂ · t)
            (fun s ↦ derivWithin (γ s) (Icc 0 T) t) s = 0) →
        let κ := innerExponent w ε R Φ β
        let Ξ := cutProfile R (innerCorrection hw L ε R₁ lam γ e₁ e₂)
        let B := C*G^p
        IsSmallBackground w n B ε (Icc 0 T) R κ Ξ ∧
        IsSymbol n (ε*B) 1 (univ ×ˢ Icc 0 T) (ball 0 R) (cutPhase ε Φ β) ∧
        ∀ {u : ℝ³ → ℝ → ℂ} {ϱ : ℝ}, IsCarrier w L ε T R ϱ γ e₁ e₂ κ Ξ u →
          IsFieldSymbol w n (B*ε^2) (-2) 0 (univ ×ˢ Icc 0 T) R
            (fun v y ↦ gpResidual ε T u (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2 /
              Complex.exp (κ v y+logPart w (Ξ v) y)) := by
  have hL : 0 < L := Fact.out
  let M' (j : ℕ) := max (M j) (orderBound M (j+1))
  obtain ⟨d,hd,hdG,hInner⟩ := slow_inner_data (P := Unit) hw hL hm₀ hρ₀ M' C₀
  refine ⟨min d (min 1 ρ₀),lt_min hd (lt_min zero_lt_one hρ₀),?_⟩
  intro n
  obtain ⟨k,p,A,hk,hA,hInner⟩ := hInner n
  obtain ⟨E,hE,q,hPhase⟩ := inner_background (P := ℝ) (L := L) hw hm₀ M (C₀ (n+5)) ρ₀ n
  let C := 1 + A + E
  let p' := max p q
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨p',C,hC,?_⟩
  intro ε R R₁ T G lam γ e₁ e₂ Φ β hT hε' hl hRR₁ hδ hs hg hΦ hΦb hDef κ Ξ B
  let K := tubeTimes T
  have hG := hs.scales.1
  have hε := hs.scales.2.1
  have hR : 20 ≤ R := hs.scales.2.2.2.1
  have hεR := (mul_le_mul_of_nonneg_left hRR₁ hε.le).trans hδ
  have hKu := time_unique hT
  let pr := fst ℝ ℝ Unit
  have hm : MapsTo pr K (Icc 0 T) := fun _ h ↦ h.1
  let γ' (s : ℝ) (t : ℝ × Unit) := γ s t.1
  let e₁' (s : ℝ) (t : ℝ × Unit) := e₁ s t.1
  let e₂' (s : ℝ) (t : ℝ × Unit) := e₂ s t.1
  let Φ' (s : ℝ) (t : ℝ × Unit) := Φ s t.1
  let β' (s : ℝ) (t : ℝ × Unit) := β s t.1
  have hRel : IsRelativePhase L ρ₀ K γ' e₁' e₂' Φ' β' :=
    (phase_affine pr.toContinuousAffineMap (norm_fst_le ..) hm hs.unique hKu hΦ (hΦb 0)).1
  have hPb (j : ℕ) : IsPhaseBounded L ρ₀ j (C₀ j) K (lam ∘ Prod.fst) γ' e₁' e₂' Φ' β' :=
    (phase_affine pr.toContinuousAffineMap (norm_fst_le ..) hm hs.unique hKu hΦ (hΦb j)).2
  have hVel : ∀ f ∈ ({γ',e₁',e₂'} : Set (ℝ → ℝ × Unit → ℝ³)),
      IsBoundedFamily k M' K (timeVelocity T (univ : Set Unit) f) := by
    intro f hf
    rcases (by simpa only [mem_insert_iff,mem_singleton_iff] using hf :
      f = γ' ∨ f = e₁' ∨ f = e₂') with rfl|rfl|rfl
    · exact Seed.lift_velocity hT (hg (k+1)).curve
    · exact Seed.lift_velocity hT (hg (k+1)).fst
    · exact Seed.lift_velocity hT (hg (k+1)).snd
  have hSU : IsStageScale G ε R K := ⟨hs.convex.prod convex_univ,hKu,hs.scales⟩
  obtain ⟨op,_,hOp,_,_,hBg,_,hErr⟩ := hInner hT convex_univ
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set Unit)) hε' hl hRR₁
    (hδ.trans (min_le_left _ _)) hSU (Seed.lift_tube hT (hg k)) hVel hRel (fun j _ ↦ hPb j)
  have he (s : ℝ) {v : ℝ × Unit} (hv : v ∈ K) :
      timeVelocity T (univ : Set Unit) γ' s v = derivWithin (γ s) (Icc 0 T) v.1 := by
    have hSl := time_slice (hg 0).curve.smooth s
    have H := (((hSl v.1 hv.1).differentiableWithinAt (by simp)).hasFDerivWithinAt.comp v
      pr.hasFDerivAt.hasFDerivWithinAt hm).fderivWithin (hKu v hv)
    change fderivWithin ℝ (γ s ∘ Prod.fst) K v (1,0) = _
    rw [H]
    exact fderivWithin_derivWithin
  have h0 := residual_of_zero_defect (by linarith : 5 ≤ R)
    (fun v hv ↦ by
      change curveDefect w L (lam v.2.1) ε R₁ (γ · v.2.1) (e₁ · v.2.1) (e₂ · v.2.1)
        (fun s ↦ timeVelocity T (univ : Set Unit) γ' s v.2) v.1 = 0
      simp_rw [he _ hv.2]
      exact hDef _ _ hv.2.1) hErr
  obtain ⟨hBg',hRes⟩ := normalized_carrier hw hL hT hε hm₀
    (Seed.lift_tube hT (hg (n+3)))
    (hεR.trans ((min_le_left _ _).trans hdG)) (by linarith) hOp hBg h0
  have hA' : A*G^p ≤ B := by
    exact mul_le_mul (by dsimp [C]; linarith) (pow_le_pow_right₀ hG (le_max_left _ _))
      (by positivity) (by linarith)
  have hE' : E*G^q ≤ B := by
    exact mul_le_mul (by dsimp [C]; linarith) (pow_le_pow_right₀ hG (le_max_right _ _))
      (by positivity) (by linarith)
  have hCut := (hPhase hε' hl hRR₁ (hδ.trans (min_le_right _ _)) hs (hg (n+5)) hΦ (hΦb (n+5))).2
  refine ⟨small_background_mono le_rfl hA' hε.le hBg',
    hCut.mono (by omega) (mul_le_mul_of_nonneg_left hE' hε.le),?_⟩
  intro u ϱ hu
  exact field_mono (hRes u hu.smooth (fun v hv y hy ↦ hu.inner _ _ hv.2 _ hy))
    le_rfl (mul_le_mul_of_nonneg_right hA' (sq_nonneg _))

end GPFilament.FirstApproximation
