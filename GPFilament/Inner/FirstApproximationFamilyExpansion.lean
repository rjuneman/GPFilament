/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Inner.FirstApproximationFamilyAssembly
import GPFilament.Approximation.TubeComparisonSlices
import GPFilament.Approximation.MotionFamilyModel

/-! # The coefficient and remainder on a fixed inner ball -/

@[expose] public noncomputable section

open Set Metric Function Filter
open scoped ContDiff Topology

namespace GPFilament.FirstApproximationFamily

open FirstApproximation PhaseKernel ChartForcing ModulationTime SeedCurve
open ProfileUpdate FarSource CurveStep TubeComparison FirstApproximationFamily

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)


variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem inner_expansion {w : ℝ → ℝ} {V : Set P}
    {L ε T R ϱ r R₀ B Q H C : ℝ} {m : ℕ} {γ e₁ e₂ : ℝ → ℝ × P → ℝ³}
    {Φ : ℝ → ℝ × P → ℝ² → ℝ} {β : ℝ → ℝ × P → ℝ} {Ξ : ProfileUpdate.Family (ℝ × P)}
    {U : P → ℝ³ → ℝ → ℂ} {a b : P → FarSource.Field}
    (ho : IsOpen V) (hT : 0 < T) (hε : 0 < ε) (hR₀r : R₀ ≤ r) (hBQ : B ≤ Q)
    (hCQ : C*Q^2 ≤ H)
    (hU : IsFamilyCarrier w V ε T R ϱ L γ e₁ e₂ (innerExponent w ε R Φ β) Ξ U)
    (hΦ : IsSymbol m (ε*B) 1 (uSet (Icc 0 T ×ˢ V)) (ball 0 R)
      (FirstApproximationFamily.cutPhase ε Φ β))
    (hΞ : IsFieldSymbol w m (ε*B) 0 (-1) (uSet (Icc 0 T ×ˢ V)) R Ξ)
    (hCoeff : JetBound m ((uSet (Icc 0 T ×ˢ V)) ×ˢ ball 0 r)
      (uncurry (FirstApproximationFamily.firstCoefficient w ε Φ β Ξ)) H)
    (hOut : ∀ p ∈ V, ∀ x t, t ∈ Icc 0 T → ‖Complex.I * (a p x t : ℂ) - b p x t‖ ≤ ε^2*Q)
    (hExpand : ∀ {γ e₁ e₂ : ℝ → ℝ → ℝ³}
        {Φ : ℝ → ℝ → ℝ² → ℝ} {β : ℝ → ℝ → ℝ} {Ξ : ProfileUpdate.Family ℝ}
        {u : ℝ³ → ℝ → ℂ} {a b : FarSource.Field},
      IsCarrier w L ε T R ϱ γ e₁ e₂ (innerExponent w ε R Φ β) Ξ u →
      IsSymbol m (ε*Q) 1 (uSet (Icc 0 T)) (ball 0 R) (FirstApproximation.cutPhase ε Φ β) →
      IsFieldSymbol w m (ε*Q) 0 (-1) (uSet (Icc 0 T)) R Ξ →
      (∀ x t, t ∈ Icc 0 T → ‖Complex.I * (a x t : ℂ) - b x t‖ ≤ ε^2*Q) →
      ∀ v ∈ uSet (Icc 0 T), ∀ y ∈ ball (0:ℝ²) r,
        ‖outerCorrection u a b (tubePoint (γ · v.2) (e₁ · v.2) (e₂ · v.2) v.1 (ε • y)) v.2 -
          Complex.exp (Complex.I * β v.1 v.2) *
            (GLSolvability.vortex w y + ε*FirstApproximation.firstCoefficient w ε Φ β Ξ v y)‖ ≤ ε^2*(C*Q^2)) :
    ∃ Φ₁ : ℝ × (ℝ × P) → ℝ² → ℂ, ContDiffOn ℝ ∞ (uncurry Φ₁) (uSet (Icc 0 T ×ˢ V) ×ˢ ball 0 R₀) ∧
      ∀ v ∈ uSet (Icc 0 T ×ˢ V), ∀ y ∈ ball (0:ℝ²) R₀,
        (∀ j ≤ m, ‖iteratedFDerivWithin ℝ j (uncurry Φ₁)
          (uSet (Icc 0 T ×ˢ V) ×ˢ ball 0 R₀) (v,y)‖ ≤ H) ∧
        ‖outerCorrection (U v.2.2) (a v.2.2) (b v.2.2) (tubeLocation ε γ e₁ e₂ v y) v.2.1 -
          Complex.exp (Complex.I * β v.1 v.2) * (GLSolvability.vortex w y + ε*Φ₁ v y)‖ ≤ ε^2*H := by
  have hK := (uniqueDiffOn_Icc hT).prod (ho.uniqueDiffOn (𝕜 := ℝ))
  have hs : UniqueDiffOn ℝ (uSet (Icc 0 T ×ˢ V)) := uniqueDiffOn_univ.prod hK
  have hBall (r : ℝ) : UniqueDiffOn ℝ (ball (0 : ℝ²) r) := isOpen_ball.uniqueDiffOn
  have hPhiR := MotionFamily.jet_restrict hCoeff (hs.prod (hBall R₀))
    (hs.prod (hBall r)) (prod_mono Subset.rfl (ball_subset_ball hR₀r))
  refine ⟨FirstApproximationFamily.firstCoefficient w ε Φ β Ξ,hPhiR.smooth,fun v hv y hy ↦ ⟨fun i hi ↦ hPhiR.bound i hi (v,y) ⟨hv,hy⟩,?_⟩⟩
  let AP := axialSlice v.2.2
  have hAP : ‖AP.contLinear‖ ≤ 1 := axialSlice_norm _
  have hAPm : MapsTo AP (uSet (Icc 0 T)) (uSet (Icc 0 T ×ˢ V)) :=
    fun _ hz ↦ ⟨hz.1,hz.2,hv.2.2⟩
  have hSₐ : UniqueDiffOn ℝ (uSet (Icc 0 T)) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hBQ' := mul_le_mul_of_nonneg_left hBQ hε.le
  have hΦp : IsSymbol m (ε*Q) 1 (uSet (Icc 0 T)) (ball 0 R)
      (FirstApproximation.cutPhase ε (fun s t ↦ Φ s (t,v.2.2)) (fun s t ↦ β s (t,v.2.2))) :=
    pull_symbol AP hAP hAPm hSₐ hs isOpen_ball (hΦ.mono le_rfl hBQ')
  have hΞp := pull_field AP hAP hAPm hSₐ hs (field_mono hΞ le_rfl hBQ')
  have hr' := hExpand (γ := fun s t ↦ γ s (t,v.2.2)) (e₁ := fun s t ↦ e₁ s (t,v.2.2))
    (e₂ := fun s t ↦ e₂ s (t,v.2.2)) (Φ := fun s t ↦ Φ s (t,v.2.2))
    (β := fun s t ↦ β s (t,v.2.2)) (Ξ := fun v' y ↦ Ξ (v'.1,v'.2,v.2.2) y)
    (u := U v.2.2) (a := a v.2.2) (b := b v.2.2)
    (hU.slice hv.2.2) hΦp hΞp (hOut v.2.2 hv.2.2) (v.1,v.2.1)
    ⟨hv.1,hv.2.1⟩ y (ball_subset_ball hR₀r hy)
  exact hr'.trans (mul_le_mul_of_nonneg_left hCQ (sq_nonneg _))

end GPFilament.FirstApproximationFamily
