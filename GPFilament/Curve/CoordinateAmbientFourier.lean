/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateAssemblyAction
public import GPFilament.Curve.CoordinateLeading
import all GPFilament.Curve.NormalSymbolIdentity

/-! # The Fourier coefficients of the complete ambient variation -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L lam a δ 𝔠 μ : ℝ} [Fact (0 < L)]
variable {Γ X Y e₁ e₂ : ℝ → ℝ³}

/-- The ambient velocity in the constant-speed gauge is smooth on a smooth embedded loop. -/
theorem ambientLift_smooth_periodic (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) :
    IsSmoothPeriodic L (constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)) := by
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hn := loopVelocity_smooth_periodic (δ := δ) (𝔠 := 𝔠) (lam := lam) hΓ hne
  have ha := ambientLiftComponent_smooth_periodic F hne δ 𝔠
  refine ⟨hn.smooth.add ((ha.smooth.div_const _).smul hΓ.deriv.smooth),fun s ↦ ?_⟩
  unfold constantSpeedLift
  rw [hn.periodic s,ha.periodic s,hΓ.deriv.periodic s]

set_option maxHeartbeats 650000 in
/-- At one time the ambient block gives the principal symbol, transport, logarithm and the local and nonlocal remainders. -/
theorem AmbientLinearization.fourier_split (h : AmbientLinearization L δ 𝔠 lam Γ e₁ e₂ X Y μ)
    (F : IsFramedLoop L lam a Γ e₁ e₂) (hX : IsSmoothPeriodic L X)
    (hne : ∀ s h, h ∈ Field.HalfPeriod L → dividedDiff Γ s h ≠ 0) (n : ℤ) :
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let w := variationNormal e₁ e₂ X
    let W := frameField e₁ e₂ w
    let b := circleMean L fun s ↦ ⟪X s,framedTangent lam Γ s⟫_ℝ
    let c := 1 + δ*(Real.log (L*lam)+𝔠)
    let k := normalCurvature lam Γ e₁ e₂
    let A := liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let φ := liftComponent L lam Γ W
    let r (s : ℝ) := c • (⟪k s,w s⟫_ℝ • rotR (k s)) + (A s*a/lam) • rotR (w s) +
      φ s • ((c/lam) • rotR (covariantDeriv a k s) + A s • k s) +
      (b/lam) • readComponents (e₁ s) (e₂ s) (deriv V s) + (δ*μ/lam) • rotR (k s)
    let v := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ w))
    let a₀ := toCircle L (fun s ↦ (((A s - δ*tangentialField L lam Γ s)/(L*lam) : ℝ) : ℂ))
    let M := toCircle L (fun s ↦ curvatureLog (k s))
    ambientLoopFourier (L := L) lam Γ e₁ e₂ Y n =
      normalIncl (rotSymbol (principalSymbol (L*lam) (L*a) δ 𝔠 n) (principalSymbol (L*lam) (-(L*a)) δ 𝔠 n)
        (v n) + (∑' j, AddCircle.fourierCoeff a₀ (n-j) • (2 * Real.pi * Complex.I * j : ℂ) • v j) +
        δ • (∑' j, (Real.log (freqWeight j) : ℂ) • AddCircle.fourierCoeff M (n-j) (v j))) +
      δ • normalIncl ((normalRemainder (toCircle L (symbolJet a Γ e₁))).apply v n) +
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (r s) 0) n +
      tangentCoeff L (fun _ ↦ circleMean L fun s ↦ ⟪lam⁻¹ • deriv V s,X s⟫_ℝ) n := by
  intro V w W b c k A φ r v a₀ M
  let T := framedTangent lam Γ
  let y := variationNormal e₁ e₂ Y
  let B (s : ℝ) :=
    (c/lam^2) • rotR (covariantDeriv a (covariantDeriv a w) s) +
      (A s/lam) • deriv w s +
      δ • readComponents (e₁ s) (e₂ s) (normalFieldVariation L lam Γ (constantSpeedLift L lam Γ W) s)
  have he₁ : IsSmoothPeriodic L e₁ := ⟨F.framed.smooth_fst,F.periodic_fst⟩
  have he₂ : IsSmoothPeriodic L e₂ := ⟨F.framed.smooth_snd,F.periodic_snd⟩
  have hy : IsSmoothPeriodic L y := variationNormal_smooth_periodic he₁ he₂ h.smooth
  have hw : IsSmoothPeriodic L w := variationNormal_smooth_periodic he₁ he₂ hX
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hT : IsSmoothPeriodic L T := hΓ.deriv.const_smul _
  have hV : IsSmoothPeriodic L V := ambientLift_smooth_periodic F hne
  have hA : IsSmoothPeriodic L A := ambientLiftComponent_smooth_periodic F hne δ 𝔠
  have hN := normalVariation_smooth_periodic (lam := lam) hΓ (liftNormal_smooth_periodic F hw) hne
  have hP := variationNormal_smooth_periodic he₁ he₂ hN
  have hB : IsSmoothPeriodic L B := by
    refine ⟨?_,fun s ↦ ?_⟩
    · have h₀ := covariantDeriv_smooth_periodic (covariantDeriv_smooth_periodic hw a) a
      exact (((rotR.contDiff.comp h₀.smooth).const_smul (c/lam^2)).add
        ((hA.smooth.div_const lam).smul hw.deriv.smooth)).add (hP.smooth.const_smul δ)
    · unfold B
      rw [(covariantDeriv_smooth_periodic (covariantDeriv_smooth_periodic hw a) a).periodic s,
        hA.periodic s,hw.deriv.periodic s,he₁.periodic s,he₂.periodic s,hN.periodic s]
  have hpoint (s : ℝ) : y s = B s + r s := by
    have H := h.normal_split F hX hne s
    dsimp only at H
    change variationNormal e₁ e₂ Y s = _
    rw [H]
    unfold B r localVelocityRemainder
    simp only [smul_add,smul_smul,div_eq_mul_inv]
    module
  have hr : IsSmoothPeriodic L r := by
    have he : r = y - B := funext fun s ↦ by
      change r s = y s - B s
      rw [hpoint s]
      abel
    rw [he]
    exact ⟨hy.smooth.sub hB.smooth,fun x ↦ by simp only [Pi.sub_apply,hy.periodic x,hB.periodic x]⟩
  have hβ : circleMean L (fun s ↦ ⟪Y s,T s⟫_ℝ) = circleMean L (fun s ↦ ⟪lam⁻¹ • deriv V s,X s⟫_ℝ) := by
    have H := h.tangentMean
    change circleMean L (fun s ↦ ⟪Y s,deriv Γ s⟫_ℝ) =
      circleMean L (fun s ↦ ⟪deriv V s,X s⟫_ℝ) at H
    change circleMean L (fun s ↦ ⟪Y s,lam⁻¹ • deriv Γ s⟫_ℝ) = _
    simp only [real_inner_smul_right,real_inner_smul_left,ChartPrimitive.mean_mul,H]
  unfold ambientLoopFourier
  change directionCoeff L y (circleMean L fun s ↦ ⟪Y s,T s⟫_ℝ) n = _
  rw [directionCoeff_split hy,hβ]
  have H := leading_normal_fourier F hne hw δ 𝔠 n
  have hsum : (complexComponents ∘ y) =
      fun s ↦ complexComponents (B s) + complexComponents (r s) := by
    funext s
    change complexComponents (y s) = _
    rw [hpoint s,map_add]
  have hadd : AddCircle.fourierCoeff (toCircle L fun s ↦ complexComponents (B s) + complexComponents (r s)) n =
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexComponents (B s)) n +
        AddCircle.fourierCoeff (toCircle L fun s ↦ complexComponents (r s)) n :=
    fourier_add ⟨complexComponents.continuous.comp hB.smooth.continuous,hB.periodic.comp _⟩
      ⟨complexComponents.continuous.comp hr.smooth.continuous,hr.periodic.comp _⟩ n
  rw [hsum,hadd,map_add]
  rw [show AddCircle.fourierCoeff (toCircle L fun s ↦ complexComponents (B s)) n = _ from H]
  have hrCoeff : normalIncl (AddCircle.fourierCoeff (toCircle L fun s ↦ complexComponents (r s)) n) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (r s) 0) n :=
    (complexTriple_normal_fourier hr n).symm
  rw [hrCoeff]
  simp only [map_add,show ∀ z : ℂ², normalIncl (δ • z) = δ • normalIncl z from
    (normalIncl.restrictScalars ℝ).map_smul δ]
  abel

end GPFilament.Coordinate
