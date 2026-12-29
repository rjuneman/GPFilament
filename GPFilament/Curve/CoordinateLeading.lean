/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateNormalFourier
public import GPFilament.Curve.CoordinateAmbientDirections
public import GPFilament.Curve.CoordinatePerturbation
import all GPFilament.Curve.NormalSymbolIdentity

/-! # Fourier decomposition of the ambient normal derivative -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace

namespace GPFilament.Coordinate

open FieldChart FieldRecovery
open _root_.GPFilament.Field NormalKernel KernelFourier

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

variable {L lam a : ℝ} [Fact (0 < L)]
variable {Γ e₁ e₂ : ℝ → ℝ³}

/-- The lift of a smooth periodic normal field is smooth and periodic. -/
theorem liftNormal_smooth_periodic (F : IsFramedLoop L lam a Γ e₁ e₂) {w : ℝ → ℝ²}
    (hw : IsSmoothPeriodic L w) :
    IsSmoothPeriodic L (constantSpeedLift L lam Γ (frameField e₁ e₂ w)) := by
  refine ⟨constantSpeedLift_smooth F hw,fun s ↦ ?_⟩
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  unfold constantSpeedLift
  rw [(liftComponent_smooth_periodic F hw).periodic s,hΓ.deriv.periodic s]
  unfold frameField
  rw [hw.periodic s,F.periodic_fst s,F.periodic_snd s]

theorem ambientLiftComponent_smooth_periodic (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0) (δ 𝔠 : ℝ) :
    IsSmoothPeriodic L (liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ)) := by
  let V := loopVelocity L δ 𝔠 lam Γ
  let k (s : ℝ) := ⟪deriv (deriv Γ) s,V s⟫_ℝ / lam
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hV : IsSmoothPeriodic L V := loopVelocity_smooth_periodic hΓ hne
  have hk : IsSmoothPeriodic L k := ⟨(hΓ.deriv.deriv.smooth.inner ℝ hV.smooth).div_const _,fun s ↦ by
    change ⟪deriv (deriv Γ) (s+L), V (s+L)⟫_ℝ / lam = k s
    rw [hΓ.deriv.deriv.periodic s,hV.periodic s]⟩
  exact ⟨ChartPrimitive.primitive_smooth hk.smooth,
    ChartPrimitive.primitive_periodic hk.smooth.continuous hk.periodic⟩

theorem finitePartFamily_smooth_direction (hΓ : IsSmoothPeriodic L Γ) {X : ℝ → ℝ³}
    (hX : IsSmoothPeriodic L X) (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0) :
    IsSmoothPeriodic L (loopFieldVariation L Γ X) := by
  let u := toCircle L (fieldJet Γ)
  have hu : u ∈ fieldDomain L := (finitePart_eval hΓ hne).1
  have h := affine_evaluation_variation finitePart_domain_open finitePart_smooth finitePart_translate
    (fieldJet_smooth_periodic hΓ) (fieldJet_smooth_periodic hX) hu
  rw [funext (finitePart_derivative_eval hΓ hX hne)] at h
  exact h

theorem normalVariation_smooth_periodic (hΓ : IsSmoothPeriodic L Γ) {X : ℝ → ℝ³}
    (hX : IsSmoothPeriodic L X) (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0) :
    IsSmoothPeriodic L (normalFieldVariation L lam Γ X) := by
  let T (s : ℝ) := lam⁻¹ • deriv Γ s
  have hT : IsSmoothPeriodic L T := hΓ.deriv.const_smul _
  have hN := smooth_periodic_evaluation finitePart_smooth finitePart_translate
    (fieldJet_smooth_periodic hΓ) (finitePart_eval hΓ hne).1
  rw [funext (finitePart_eval hΓ hne).2] at hN
  have hX' := finitePartFamily_smooth_direction hΓ hX hne
  refine ⟨?_,fun s ↦ ?_⟩
  · have hs : ContDiff ℝ ∞ (tangentialField L lam Γ) := hN.smooth.inner ℝ hT.smooth
    exact hX'.smooth.sub (hs.smul
      ((hX.deriv.smooth.sub ((hX.deriv.smooth.inner ℝ hT.smooth).smul hT.smooth)).const_smul lam⁻¹))
  · unfold normalFieldVariation tangentialField
    rw [hX'.periodic s,hN.periodic s,hX.deriv.periodic s,hΓ.deriv.periodic s]

private theorem circle_fourier_smul {v : ℝ → ℂ²} (hv : ContinuousPeriodic L v) (c : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (toCircle L fun s ↦ c • v s) n =
      c • AddCircle.fourierCoeff (toCircle L v) n := by
  have he : toCircle L (fun s ↦ c • v s) = c • toCircle L v := by
    apply toCircle_of_pointwise
    intro x
    rw [smul_apply,toCircle_apply hv.1 hv.2]
  rw [he,← coefficient_apply]
  exact ((coefficient n).restrictScalars ℝ).map_smul c (toCircle L v)

set_option maxHeartbeats 550000 in
theorem leading_normal_fourier (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hne : ∀ s h, h ∈ HalfPeriod L → dividedDiff Γ s h ≠ 0)
    {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (δ 𝔠 : ℝ) (n : ℤ) :
    let c := 1 + δ*(Real.log (L*lam)+𝔠)
    let A := liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let k := normalCurvature lam Γ e₁ e₂
    let N := normalFieldVariation L lam Γ (constantSpeedLift L lam Γ (frameField e₁ e₂ w))
    let v := AddCircle.fourierCoeff (toCircle L (complexComponents ∘ w))
    let a₀ := toCircle L (fun s ↦ (((A s - δ*tangentialField L lam Γ s)/(L*lam) : ℝ) : ℂ))
    let M := toCircle L (fun s ↦ curvatureLog (k s))
    AddCircle.fourierCoeff (toCircle L fun s ↦
      complexComponents ((c/lam^2) • rotR (covariantDeriv a (covariantDeriv a w) s) +
        (A s/lam) • deriv w s + δ • readComponents (e₁ s) (e₂ s) (N s))) n =
      rotSymbol (principalSymbol (L*lam) (L*a) δ 𝔠 n) (principalSymbol (L*lam) (-(L*a)) δ 𝔠 n) (v n) +
      (∑' j, AddCircle.fourierCoeff a₀ (n-j) • (2 * Real.pi * Complex.I * j : ℂ) • v j) +
      δ • (∑' j, (Real.log (freqWeight j) : ℂ) • AddCircle.fourierCoeff M (n-j) (v j)) +
      δ • (normalRemainder (toCircle L (symbolJet a Γ e₁))).apply v n := by
  intro c A k N v a₀ M
  let B (s : ℝ) := (c/lam^2 : ℝ) • rotC (complexComponents (covariantDeriv a (covariantDeriv a w) s))
  let T (s : ℝ) := (A s/lam) • complexComponents (deriv w s)
  let d (s : ℝ) := frameComponents e₁ e₂ N s
  have hB : ContinuousPeriodic L B := by
    have h := covariantDeriv_smooth_periodic (covariantDeriv_smooth_periodic hw a) a
    let M (z : ℝ²) : ℂ² := (c/lam^2 : ℝ) • rotC (complexComponents z)
    have hM : Continuous M := (rotC.continuous.comp complexComponents.continuous).const_smul (c/lam^2 : ℝ)
    exact ⟨hM.comp h.smooth.continuous,h.periodic.comp M⟩
  have hA : IsSmoothPeriodic L A := ambientLiftComponent_smooth_periodic F hne δ 𝔠
  have hT : ContinuousPeriodic L T := by
    refine ⟨(hA.smooth.continuous.div_const _).smul (complexComponents.continuous.comp hw.deriv.smooth.continuous),
      fun s ↦ ?_⟩
    change (A (s+L)/lam) • complexComponents (deriv w (s+L)) = _
    rw [hA.periodic s,hw.deriv.periodic s]
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hN : IsSmoothPeriodic L N := normalVariation_smooth_periodic hΓ (liftNormal_smooth_periodic F hw) hne
  have hd : ContinuousPeriodic L d := by
    have h := variationNormal_smooth_periodic ⟨F.framed.smooth_fst,F.periodic_fst⟩
      ⟨F.framed.smooth_snd,F.periodic_snd⟩ hN
    change ContinuousPeriodic L (frameComponents e₁ e₂ N)
    have he : frameComponents e₁ e₂ N = complexComponents ∘ variationNormal e₁ e₂ N :=
      funext (frameComponents_eq_complexComponents e₁ e₂ N)
    rw [he]
    exact ⟨complexComponents.continuous.comp h.smooth.continuous,h.periodic.comp _⟩
  have hd' : ContinuousPeriodic L (fun s ↦ δ • d s) := ⟨hd.1.const_smul δ,hd.2.comp _⟩
  have he (s : ℝ) : complexComponents ((c/lam^2) • rotR (covariantDeriv a (covariantDeriv a w) s) +
        (A s/lam) • deriv w s + δ • readComponents (e₁ s) (e₂ s) (N s)) = B s + T s + δ • d s := by
    simp only [map_add,map_smul,B,T,d,frameComponents_eq_complexComponents,rotC_complexComponents]
  simp_rw [he]
  rw [fourier_add (hB.add hT) hd',fourier_add hB hT,circle_fourier_smul hd]
  rw [show AddCircle.fourierCoeff (toCircle L B) n = _ from localBinormal_fourier a hw F.framed.pos c n]
  rw [show AddCircle.fourierCoeff (toCircle L T) n = _ from
    transport_fourier (hA.smooth.continuous.div_const lam) (hA.periodic.comp (· / lam)) hw n]
  have hD := normalField_fourier_identity F hne hw n
  dsimp only at hD
  rw [frameComponents_frameField F.framed] at hD
  rw [show AddCircle.fourierCoeff (toCircle L d) n = _ from hD]
  let A₁ := toCircle L (fun s ↦ (((A s/lam)/L : ℝ) : ℂ))
  let A₂ := toCircle L (fun s ↦ ((-(tangentialField L lam Γ s/(L*lam)) : ℝ) : ℂ))
  let q (j : ℤ) := AddCircle.fourierCoeff A₁ (n-j) • (2 * Real.pi * Complex.I * j : ℂ) • v j
  let r (j : ℤ) := AddCircle.fourierCoeff A₂ (n-j) • (2 * Real.pi * Complex.I * j : ℂ) • v j
  let p (j : ℤ) := (Real.log (freqWeight j) : ℂ) • AddCircle.fourierCoeff M (n-j) (v j)
  have hwc : IsSmoothPeriodic L (complexComponents ∘ w) :=
    ⟨complexComponents.contDiff.comp hw.smooth,hw.periodic.comp _⟩
  have hq : Summable q := transportSummable A₁ hwc n
  have hr : Summable r := transportSummable A₂ hwc n
  have hp : Summable p := by
    simp only [p,← map_smul]
    exact fourierCoeff_pointwise_summable M (summable_log_smul_fourierCoeff hwc) n
  have ha₀ : a₀ = A₁ + δ • A₂ := by
    have ht := tangentialField_continuous_periodic F hne
    apply toCircle_of_pointwise
    intro s
    change A₁ (s : AddCircle L) + δ • A₂ (s : AddCircle L) = _
    have h₁ : A₁ (s : AddCircle L) = (((A s/lam)/L : ℝ) : ℂ) :=
      toCircle_apply (Complex.ofRealCLM.continuous.comp ((hA.smooth.continuous.div_const lam).div_const L))
        (hA.periodic.comp (fun z : ℝ ↦ (((z/lam)/L : ℝ) : ℂ))) s
    have h₂ : A₂ (s : AddCircle L) = ((-(tangentialField L lam Γ s/(L*lam)) : ℝ) : ℂ) :=
      toCircle_apply (Complex.ofRealCLM.continuous.comp (ht.1.div_const _).neg)
        (ht.2.comp (fun z : ℝ ↦ ((-(z/(L*lam)) : ℝ) : ℂ))) s
    rw [h₁,h₂]
    have hr : A s / lam / L + δ * -(tangentialField L lam Γ s / (L*lam)) =
        (A s - δ*tangentialField L lam Γ s) / (L*lam) := by
      field_simp [F.framed.pos.ne',(Fact.out : 0 < L).ne']
      ring
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_eq_mul]
    change Complex.ofReal (A s / lam / L) + Complex.ofReal δ *
      Complex.ofReal (-(tangentialField L lam Γ s / (L*lam))) =
        Complex.ofReal ((A s - δ*tangentialField L lam Γ s) / (L*lam))
    rw [← Complex.ofReal_mul,← Complex.ofReal_add,hr]
  have ha' (j : ℤ) : AddCircle.fourierCoeff a₀ (n-j) • (2 * Real.pi * Complex.I * j : ℂ) • v j =
      q j + δ • r j := by
    have hc : coefficient (n-j) (δ • A₂) = δ • coefficient (n-j) A₂ :=
      ((coefficient (n-j)).restrictScalars ℝ).map_smul δ A₂
    rw [ha₀,← coefficient_apply,map_add,hc]
    simp only [coefficient_apply,q,r,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_eq_mul]
    module
  have hP : rotSymbol (principalSymbol (L*lam) (L*a) δ 𝔠 n)
      (principalSymbol (L*lam) (-(L*a)) δ 𝔠 n) (v n) =
      rotSymbol (-(c * ((2 * Real.pi * n + L * a) / (L * lam))^2))
        (-(c * ((2 * Real.pi * n - L * a) / (L * lam))^2)) (v n) +
      δ • rotSymbol (flatSymbol (L*lam) (L*a) n) (flatSymbol (L*lam) (-(L*a)) n) (v n) := by
    rw [principalSymbol,principalSymbol,← sub_eq_add_neg,rotSymbol_add,rotSymbol_smul]
    rfl
  change _ + (∑' j, q j) + δ • (_ + (∑' j, (r j + p j)) + _) =
    _ + (∑' j : ℤ, AddCircle.fourierCoeff a₀ (n-j) • (2 * Real.pi * Complex.I * j : ℂ) • v j) +
    δ • (∑' j, p j) + _
  simp_rw [ha']
  rw [hP,hr.tsum_add hp,hq.tsum_add (hr.const_smul δ),hr.tsum_const_smul]
  module

end GPFilament.Coordinate
