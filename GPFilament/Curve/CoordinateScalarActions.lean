/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateMeanAction
public import GPFilament.Curve.CoordinateConstraintEval

/-! # The tangent coefficient rows on an ambient variation -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

def fullLoopComponents (lam : ℝ) (Γ e₁ e₂ X : ℝ → ℝ³) (s : ℝ) : ℂ³ :=
  complexTriple (variationNormal e₁ e₂ X s) ⟪X s,framedTangent lam Γ s⟫_ℝ

omit [Fact (0 < L)] in
theorem fullLoopComponents_smooth {Γ e₁ e₂ X : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂)
    (hX : IsSmoothPeriodic L X) : IsSmoothPeriodic L (fullLoopComponents lam Γ e₁ e₂ X) := by
  let T := framedTangent lam Γ
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have hT : IsSmoothPeriodic L T := hΓ.deriv.const_smul _
  have hφ : IsSmoothPeriodic L (fun s ↦ ⟪X s,T s⟫_ℝ) :=
    ⟨hX.smooth.inner ℝ hT.smooth,fun s ↦ by rw [hX.periodic s,hT.periodic s]⟩
  exact complexTriple_smooth_periodic
    (variationNormal_smooth_periodic ⟨F.framed.smooth_fst,F.periodic_fst⟩
      ⟨F.framed.smooth_snd,F.periodic_snd⟩ hX) hφ

theorem ambientScalarAction {U : Set (Path L InputJet)} (hU : IsOpen U)
    (htr : ∀ a, MapsTo (translateCircle a) U U)
    {q : Path L InputJet → Path L ℝ³} (hq : Built U q) (hUF : U ⊆ loopFrameDomain S)
    (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {X Q : ℝ → ℝ³} (hX : IsSmoothPeriodic L X)
    (hD : retainedField 6 (input L b f β δ 𝔠) ∈ U)
    (hQ : ∀ s : ℝ, q (retainedField 6 (input L b f β δ 𝔠)) (s : AddCircle L) = Q s) :
    let u := input L b f β δ 𝔠
    let e := b.loopFrame L lam f g
    let V := AddCircle.fourierCoeff (toCircle L (fullLoopComponents lam (b.graph f g) e.1 e.2 X))
    (multiplierMatrix (ambientScalarCoefficient S q) (retainedField 6 u,shiftedField 6 (by decide) u)).apply V =
      tangentCoeff L (fun s ↦ ⟪Q s,X s⟫_ℝ) := by
  intro u e V
  let Γ := b.graph f g
  let T := framedTangent lam Γ
  let z := fullLoopComponents lam Γ e.1 e.2 X
  have hz : IsSmoothPeriodic L z := fullLoopComponents_smooth h.framed hX
  have hM := multiplierMatrix_retained_action hU (ambientScalarCoefficient_built S hUF hq)
    htr hb hf (by decide : 6 < 9) hD hz
  change _ = AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple 0 ⟪Q s,X s⟫_ℝ)
  rw [hM]
  congr 3
  funext s
  change ambientScalarCoefficient S q (retainedField 6 u) (s : AddCircle L)
    (complexTriple (variationNormal e.1 e.2 X s) ⟪X s,T s⟫_ℝ) = _
  have hF := (loop_frame_actual S hb h).2 s
  rw [ambientScalarCoefficient_eval S,hQ,
    loopTangent_retainedField S (by decide) h.loopDomain,loopFirst_retainedField S (by decide) h.loopDomain,
    loopSecond_retainedField S (by decide) h.loopDomain,hF.1,hF.2.1,hF.2.2]
  congr 2
  simp only [variationNormal,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [add_comm _ (⟪X s,T s⟫_ℝ • framedTangent lam Γ s),← add_assoc]
  exact h.framed.framed.expand s (X s)

theorem tangentOutput_action (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {X : ℝ → ℝ³} (hX : IsSmoothPeriodic L X) :
    let u := input L b f β δ 𝔠
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let W := AddCircle.fourierCoeff (toCircle L (fullLoopComponents lam Γ e.1 e.2 X))
    (multiplierMatrix (tangentOutputCoefficient S) (retainedField 6 u,shiftedField 6 (by decide) u)).apply W =
      tangentCoeff L (fun s ↦ ⟪lam⁻¹ • deriv V s,X s⟫_ℝ) := by
  intro u e Γ V W
  let q (u : Path L InputJet) := (S.speed (read L u))⁻¹ • ambientVelocitySpatial S u
  have hq : Built (localVelocityDomain S) q := by
    have H : ContDiffOn ℝ ∞ (fun u : Path L InputJet ↦ S.speed (read L u)) (localVelocityDomain S) :=
      S.speed_smooth.comp (read_smooth L).contDiffOn (fun _ hu ↦ hu.1.1.1)
    have hV := (ambientVelocitySpatial_built S).mono (V := localVelocityDomain S) inter_subset_left
    refine ⟨(H.inv fun _ hu ↦ hu.1.1.2.1.ne').smul hV.1,fun a u hu ↦ ?_⟩
    unfold q
    rw [read_translate,S.speed_translate a _ hu.1.1.1,hV.2 a u hu]
    rfl
  have hu : retainedField 6 u ∈ localVelocityDomain S :=
    localDomain_retained S (by decide) ⟨h.ready,h.loopDomain⟩
  refine ambientScalarAction S (localVelocityDomain_open S) (localVelocityDomain_translate S)
    hq inter_subset_right hb hf h hX hu fun s ↦ ?_
  unfold q
  rw [read_retainedField (by decide : 2 ≤ 6),h.speed,ambientVelocitySpatial_retainedField S (by decide : 4 < 6)]
  change lam⁻¹ • ambientVelocitySpatial S u (s : AddCircle L) = _
  rw [ambientVelocitySpatial_actual S hb hf hg hR h]

theorem tangentForce_action (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {X : ℝ → ℝ³} (hX : IsSmoothPeriodic L X)
    (hu : retainedField 6 (input L b f β δ 𝔠) ∈ tangentForcingDomain S) :
    let u := input L b f β δ 𝔠
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let q (s : ℝ) := (⟪deriv Γ s,deriv b.c s⟫_ℝ)⁻¹ • deriv V s
    let W := AddCircle.fourierCoeff (toCircle L (fullLoopComponents lam Γ e.1 e.2 X))
    (multiplierMatrix (tangentForceCoefficient S) (retainedField 6 u,shiftedField 6 (by decide) u)).apply W =
      tangentCoeff L (fun s ↦ ⟪q s,X s⟫_ℝ) :=
  ambientScalarAction S (tangentForcingDomain_open S) (tangentForcingDomain_translate S)
    (tangentForcingVector_built S) (fun _ h ↦ h.1.2) hb hf h hX hu
      (tangentForcingVector_actual S hR hb hf hg h (by decide : 4 < 6) hu)

theorem tangentIntegrated_action (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {X : ℝ → ℝ³} (hX : IsSmoothPeriodic L X)
    (hu : retainedField 6 (input L b f β δ 𝔠) ∈ tangentForcingDerivativeDomain S) :
    let u := input L b f β δ 𝔠
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let A (s : ℝ) := ⟪deriv Γ s,deriv b.c s⟫_ℝ
    let B (s : ℝ) := ⟪deriv Γ s,deriv (deriv b.c) s⟫_ℝ
    let q (s : ℝ) := (A s)⁻¹ • deriv V s
    let W := AddCircle.fourierCoeff (toCircle L (fullLoopComponents lam Γ e.1 e.2 X))
    (multiplierMatrix (tangentIntegratedCoefficient S) (retainedField 6 u,shiftedField 6 (by decide) u)).apply W =
      tangentCoeff L (fun s ↦ ⟪deriv q s,X s⟫_ℝ + (B s / A s) * ⟪q s,X s⟫_ℝ) := by
  intro u e Γ V A B q W
  let v := retainedField 6 u
  refine ambientScalarAction S (tangentForcingDerivativeDomain_open S) (tangentForcingDerivativeDomain_translate S)
    (tangentIntegratedVector_built S) (fun _ h ↦ h.1.1.2) hb hf h hX hu (Q := fun s ↦ deriv q s + (B s / A s) • q s)
    ?_ |>.trans ?_
  · intro s
    change tangentForcingDerivative S v (s : AddCircle L) +
      (tangentConstraintB S v (s : AddCircle L) * reciprocalTangent S v (s : AddCircle L)) •
        tangentForcingVector S v (s : AddCircle L) = _
    have hh := tangentConstraint_retained_eval S hb hf h (by decide : 2 ≤ 6) s
    rw [tangentForcingDerivative_actual S hR hb hf hg h hu, tangentForcingVector_actual S hR hb hf hg h (by decide) hu.1,
      reciprocalTangent_eval S hu.1.2,hh.1,hh.2,div_eq_mul_inv]
  · congr 3
    funext s
    rw [inner_add_left,real_inner_smul_left]

end GPFilament.Coordinate
