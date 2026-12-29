/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateConstraintAction
public import GPFilament.Curve.CoordinateAmbientFourier

/-! # The assembled local normal terms -/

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

theorem liftRow_action_actual (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (βw : ℝ) :
    let p := coordinateInput (input L b f β δ 𝔠)
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    (multiplierMatrix (coefficientValue S 2) p).apply (directionCoeff L w βw) =
      tangentCoeff L fun s ↦ ⟪deriv (deriv Γ) s,frameField e.1 e.2 w s⟫_ℝ / lam := by
  intro p e Γ
  let z (s : ℝ) := complexTriple (w s) βw
  have hz : IsSmoothPeriodic L z := complexTriple_smooth_periodic hw ⟨contDiff_const,fun _ ↦ rfl⟩
  have hΓ : IsSmoothPeriodic L Γ := ⟨h.framed.framed.smooth,h.framed.periodic⟩
  have hC := liftRow_smooth_periodic (lam := lam) hΓ
    ⟨h.framed.framed.smooth_fst,h.framed.periodic_fst⟩ ⟨h.framed.framed.smooth_snd,h.framed.periodic_snd⟩
  rw [liftRowMatrix_actual S hb hf h,directionCoeff_eq_coefficient hw,multiplyField,
    multiplication_action (hC.smooth.of_le (by simp)) hC.periodic hz]
  congr 3
  exact funext (liftRow_apply lam Γ e.1 e.2 w βw)

set_option maxHeartbeats 650000 in
theorem localBlocks_action (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {X : ℝ → ℝ³} (hX : IsSmoothPeriodic L X)
    {μ : ℝ} (hμ : ∀ s, ⟪deriv (b.graph f g) s,deriv X s⟫_ℝ = lam*μ) :
    let u := input L b f β δ 𝔠
    let p := coordinateInput u
    let v := remainderInput u
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let w := variationNormal e.1 e.2 X
    let βw := circleMean L fun s ↦ ⟪X s,framedTangent lam Γ s⟫_ℝ
    let w₀ := directionCoeff L w βw
    let k := normalCurvature lam Γ e.1 e.2
    let a := frameConnection e.1 e.2 0
    let c := binormalFactorAt (L := L) (δ,lam,𝔠)
    let A := liftComponent L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    let φ := liftComponent L lam Γ (frameField e.1 e.2 w)
    let C := (multiplierMatrix (coefficientValue S 2) p).apply w₀
    (multiplierMatrix (normalMultiplicationCoefficient S) v).apply w₀ +
      (multiplierMatrix (normalPrimitiveCoefficient S) v).apply ((tangentialPrimitive L).apply C) +
      (multiplierMatrix (meanTangentNormalCoefficient S) v).apply (tangentMean.apply w₀) -
      (multiplierMatrix (speedNormalCoefficient S) v).apply (tangentMean.apply C) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple
        (c • (⟪k s,w s⟫_ℝ • rotR (k s)) + (A s*a/lam) • rotR (w s) +
          φ s • ((c/lam) • rotR (covariantDeriv a k s) + A s • k s) +
          (βw/lam) • readComponents (e.1 s) (e.2 s) (deriv V s) + (δ*μ/lam) • rotR (k s)) 0) := by
  intro u p v e Γ V w βw w₀ k a' c A φ C
  have h₁ : IsSmoothPeriodic L e.1 := ⟨h.framed.framed.smooth_fst,h.framed.periodic_fst⟩
  have h₂ : IsSmoothPeriodic L e.2 := ⟨h.framed.framed.smooth_snd,h.framed.periodic_snd⟩
  have hw : IsSmoothPeriodic L w := variationNormal_smooth_periodic h₁ h₂ hX
  let q (s : ℝ) := ⟪deriv (deriv Γ) s,frameField e.1 e.2 w s⟫_ℝ / lam
  have hq : IsSmoothPeriodic L q := liftSource_smooth_periodic h.framed hw
  have hφ : IsSmoothPeriodic L φ := liftComponent_smooth_periodic h.framed hw
  have hC : C = tangentCoeff L q := liftRow_action_actual S hb hf h hw βw
  have hμ₀ : μ = -circleMean L q := speedRate_eq_mean h.framed hX hμ
  have hprim : (tangentialPrimitive L).apply (tangentCoeff L q) = tangentCoeff L φ :=
    tangentialPrimitive_coefficient IsSmoothPeriodic.zero hq
  rw [hC,hprim,tangentMean_directionCoeff, tangentMean_action_coeff hq]
  dsimp only [v,remainderInput,w₀]
  rw [localNormal_action S hR hb hf hg h hw βw,
    localPrimitive_action S hR hb hf hg h hφ,localMeanTangent_action S hR hb hf hg h βw,
    localSpeed_action S hb hf h]
  let r₁ (s : ℝ) := c • (⟪k s,w s⟫_ℝ • rotR (k s)) + (A s*a'/lam) • rotR (w s)
  let r₂ (s : ℝ) := φ s • ((c/lam) • rotR (covariantDeriv a' k s) + A s • k s)
  let r₃ (s : ℝ) := (βw/lam) • readComponents (e.1 s) (e.2 s) (deriv V s)
  let r₄ (s : ℝ) := (δ*circleMean L q/lam) • rotR (k s)
  have hk : IsSmoothPeriodic L k := by
    refine ⟨normalCurvature_smooth h.framed,fun s ↦ ?_⟩
    have hΓ : IsSmoothPeriodic L Γ := ⟨h.framed.framed.smooth,h.framed.periodic⟩
    unfold k normalCurvature
    rw [hΓ.deriv.deriv.periodic s,h₁.periodic s,h₂.periodic s]
  have hne (s j : ℝ) (hj : j ∈ Field.HalfPeriod L) : dividedDiff Γ s j ≠ 0 :=
    norm_pos_iff.mp ((half_pos (inv_pos.mpr hR)).trans_le (h.chord_lower s j hj))
  have hA : IsSmoothPeriodic L A := ambientLiftComponent_smooth_periodic h.framed hne δ 𝔠
  have hV : IsSmoothPeriodic L V := ambientLift_smooth_periodic h.framed hne
  have hk' := covariantDeriv_smooth_periodic hk a'
  have hr₁ : IsSmoothPeriodic L r₁ := by
    refine ⟨?_,fun s ↦ ?_⟩
    · exact (((hk.smooth.inner ℝ hw.smooth).smul (rotR.contDiff.comp hk.smooth)).const_smul c).add
        (((hA.smooth.mul contDiff_const).div_const lam).smul (rotR.contDiff.comp hw.smooth))
    · unfold r₁
      rw [hk.periodic s,hw.periodic s,hA.periodic s]
  have hr₂ : IsSmoothPeriodic L r₂ := by
    refine ⟨hφ.smooth.smul (((rotR.contDiff.comp hk'.smooth).const_smul (c/lam)).add
      (hA.smooth.smul hk.smooth)),fun s ↦ ?_⟩
    unfold r₂
    rw [hφ.periodic s,hk'.periodic s,hA.periodic s,hk.periodic s]
  have hr₃ : IsSmoothPeriodic L r₃ :=
    (variationNormal_smooth_periodic h₁ h₂ hV.deriv).const_smul _
  have hr₄ : IsSmoothPeriodic L r₄ :=
    (show IsSmoothPeriodic L (rotR ∘ k) from ⟨rotR.contDiff.comp hk.smooth,hk.periodic.comp _⟩).const_smul _
  let z (r : ℝ → ℝ²) (s : ℝ) := complexTriple (r s) 0
  have hz {r : ℝ → ℝ²} (hr : IsSmoothPeriodic L r) : IsSmoothPeriodic L (z r) :=
    complexTriple_smooth_periodic hr ⟨contDiff_const,fun _ ↦ rfl⟩
  change AddCircle.fourierCoeff (toCircle L (z r₁)) + AddCircle.fourierCoeff (toCircle L (z r₂)) +
    AddCircle.fourierCoeff (toCircle L (z r₃)) - AddCircle.fourierCoeff (toCircle L (z r₄)) = _
  rw [← coefficients_add_field (hz hr₁) (hz hr₂),← coefficients_add_field ((hz hr₁).add (hz hr₂)) (hz hr₃),
    ← coefficients_sub,← toCircle_sub (((hz hr₁).add (hz hr₂)).add (hz hr₃)) (hz hr₄)]
  congr 3
  funext s
  rw [hμ₀]
  ext i
  fin_cases i <;> simp [z,r₁,r₂,r₃,r₄,complexTriple,mul_neg,neg_div,neg_smul,sub_eq_add_neg]

end GPFilament.Coordinate
