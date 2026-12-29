/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateRecovery

/-! # The matrix coefficients for comparing the two frames -/

@[expose] public noncomputable section

open Function
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)

/-- Form an operator from its three columns. -/
def columns (v w x : ℂ³) : EndC :=
  (EuclideanSpace.proj 0 : ℂ³ →L[ℂ] ℂ).smulRight v +
    (EuclideanSpace.proj 1 : ℂ³ →L[ℂ] ℂ).smulRight w +
    (EuclideanSpace.proj 2 : ℂ³ →L[ℂ] ℂ).smulRight x

theorem columns_apply (v w x z : ℂ³) : columns v w x z = z 0 • v + z 1 • w + z 2 • x := rfl

private def column (i : Fin 3) : ℂ³ →L[ℂ] EndC :=
  ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ³ ℂ³ (EuclideanSpace.proj i)

theorem columns_smooth : ContDiff ℝ ∞ (fun p : ℂ³ × ℂ³ × ℂ³ ↦ columns p.1 p.2.1 p.2.2) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (column i) := (column i).contDiff.restrict_scalars ℝ
  exact (((h 0).comp contDiff_fst).add ((h 1).comp contDiff_snd.fst)).add ((h 2).comp contDiff_snd.snd)

private theorem columns_smooth_periodic {L : ℝ} {a b c : ℝ → ℂ³}
    (ha : IsSmoothPeriodic L a) (hb : IsSmoothPeriodic L b) (hc : IsSmoothPeriodic L c) :
    IsSmoothPeriodic L (fun s ↦ columns (a s) (b s) (c s)) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (column i) := (column i).contDiff.restrict_scalars ℝ
  refine ⟨((h 0).comp ha.smooth |>.add ((h 1).comp hb.smooth)).add ((h 2).comp hc.smooth), fun s ↦ ?_⟩
  rw [ha.periodic,hb.periodic,hc.periodic]

/-- Take scalar products with three given vectors and complexify the resulting triple. -/
def dotTriple (e : Fin 3 → ℝ³) (v : ℝ³) : ℂ³ :=
  WithLp.toLp 2 fun i ↦ (⟪v, e i⟫_ℝ : ℂ)

theorem dotTriple_smooth : ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ³) × ℝ³ ↦ dotTriple p.1 p.2) := by
  have h : ContDiff ℝ ∞ (WithLp.toLp 2 : (Fin 3 → ℂ) → ℂ³) :=
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℂ)).symm.toContinuousLinearEquiv).contDiff
  exact h.comp (contDiff_pi.mpr fun i ↦ Complex.ofRealCLM.contDiff.comp
    (contDiff_snd.inner ℝ ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ³) i).comp contDiff_fst)))

/-- The pointwise frame correction as a function of its vector rows. -/
def frameCorrectionAt (e w : Fin 3 → ℝ³) : EndC :=
  columns (dotTriple e (w 0)) (dotTriple e (w 1)) (dotTriple e (w 2)) - ContinuousLinearMap.id ℂ ℂ³

set_option maxHeartbeats 600000 in
theorem frameCorrectionAt_smooth :
    ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ³) × (Fin 3 → ℝ³) ↦ frameCorrectionAt p.1 p.2) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ³) × (Fin 3 → ℝ³) ↦ dotTriple p.1 (p.2 i)) :=
    dotTriple_smooth.comp (contDiff_fst.prodMk ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ³) i).comp contDiff_snd))
  exact (columns_smooth.comp ((h 0).prodMk ((h 1).prodMk (h 2)))).sub contDiff_const

/-- The nonconstant column converting the tangential primitive to background coordinates. -/
def tangentCorrectionAt (e : Fin 3 → ℝ³) (T : ℝ³) : EndC :=
  columns 0 0 (dotTriple e T - complexTriple 0 1)

theorem tangentCorrectionAt_smooth :
    ContDiff ℝ ∞ (fun p : (Fin 3 → ℝ³) × ℝ³ ↦ tangentCorrectionAt p.1 p.2) := by
  let E := (Fin 3 → ℝ³) × ℝ³
  let v (p : E) := dotTriple p.1 p.2 - complexTriple 0 1
  have hv : ContDiff ℝ ∞ v := dotTriple_smooth.sub contDiff_const
  have hz : ContDiff ℝ ∞ (fun _ : E ↦ (0 : ℂ³)) := contDiff_const
  have hp : ContDiff ℝ ∞ (fun p : E ↦ ((0 : ℂ³),(0 : ℂ³),v p)) := hz.prodMk (hz.prodMk hv)
  change ContDiff ℝ ∞ ((fun p : ℂ³ × ℂ³ × ℂ³ ↦ columns p.1 p.2.1 p.2.2) ∘
    (fun p : E ↦ ((0 : ℂ³),(0 : ℂ³),v p)))
  exact columns_smooth.comp hp

/-- The tangential lift coefficient read from the acceleration and the loop frame. -/
def liftRowAt (e : Fin 3 → ℝ³) (D : ℝ³) (lam : ℝ) : EndC :=
  columns (complexTriple 0 (⟪D, e 0⟫_ℝ / lam)) (complexTriple 0 (⟪D, e 1⟫_ℝ / lam)) 0

theorem liftRowAt_smooth :
    ContDiffOn ℝ ∞ (fun p : (Fin 3 → ℝ³) × ℝ³ × ℝ ↦ liftRowAt p.1 p.2.1 p.2.2) {p | 0 < p.2.2} := by
  have hC : ContDiff ℝ ∞ (fun c : ℝ ↦ complexTriple 0 c) := by
    have h : ContDiff ℝ ∞ (WithLp.toLp 2 : (Fin 3 → ℂ) → ℂ³) :=
      ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℂ)).symm.toContinuousLinearEquiv).contDiff
    refine h.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact Complex.ofRealCLM.contDiff
  let D : Set ((Fin 3 → ℝ³) × ℝ³ × ℝ) := {p | 0 < p.2.2}
  have h (i : Fin 3) : ContDiffOn ℝ ∞
      (fun p : (Fin 3 → ℝ³) × ℝ³ × ℝ ↦ complexTriple 0 (⟪p.2.1, p.1 i⟫_ℝ / p.2.2)) D :=
    hC.comp_contDiffOn (((contDiff_snd.fst.inner ℝ
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ³) i).comp contDiff_fst)).contDiffOn).div
        contDiff_snd.snd.contDiffOn fun p hp ↦ (show 0 < p.2.2 from hp).ne')
  have hzero : ContDiffOn ℝ ∞ (fun _ : (Fin 3 → ℝ³) × ℝ³ × ℝ ↦ (0 : ℂ³)) D := contDiffOn_const
  change ContDiffOn ℝ ∞ ((fun p : ℂ³ × ℂ³ × ℂ³ ↦ columns p.1 p.2.1 p.2.2) ∘
    (fun p : (Fin 3 → ℝ³) × ℝ³ × ℝ ↦ (complexTriple 0 (⟪p.2.1,p.1 0⟫_ℝ / p.2.2),
      complexTriple 0 (⟪p.2.1,p.1 1⟫_ℝ / p.2.2), (0 : ℂ³)))) D
  exact columns_smooth.comp_contDiffOn ((h 0).prodMk ((h 1).prodMk hzero))

/-- Take the three components of a real vector in the background frame. -/
def backgroundComponents (b : Background) (s : ℝ) (v : ℝ³) : ℂ³ :=
  complexTriple !₂[⟪v, b.e₁ s⟫_ℝ, ⟪v, b.e₂ s⟫_ℝ] ⟪v, deriv b.c s⟫_ℝ

theorem backgroundComponents_add (b : Background) (s : ℝ) (v w : ℝ³) :
    backgroundComponents b s (v + w) = backgroundComponents b s v + backgroundComponents b s w := by
  ext i
  fin_cases i <;> simp [backgroundComponents, complexTriple, inner_add_left]

theorem backgroundComponents_smul (b : Background) (s : ℝ) (c : ℝ) (v : ℝ³) :
    backgroundComponents b s (c • v) = (c : ℂ) • backgroundComponents b s v := by
  ext i
  fin_cases i <;> simp [backgroundComponents, complexTriple, real_inner_smul_left]

theorem backgroundComponents_smooth_periodic {L a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {v : ℝ → ℝ³} (hv : IsSmoothPeriodic L v) : IsSmoothPeriodic L (fun s ↦ backgroundComponents b s (v s)) := by
  have ht := (show IsSmoothPeriodic L b.c from ⟨hb.loop.framed.smooth, hb.loop.periodic⟩).deriv
  exact complexTriple_smooth_periodic (variationNormal_smooth_periodic
    ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩ ⟨hb.loop.framed.smooth_snd,hb.loop.periodic_snd⟩ hv)
    ⟨hv.smooth.inner ℝ ht.smooth, fun s ↦ by rw [hv.periodic s,ht.periodic s]⟩

/-- The pointwise change of frame, with the identity removed. -/
def frameCorrection (b : Background) (e₁ e₂ T : ℝ → ℝ³) (s : ℝ) : EndC :=
  columns (backgroundComponents b s (e₁ s)) (backgroundComponents b s (e₂ s)) (backgroundComponents b s (T s)) -
    ContinuousLinearMap.id ℂ ℂ³

/-- The column that converts the lifted tangent, with its constant part removed. -/
def tangentCorrection (b : Background) (T : ℝ → ℝ³) (s : ℝ) : EndC :=
  columns 0 0 (backgroundComponents b s (T s) - complexTriple 0 1)

/-- The row that supplies the right side for the mean-zero tangential primitive. -/
def liftRow (lam : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) (s : ℝ) : EndC :=
  columns (complexTriple 0 (⟪deriv (deriv Γ) s, e₁ s⟫_ℝ / lam))
    (complexTriple 0 (⟪deriv (deriv Γ) s, e₂ s⟫_ℝ / lam)) 0

theorem liftRow_apply (lam : ℝ) (Γ e₁ e₂ : ℝ → ℝ³) (y : ℝ → ℝ²) (β s : ℝ) :
    liftRow lam Γ e₁ e₂ s (complexTriple (y s) β) =
      complexTriple 0 (⟪deriv (deriv Γ) s, frameField e₁ e₂ y s⟫_ℝ / lam) := by
  rw [liftRow, columns_apply, smul_zero, add_zero]
  ext i
  fin_cases i
  · simp [complexTriple]
  · simp [complexTriple]
  · change (y s 0 : ℂ) * ((⟪deriv (deriv Γ) s, e₁ s⟫_ℝ / lam : ℝ) : ℂ) +
      (y s 1 : ℂ) * ((⟪deriv (deriv Γ) s, e₂ s⟫_ℝ / lam : ℝ) : ℂ) =
        ((⟪deriv (deriv Γ) s, frameField e₁ e₂ y s⟫_ℝ / lam : ℝ) : ℂ)
    simp only [frameField, inner_add_right, real_inner_smul_right,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
    ring

theorem frameCorrection_apply (b : Background) (e₁ e₂ T : ℝ → ℝ³) (y : ℝ → ℝ²) (β s : ℝ) :
    complexTriple (y s) β + frameCorrection b e₁ e₂ T s (complexTriple (y s) β) =
      backgroundComponents b s (frameField e₁ e₂ y s + β • T s) := by
  let A := columns (backgroundComponents b s (e₁ s)) (backgroundComponents b s (e₂ s))
    (backgroundComponents b s (T s))
  let z := complexTriple (y s) β
  change z + (A z - z) = _
  calc
    _ = A z := by abel
    _ = _ := by
      dsimp only [A]
      rw [columns_apply, backgroundComponents_add, frameField, backgroundComponents_add,
        backgroundComponents_smul, backgroundComponents_smul, backgroundComponents_smul]
      rfl

theorem tangentCorrection_apply (b : Background) (T : ℝ → ℝ³) (u s : ℝ) :
    tangentCorrection b T s (complexTriple 0 u) =
      backgroundComponents b s (u • T s) - complexTriple 0 u := by
  rw [tangentCorrection, columns_apply, smul_zero, smul_zero, zero_add, zero_add, backgroundComponents_smul, smul_sub]
  congr 1
  ext i
  fin_cases i <;> simp [complexTriple]

theorem frameCorrection_smooth_periodic {L a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {e₁ e₂ T : ℝ → ℝ³} (h₁ : IsSmoothPeriodic L e₁) (h₂ : IsSmoothPeriodic L e₂) (hT : IsSmoothPeriodic L T) :
    IsSmoothPeriodic L (frameCorrection b e₁ e₂ T) := by
  have h := columns_smooth_periodic (backgroundComponents_smooth_periodic hb h₁)
    (backgroundComponents_smooth_periodic hb h₂) (backgroundComponents_smooth_periodic hb hT)
  exact ⟨h.smooth.sub contDiff_const, fun s ↦ by
    unfold frameCorrection
    exact congrArg (· - ContinuousLinearMap.id ℂ ℂ³) (h.periodic s)⟩

theorem tangentCorrection_smooth_periodic {L a : ℝ} {b : Background} (hb : b.IsSmooth L a)
    {T : ℝ → ℝ³} (hT : IsSmoothPeriodic L T) :
    IsSmoothPeriodic L (tangentCorrection b T) := by
  have h := backgroundComponents_smooth_periodic hb hT
  exact columns_smooth_periodic ⟨contDiff_const, fun _ ↦ rfl⟩ ⟨contDiff_const, fun _ ↦ rfl⟩
    ⟨h.smooth.sub contDiff_const, fun s ↦ congrArg (· - complexTriple 0 1) (h.periodic s)⟩

theorem liftRow_smooth_periodic {L lam : ℝ} {Γ e₁ e₂ : ℝ → ℝ³} (hΓ : IsSmoothPeriodic L Γ)
    (h₁ : IsSmoothPeriodic L e₁) (h₂ : IsSmoothPeriodic L e₂) :
    IsSmoothPeriodic L (liftRow lam Γ e₁ e₂) := by
  have h (e : ℝ → ℝ³) (he : IsSmoothPeriodic L e) :
      IsSmoothPeriodic L (fun s ↦ complexTriple 0 (⟪deriv (deriv Γ) s, e s⟫_ℝ / lam)) :=
    complexTriple_smooth_periodic ⟨contDiff_const, fun _ ↦ rfl⟩
      ⟨(hΓ.deriv.deriv.smooth.inner ℝ he.smooth).div_const _, fun s ↦ by
        rw [hΓ.deriv.deriv.periodic s,he.periodic s]⟩
  exact columns_smooth_periodic (h e₁ h₁) (h e₂ h₂) ⟨contDiff_const, fun _ ↦ rfl⟩

theorem recoveryMatrix_lift {L lam a a₀ : ℝ} [Fact (0 < L)] {b : Background} (hb : b.IsSmooth L a₀)
    {Γ e₁ e₂ : ℝ → ℝ³} (F : IsFramedLoop L lam a Γ e₁ e₂) {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w)
    (β : ℝ) :
    let T := framedTangent lam Γ
    let X := fun s ↦ constantSpeedLift L lam Γ (frameField e₁ e₂ w) s + β • T s
    let out := b.variationCoordinates L X
    let R := multiplyField (L := L) (frameCorrection b e₁ e₂ T) +
      OpMatrix.composition (multiplyField (L := L) (tangentCorrection b T))
        (OpMatrix.composition (tangentialPrimitive L) (multiplyField (L := L) (liftRow lam Γ e₁ e₂)))
    (recoveryMatrix R).apply (directionCoeff L w β) = directionCoeff L out.1 out.2 := by
  intro T X out R
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have he₁ : IsSmoothPeriodic L e₁ := ⟨F.framed.smooth_fst,F.periodic_fst⟩
  have he₂ : IsSmoothPeriodic L e₂ := ⟨F.framed.smooth_snd,F.periodic_snd⟩
  have ht : IsSmoothPeriodic L T := ⟨hΓ.deriv.smooth.const_smul _, fun s ↦ by
    change lam⁻¹ • deriv Γ (s+L) = lam⁻¹ • deriv Γ s
    rw [hΓ.deriv.periodic s]⟩
  have hY : IsSmoothPeriodic L (frameField e₁ e₂ w) :=
    ⟨NormalKernel.frameField_smooth F.framed hw.smooth, fun s ↦ by
      unfold frameField
      rw [he₁.periodic s,he₂.periodic s,hw.periodic s]⟩
  let φ (s : ℝ) := ⟪deriv (deriv Γ) s, frameField e₁ e₂ w s⟫_ℝ / lam
  have hφ := NormalKernel.liftSource_smooth_periodic F hw
  let l := meanPrimitive L φ
  have hl : IsSmoothPeriodic L l := ⟨ChartPrimitive.primitive_smooth hφ.smooth,
    ChartPrimitive.primitive_periodic hφ.smooth.continuous hφ.periodic⟩
  have he (s : ℝ) : X s = frameField e₁ e₂ w s + β • T s + l s • T s := by
    have h : (l s / lam) • deriv Γ s = l s • T s := by simp [T, framedTangent, smul_smul, div_eq_mul_inv]
    change frameField e₁ e₂ w s + (l s / lam) • deriv Γ s + β • T s = _
    rw [h, add_right_comm]
  have hX : IsSmoothPeriodic L X := by
    rw [show X = fun s ↦ frameField e₁ e₂ w s + β • T s + l s • T s from funext he]
    exact ⟨(hY.smooth.add (ht.smooth.const_smul _)).add (hl.smooth.smul ht.smooth),
      fun s ↦ by rw [hY.periodic s,ht.periodic s,hl.periodic s]⟩
  have h := recoveryMatrix_apply_coefficients (frameCorrection_smooth_periodic hb he₁ he₂ ht)
    (tangentCorrection_smooth_periodic hb ht) (liftRow_smooth_periodic hΓ he₁ he₂) hw β hφ
    (liftRow_apply lam Γ e₁ e₂ w β)
  let z (s : ℝ) := complexTriple (w s) β
  let d (s : ℝ) := complexTriple 0 (l s)
  let v (s : ℝ) := backgroundComponents b s (X s)
  have heq : (fun s ↦ z s + frameCorrection b e₁ e₂ T s (z s) + tangentCorrection b T s (d s)) = v - d := by
    funext s
    change complexTriple (w s) β + frameCorrection b e₁ e₂ T s (complexTriple (w s) β) +
      tangentCorrection b T s (complexTriple 0 (l s)) = backgroundComponents b s (X s) - complexTriple 0 (l s)
    rw [frameCorrection_apply, tangentCorrection_apply, he, backgroundComponents_add b s (_ + _) (_ • _)]
    abel
  have hd : IsSmoothPeriodic L d := complexTriple_smooth_periodic ⟨contDiff_const, fun _ ↦ rfl⟩ hl
  have hv := backgroundComponents_smooth_periodic hb hX
  have hN := variationNormal_smooth_periodic ⟨hb.loop.framed.smooth_fst,hb.loop.periodic_fst⟩
    ⟨hb.loop.framed.smooth_snd,hb.loop.periodic_snd⟩ hX
  have hc := (show IsSmoothPeriodic L b.c from ⟨hb.loop.framed.smooth,hb.loop.periodic⟩).deriv
  have htan : IsSmoothPeriodic L (fun s ↦ ⟪X s, deriv b.c s⟫_ℝ) :=
    ⟨hX.smooth.inner ℝ hc.smooth, fun s ↦ by rw [hX.periodic s,hc.periodic s]⟩
  refine h.trans ?_
  change meanProjection.apply (AddCircle.fourierCoeff (toCircle L
    fun s ↦ z s + frameCorrection b e₁ e₂ T s (z s) + tangentCorrection b T s (d s))) = _
  rw [heq, toCircle_sub hv hd, coefficients_sub, meanProjection_sub]
  change meanProjection.apply (AddCircle.fourierCoeff (toCircle L
    fun s ↦ complexTriple (variationNormal b.e₁ b.e₂ X s) ⟪X s, deriv b.c s⟫_ℝ)) -
      meanProjection.apply (AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple 0 (l s))) = _
  rw [meanProjection_coefficient hN htan, meanProjection_coefficient ⟨contDiff_const, fun _ ↦ rfl⟩ hl,
    ChartPrimitive.primitive_mean hφ.smooth.continuous]
  change directionCoeff L out.1 out.2 - directionCoeff L 0 0 = _
  rw [directionCoeff_zero, sub_zero]

end GPFilament.Coordinate
