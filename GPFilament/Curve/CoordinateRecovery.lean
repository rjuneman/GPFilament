/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLift

/-! # The Fourier matrix of the change from loop to background coordinates -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]

abbrev MultiplierJet := EndC × EndC

/-- Multiply by a coefficient given together with its first spatial derivative. -/
def multiplyField (A : ℝ → EndC) : Mat :=
  multiplication L (toCircle L fun s ↦ (A s, deriv A s))

/-- The first coordinate correction is pointwise. The second passes through the tangential primitive. -/
def recoveryCorrection (L : ℝ) [Fact (0 < L)] (A B C : C(AddCircle L, MultiplierJet)) : Mat :=
  multiplication L A + composition (multiplication L B) (composition (tangentialPrimitive L) (multiplication L C))

theorem composition_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X}
    {P Q : X → Mat} (hP : ContDiffOn ℝ ∞ P D) (hQ : ContDiffOn ℝ ∞ Q D) :
    ContDiffOn ℝ ∞ (fun x ↦ composition (P x) (Q x)) D := by
  have hL : ContDiff ℂ ∞ (fun p : Mat × Mat ↦ composition p.1 p.2) :=
    ((ContinuousLinearMap.contDiff (composition (F := ℂ³))).comp contDiff_fst).clm_apply contDiff_snd
  exact (hL.restrict_scalars ℝ).comp_contDiffOn (hP.prodMk hQ)

theorem recoveryCorrection_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {D : Set X}
    {A B C : X → C(AddCircle L, MultiplierJet)} (hA : ContDiffOn ℝ ∞ A D) (hB : ContDiffOn ℝ ∞ B D)
    (hC : ContDiffOn ℝ ∞ C D) : ContDiffOn ℝ ∞ (fun x ↦ recoveryCorrection L (A x) (B x) (C x)) D := by
  have hm : ContDiff ℝ ∞ (multiplication L) := ContinuousLinearMap.contDiff _
  exact (hm.comp_contDiffOn hA).add
    (composition_smooth (hm.comp_contDiffOn hB) (composition_smooth contDiffOn_const (hm.comp_contDiffOn hC)))

theorem recoveryCorrection_translate (a : ℝ) (A B C : C(AddCircle L, MultiplierJet)) :
    IsTranslate L a (recoveryCorrection L A B C)
      (recoveryCorrection L (translateCircle a A) (translateCircle a B) (translateCircle a C)) := by
  have h₁ := multiplication_translate a A
  have h₂ := composition_translate (multiplication_translate a B)
    (composition_translate (tangentialPrimitive_translate (L := L) a) (multiplication_translate a C))
  intro j k
  let R (B C : C(AddCircle L, MultiplierJet)) :=
    composition (multiplication L B) (composition (tangentialPrimitive L) (multiplication L C))
  change multiplication L (translateCircle a A) j k + R (translateCircle a B) (translateCircle a C) j k =
    _ • (multiplication L A j k + R B C j k)
  rw [smul_add]
  exact congrArg₂ (· + ·) (h₁ j k) (h₂ j k)

omit [Fact (0 < L)] in
private theorem toCircle_add {f g : ℝ → ℂ³} (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) :
    toCircle L (f + g) = toCircle L f + toCircle L g := by
  apply toCircle_of_pointwise
  intro s
  change toCircle L f (s : AddCircle L) + toCircle L g (s : AddCircle L) = f s + g s
  rw [toCircle_apply hf.smooth.continuous hf.periodic, toCircle_apply hg.smooth.continuous hg.periodic]

omit [Fact (0 < L)] in
theorem toCircle_sub {f g : ℝ → ℂ³} (hf : IsSmoothPeriodic L f) (hg : IsSmoothPeriodic L g) :
    toCircle L (f - g) = toCircle L f - toCircle L g := by
  apply toCircle_of_pointwise
  intro s
  change toCircle L f (s : AddCircle L) - toCircle L g (s : AddCircle L) = f s - g s
  rw [toCircle_apply hf.smooth.continuous hf.periodic, toCircle_apply hg.smooth.continuous hg.periodic]

private theorem coefficient_bound (z : ℝ → ℂ³) (n : ℤ) :
    ‖AddCircle.fourierCoeff (toCircle L z) n‖ ≤ ‖toCircle L z‖ :=
  KernelFourier.norm_coefficient_le n _

private theorem coefficients_add (f g : C(AddCircle L, ℂ³)) :
    AddCircle.fourierCoeff (f + g) = AddCircle.fourierCoeff f + AddCircle.fourierCoeff g :=
  funext fun n ↦ (KernelFourier.coefficient n).map_add f g

theorem coefficients_sub (f g : C(AddCircle L, ℂ³)) :
    AddCircle.fourierCoeff (f - g) = AddCircle.fourierCoeff f - AddCircle.fourierCoeff g :=
  funext fun n ↦ (KernelFourier.coefficient n).map_sub f g

private theorem meanProjection_add (V W : ℤ → ℂ³) :
    meanProjection.apply (V + W) = meanProjection.apply V + meanProjection.apply W := by
  funext n
  simp only [meanProjection_apply, Pi.add_apply]
  split <;> simp

theorem meanProjection_sub (V W : ℤ → ℂ³) :
    meanProjection.apply (V - W) = meanProjection.apply V - meanProjection.apply W := by
  funext n
  simp only [meanProjection_apply, Pi.sub_apply]
  split <;> simp

theorem recoveryMatrix_apply_coefficients {A B C : ℝ → EndC}
    (hA : IsSmoothPeriodic L A) (hB : IsSmoothPeriodic L B) (hC : IsSmoothPeriodic L C)
    {y : ℝ → ℝ²} (hy : IsSmoothPeriodic L y) (β : ℝ) {φ : ℝ → ℝ} (hφ : IsSmoothPeriodic L φ)
    (hc : ∀ s, C s (complexTriple (y s) β) = complexTriple 0 (φ s)) :
    (recoveryMatrix (multiplyField (L := L) A +
      composition (multiplyField (L := L) B) (composition (tangentialPrimitive L) (multiplyField (L := L) C)))).apply
      (directionCoeff L y β) =
    meanProjection.apply (AddCircle.fourierCoeff (toCircle L fun s ↦
      complexTriple (y s) β + A s (complexTriple (y s) β) + B s (complexTriple 0 (meanPrimitive L φ s)))) := by
  let z (s : ℝ) := complexTriple (y s) β
  let d (s : ℝ) := complexTriple 0 (meanPrimitive L φ s)
  have hz : IsSmoothPeriodic L z := complexTriple_smooth_periodic hy ⟨contDiff_const, fun _ ↦ rfl⟩
  have hd : IsSmoothPeriodic L d := complexTriple_smooth_periodic
    (⟨contDiff_const, fun _ ↦ rfl⟩ : IsSmoothPeriodic L (fun _ : ℝ ↦ (0 : ℝ²)))
    ⟨ChartPrimitive.primitive_smooth hφ.smooth, ChartPrimitive.primitive_periodic hφ.smooth.continuous hφ.periodic⟩
  let res := ContinuousLinearMap.restrictScalarsIsometry ℂ ℂ³ ℂ³ ℝ ℝ
  have hres : ContDiff ℝ ∞ res := res.contDiff
  have hAz : IsSmoothPeriodic L (fun s ↦ A s (z s)) :=
    ⟨(hres.comp hA.smooth).clm_apply hz.smooth, fun s ↦ by rw [hA.periodic,hz.periodic]⟩
  have hBd : IsSmoothPeriodic L (fun s ↦ B s (d s)) :=
    ⟨(hres.comp hB.smooth).clm_apply hd.smooth, fun s ↦ by rw [hB.periodic,hd.periodic]⟩
  let W := AddCircle.fourierCoeff (toCircle L z)
  have hb (n : ℤ) : ‖W n‖ ≤ ‖toCircle L z‖ := coefficient_bound z n
  have Wproj : meanProjection.apply W = W := (hasMeanMode_iff W).mp (by
    change HasMeanMode (AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (y s) β))
    rw [← directionCoeff_eq_coefficient hy β]
    exact directionCoeff_meanMode y β)
  have hA' := multiplication_action (hA.smooth.of_le (by simp)) hA.periodic hz
  have hC' := multiplication_action (hC.smooth.of_le (by simp)) hC.periodic hz
  have hB' := multiplication_action (hB.smooth.of_le (by simp)) hB.periodic hd
  have hp := tangentialPrimitive_coefficient (⟨contDiff_const, fun _ ↦ rfl⟩ :
    IsSmoothPeriodic L (fun _ : ℝ ↦ (0 : ℝ²))) hφ
  have hCp : (tangentialPrimitive L).apply ((multiplyField (L := L) C).apply W) =
      AddCircle.fourierCoeff (toCircle L d) := by
    rw [multiplyField, hC', show (fun s ↦ C s (z s)) = fun s ↦ complexTriple 0 (φ s) from funext hc]
    exact hp
  let R := multiplyField (L := L) A +
    composition (multiplyField (L := L) B) (composition (tangentialPrimitive L) (multiplyField (L := L) C))
  change (recoveryMatrix R).apply (directionCoeff L y β) = _
  rw [directionCoeff_eq_coefficient hy β]
  change (recoveryMatrix R).apply W = _
  have hrec : (recoveryMatrix R).apply W = meanProjection.apply (W + R.apply W) := by
    rw [recoveryMatrix, add_action _ _ hb, identity_action, meanBlock, composition_action _ _ hb,
      composition_action _ _ hb, meanProjection_add, Wproj]
  have hAz' : IsSmoothPeriodic L (z + fun s ↦ A s (z s)) := ⟨hz.smooth.add hAz.smooth,
    fun s ↦ by simp only [Pi.add_apply, hz.periodic s, hA.periodic s]⟩
  have hcoeff : AddCircle.fourierCoeff (toCircle L fun s ↦ z s + A s (z s) + B s (d s)) =
      W + (AddCircle.fourierCoeff (toCircle L fun s ↦ A s (z s)) +
        AddCircle.fourierCoeff (toCircle L fun s ↦ B s (d s))) := by
    rw [show (fun s ↦ z s + A s (z s) + B s (d s)) =
      (z + fun s ↦ A s (z s)) + fun s ↦ B s (d s) from rfl, toCircle_add hAz' hBd,
      coefficients_add, toCircle_add hz hAz, coefficients_add, add_assoc]
  rw [hrec,hcoeff]
  congr 1
  unfold R
  rw [add_action _ _ hb, composition_action _ _ hb, composition_action _ _ hb, hCp]
  exact congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) hA' hB')

end GPFilament.Coordinate
