/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.NormalKernelTerms
public import GPFilament.Curve.SymbolSequences

/-! # The assembled bounded matrix on the open symbol jet domain -/

@[expose] public section

open Set MeasureTheory Function
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section

namespace GPFilament.NormalKernel

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)
local notation "EndC" => (ℂ² →L[ℂ] ℂ²)
local notation "Mat" => OpMatrix ℂ²

variable {L : ℝ} [Fact (0 < L)]

def matrixOfMultiplication (L : ℝ) [Fact (0 < L)] : C(AddCircle L, EndC × EndC) →L[ℝ] Mat :=
  Classical.choose (exists_spatialPairMultiplication (L := L))

theorem matrixOfMultiplication_translate (a : ℝ) (u : C(AddCircle L, EndC × EndC)) :
    OpMatrix.IsTranslate L a (matrixOfMultiplication L u) (matrixOfMultiplication L (translateCircle a u)) :=
  (Classical.choose_spec (exists_spatialPairMultiplication (L := L))).1 a u

def matrixOfSignedIntegral (L : ℝ) [Fact (0 < L)] : C(Field.OffsetSpace L, EndC × EndC) →L[ℝ] Mat :=
  Classical.choose (exists_spatialPairIntegral (sign_intervalIntegrable (by linarith [Fact.out (p := 0 < L)] : 0 ≤ L/2)))

theorem matrixOfSignedIntegral_translate (a : ℝ) {u u' : C(Field.OffsetSpace L, EndC × EndC)}
    (h : ∀ p : Field.OffsetSpace L, u' p = u (p.1 + (a : AddCircle L), p.2)) :
    OpMatrix.IsTranslate L a (matrixOfSignedIntegral L u) (matrixOfSignedIntegral L u') :=
  (Classical.choose_spec (exists_spatialPairIntegral (sign_intervalIntegrable
    (by linarith [Fact.out (p := 0 < L)] : 0 ≤ L/2)))).1 a u u' h

def matrixProduct : Mat →L[ℂ] Mat →L[ℂ] Mat :=
  Classical.choose (OpMatrix.exists_mul (F := ℂ²))

theorem matrixProduct_bound (P Q : Mat) : ‖matrixProduct P Q‖ ≤ ‖P‖ * ‖Q‖ :=
  (Classical.choose_spec (OpMatrix.exists_mul (F := ℂ²))).2.1 P Q

theorem matrixProduct_apply (P Q : Mat) {w : ℤ → ℂ²} (hw : IsRapid w) :
    (matrixProduct P Q).apply w = P.apply (Q.apply w) :=
  (Classical.choose_spec (OpMatrix.exists_mul (F := ℂ²))).2.2.1 P Q hw

omit [Fact (0 < L)] in
theorem matrixProduct_translate (a : ℝ) {P Q P' Q' : Mat} (hP : OpMatrix.IsTranslate L a P P')
    (hQ : OpMatrix.IsTranslate L a Q Q') :
    OpMatrix.IsTranslate L a (matrixProduct P Q) (matrixProduct P' Q') :=
  (Classical.choose_spec (OpMatrix.exists_mul (F := ℂ²))).2.2.2 L a hP hQ

def matrixProductReal : Mat →L[ℝ] Mat →L[ℝ] Mat :=
  (LinearMap.mk₂ ℝ (fun P Q => matrixProduct P Q)
    (fun P P' Q => by rw [map_add, add_apply])
    (fun r P Q => by rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ)])
    (fun P Q Q' => map_add (matrixProduct P) Q Q')
    (fun r P Q => by rw [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)])).mkContinuous₂
    1 (fun P Q => by
      change ‖matrixProduct P Q‖ ≤ 1 * ‖P‖ * ‖Q‖
      simpa only [one_mul] using matrixProduct_bound P Q)

theorem matrixProduct_smooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}
    {P Q : X → Mat} (hP : ContDiffOn ℝ ∞ P S) (hQ : ContDiffOn ℝ ∞ Q S) :
    ContDiffOn ℝ ∞ (fun u => matrixProduct (P u) (Q u)) S :=
  (matrixProductReal.contDiff.comp_contDiffOn hP).clm_apply hQ

omit [Fact (0 < L)] in
theorem matrixAdd_translate (a : ℝ) {P Q P' Q' : Mat} (hP : OpMatrix.IsTranslate L a P P')
    (hQ : OpMatrix.IsTranslate L a Q Q') :
    OpMatrix.IsTranslate L a (P + Q) (P' + Q') := by
  intro j k
  change P' j k + Q' j k = _ • (P j k + Q j k)
  rw [hP, hQ, smul_add]

def shiftMatrix (L a : ℝ) : Mat := Classical.choose (exists_shiftMatrix (L := L) a)

omit [Fact (0 < L)] in
theorem shiftMatrix_translate (a b : ℝ) : OpMatrix.IsTranslate L b (shiftMatrix L a) (shiftMatrix L a) :=
  (Classical.choose_spec (exists_shiftMatrix (L := L) a)).1 b

omit [Fact (0 < L)] in
theorem shiftMatrix_apply (a : ℝ) (w : ℤ → ℂ²) (n : ℤ) :
    (shiftMatrix L a).apply w n = AddCircle.fourier n (a : AddCircle L) • w n :=
  (Classical.choose_spec (exists_shiftMatrix (L := L) a)).2 w n

def liftDiagonal (L : ℝ) [Fact (0 < L)] : Mat := Classical.choose (exists_liftDiagonal (L := L))

theorem liftDiagonal_translate (a : ℝ) : OpMatrix.IsTranslate L a (liftDiagonal L) (liftDiagonal L) :=
  (Classical.choose_spec (exists_liftDiagonal (L := L))).1 a

theorem liftDiagonal_apply (w : ℤ → ℂ²) (n : ℤ) : (liftDiagonal L).apply w n =
    if n = 0 then !₂[0, w 0 0] else !₂[((L : ℂ) / (2 * Real.pi * Complex.I * n)) * w n 0, 0] :=
  (Classical.choose_spec (exists_liftDiagonal (L := L))).2 w n

def logCorrection : ℝ → Mat := Classical.choose exists_logCorrection

theorem logCorrection_smooth : ContDiff ℝ ∞ logCorrection := (Classical.choose_spec exists_logCorrection).1

omit [Fact (0 < L)] in
theorem logCorrection_translate (a θ : ℝ) : OpMatrix.IsTranslate L a (logCorrection θ) (logCorrection θ) :=
  (Classical.choose_spec exists_logCorrection).2.1 a θ L

theorem logCorrection_apply (θ : ℝ) (w : ℤ → ℂ²) (n : ℤ) :
    (logCorrection θ).apply w n =
      ((cosIntegral (|2 * Real.pi * n + θ| / 2) - Real.log (freqWeight n) : ℝ) : ℂ) • circularProj 1 (w n) +
      ((cosIntegral (|2 * Real.pi * n - θ| / 2) - Real.log (freqWeight n) : ℝ) : ℂ) • circularProj (-1) (w n) :=
  (Classical.choose_spec exists_logCorrection).2.2 θ w n

namespace KernelFamily

def sliceMap (h : Field.HalfPeriod L) : C(AddCircle L, Field.OffsetSpace L) :=
  ⟨fun x => (x,h), continuous_id.prodMk continuous_const⟩

def localMatrix (P : KernelFamily L EndC) (h : Field.HalfPeriod L) (u : C(AddCircle L, SymbolJet)) : Mat :=
  matrixOfMultiplication L ((P.val u).comp (sliceMap h))

def signedMatrix (P : KernelFamily L EndC) (u : C(AddCircle L, SymbolJet)) : Mat :=
  matrixOfSignedIntegral L (P.val u)

theorem localMatrix_smooth (P : KernelFamily L EndC) (h : Field.HalfPeriod L) :
    ContDiffOn ℝ ∞ (P.localMatrix h) (symbolDomain L) := by
  let A : C(Field.OffsetSpace L, EndC × EndC) →L[ℝ] Mat :=
    (matrixOfMultiplication L).comp ((sliceMap h).compCLM ℝ (EndC × EndC))
  exact A.contDiff.comp_contDiffOn P.smooth

theorem signedMatrix_smooth (P : KernelFamily L EndC) : ContDiffOn ℝ ∞ P.signedMatrix (symbolDomain L) := by
  let A : C(Field.OffsetSpace L, EndC × EndC) →L[ℝ] Mat := matrixOfSignedIntegral L
  exact A.contDiff.comp_contDiffOn P.smooth

theorem localMatrix_translate (P : KernelFamily L EndC) (h : Field.HalfPeriod L) (a : ℝ)
    {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) :
    OpMatrix.IsTranslate L a (P.localMatrix h u) (P.localMatrix h (translateCircle a u)) := by
  have he : (P.val (translateCircle a u)).comp (sliceMap h) =
      translateCircle a ((P.val u).comp (sliceMap h)) := ContinuousMap.ext fun x => P.translate a hu (x,h)
  unfold localMatrix
  rw [he]
  exact matrixOfMultiplication_translate a _

theorem signedMatrix_translate (P : KernelFamily L EndC) (a : ℝ)
    {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) :
    OpMatrix.IsTranslate L a (P.signedMatrix u) (P.signedMatrix (translateCircle a u)) :=
  matrixOfSignedIntegral_translate a (P.translate a hu)

end KernelFamily

open KernelFamily

/-- The bounded part of the linearised normal field in the periodic frame. -/
def normalRemainder (u : C(AddCircle L, SymbolJet)) : Mat :=
  shiftedNormal.signedMatrix u + localNormal.localMatrix offsetZero u +
    matrixProduct (endpoint.complexEndFamily.localMatrix offsetPos u) (shiftMatrix L (L/2)) +
    matrixProduct (endpoint.complexEndFamily.localMatrix offsetNeg u) (shiftMatrix L (-(L/2))) +
    matrixProduct (shiftedLift.signedMatrix u + localLift.localMatrix offsetZero u)
      (matrixProduct (liftDiagonal L) (liftSource.localMatrix offsetZero u)) +
    matrixProduct (logMatrix.localMatrix offsetZero u) (logCorrection (L * symbolConnection u))

theorem normalRemainder_smooth : ContDiffOn ℝ ∞ (normalRemainder (L := L)) (symbolDomain L) := by
  unfold normalRemainder
  exact (((((shiftedNormal.signedMatrix_smooth.add (localNormal.localMatrix_smooth offsetZero)).add
    (matrixProduct_smooth (endpoint.complexEndFamily.localMatrix_smooth offsetPos) contDiffOn_const)).add
    (matrixProduct_smooth (endpoint.complexEndFamily.localMatrix_smooth offsetNeg) contDiffOn_const)).add
    (matrixProduct_smooth (shiftedLift.signedMatrix_smooth.add (localLift.localMatrix_smooth offsetZero))
      (matrixProduct_smooth contDiffOn_const (liftSource.localMatrix_smooth offsetZero)))).add
    (matrixProduct_smooth (logMatrix.localMatrix_smooth offsetZero)
      (logCorrection_smooth.comp_contDiffOn (contDiff_const.mul (symbolConnection (L := L)).contDiff).contDiffOn)))

theorem normalRemainder_translate (a : ℝ) {u : C(AddCircle L, SymbolJet)} (hu : u ∈ symbolDomain L) :
    OpMatrix.IsTranslate L a (normalRemainder u) (normalRemainder (translateCircle a u)) := by
  unfold normalRemainder
  rw [symbolConnection_translate u a]
  apply matrixAdd_translate a _ (matrixProduct_translate a (logMatrix.localMatrix_translate offsetZero a hu) (logCorrection_translate a _))
  apply matrixAdd_translate a _ (matrixProduct_translate a (matrixAdd_translate a (shiftedLift.signedMatrix_translate a hu)
    (localLift.localMatrix_translate offsetZero a hu)) (matrixProduct_translate a (liftDiagonal_translate a)
    (liftSource.localMatrix_translate offsetZero a hu)))
  apply matrixAdd_translate a _ (matrixProduct_translate a (endpoint.complexEndFamily.localMatrix_translate offsetNeg a hu)
    (shiftMatrix_translate (-(L/2)) a))
  apply matrixAdd_translate a _ (matrixProduct_translate a (endpoint.complexEndFamily.localMatrix_translate offsetPos a hu)
    (shiftMatrix_translate (L/2) a))
  exact matrixAdd_translate a (shiftedNormal.signedMatrix_translate a hu) (localNormal.localMatrix_translate offsetZero a hu)

end GPFilament.NormalKernel
