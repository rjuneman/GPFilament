/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateConstraint
public import GPFilament.Curve.CoordinateSymbol

/-! # Fourier matrices for the constant-speed lift and scalar projections -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open OpMatrix

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)
local notation "Mat" => OpMatrix ℂ³

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)

/-- Restore all tangential modes of the constant-speed lift in the loop frame. -/
def loopLiftMatrix (L : ℝ) (C : Mat) : Mat :=
  identity + composition (tangentialPrimitive L) C

omit [Fact (0 < L)] in
theorem loopLiftMatrix_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set A}
    {C : A → Mat} (hC : ContDiffOn ℝ ∞ C U) :
    ContDiffOn ℝ ∞ (loopLiftMatrix L ∘ C) U :=
  contDiffOn_const.add (composition_smooth contDiffOn_const hC)

omit [Fact (0 < L)] in
theorem loopLiftMatrix_translate {a : ℝ} {C C' : Mat} (hC : IsTranslate L a C C') :
    IsTranslate L a (loopLiftMatrix L C) (loopLiftMatrix L C') := by
  have hi : IsTranslate L a (identity : Mat) identity := diagonal_translate _ _ L a
  have hJ := composition_translate (tangentialPrimitive_translate (L := L) a) hC
  intro j k
  change identity j k + composition (tangentialPrimitive L) C' j k =
    _ • (identity j k + composition (tangentialPrimitive L) C j k)
  rw [smul_add]
  exact congrArg₂ (· + ·) (hi j k) (hJ j k)

theorem liftRow_apply_action {Γ e₁ e₂ : ℝ → ℝ³} {y : ℝ → ℝ²} {lam a : ℝ}
    (F : IsFramedLoop L lam a Γ e₁ e₂) (hy : IsSmoothPeriodic L y) (β : ℝ) :
    (loopLiftMatrix L (multiplyField (L := L) (liftRow lam Γ e₁ e₂))).apply (directionCoeff L y β) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (y s)
        (β + liftComponent L lam Γ (frameField e₁ e₂ y) s)) := by
  let z (s : ℝ) := complexTriple (y s) β
  let φ (s : ℝ) := ⟪deriv (deriv Γ) s,frameField e₁ e₂ y s⟫_ℝ / lam
  let C := liftRow lam Γ e₁ e₂
  have hq : IsSmoothPeriodic L z := complexTriple_smooth_periodic hy ⟨contDiff_const,fun _ ↦ rfl⟩
  have hΓ : IsSmoothPeriodic L Γ := ⟨F.framed.smooth,F.periodic⟩
  have h₁ : IsSmoothPeriodic L e₁ := ⟨F.framed.smooth_fst,F.periodic_fst⟩
  have h₂ : IsSmoothPeriodic L e₂ := ⟨F.framed.smooth_snd,F.periodic_snd⟩
  have hC : IsSmoothPeriodic L C := liftRow_smooth_periodic hΓ h₁ h₂
  have hY : IsSmoothPeriodic L (frameField e₁ e₂ y) := ⟨NormalKernel.frameField_smooth F.framed hy.smooth,
    fun s ↦ by unfold frameField; rw [hy.periodic s,h₁.periodic s,h₂.periodic s]⟩
  have hφ : IsSmoothPeriodic L φ := ⟨(hΓ.deriv.deriv.smooth.inner ℝ hY.smooth).div_const _,fun s ↦ by
    change ⟪deriv (deriv Γ) (s+L),frameField e₁ e₂ y (s+L)⟫_ℝ / lam = _
    rw [hΓ.deriv.deriv.periodic s,hY.periodic s]⟩
  have hM : (multiplyField (L := L) C).apply (directionCoeff L y β) = tangentCoeff L φ := by
    rw [directionCoeff_eq_coefficient hy,multiplyField,multiplication_action (hC.smooth.of_le (by simp)) hC.periodic hq]
    unfold tangentCoeff
    simp_rw [show ∀ s, C s (z s) = complexTriple 0 (φ s) from liftRow_apply lam Γ e₁ e₂ y β]
  have hB (n : ℤ) : ‖directionCoeff L y β n‖ ≤ ‖toCircle L z‖ := by
    rw [directionCoeff_eq_coefficient hy]
    exact KernelFourier.norm_coefficient_le _ _
  rw [loopLiftMatrix,add_action _ _ hB,identity_action,composition_action _ _ hB,hM]
  rw [show (tangentialPrimitive L).apply (tangentCoeff L φ) =
    tangentCoeff L (meanPrimitive L φ) from tangentialPrimitive_coefficient IsSmoothPeriodic.zero hφ]
  have hd : IsSmoothPeriodic L (meanPrimitive L φ) :=
    ⟨ChartPrimitive.primitive_smooth hφ.smooth,ChartPrimitive.primitive_periodic hφ.smooth.continuous hφ.periodic⟩
  have hz : IsSmoothPeriodic L (fun s ↦ complexTriple 0 (meanPrimitive L φ s)) :=
    complexTriple_smooth_periodic IsSmoothPeriodic.zero hd
  have hsum : toCircle L (fun s ↦ complexTriple (y s) (β + meanPrimitive L φ s)) =
      toCircle L z + toCircle L (fun s ↦ complexTriple 0 (meanPrimitive L φ s)) := by
    apply toCircle_of_pointwise
    intro s
    rw [add_apply,toCircle_apply hq.smooth.continuous hq.periodic,toCircle_apply hz.smooth.continuous hz.periodic]
    ext i
    fin_cases i <;> simp [complexTriple,z]
  change _ = AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple (y s) (β + meanPrimitive L φ s))
  rw [hsum,directionCoeff_eq_coefficient hy]
  funext n
  exact ((KernelFourier.coefficient n).map_add _ _).symm

/-- Scalar product of an ambient coefficient with the fully lifted input. -/
def ambientScalarRow (q e₁ e₂ T : ℝ³) : EndC :=
  columns (complexTriple 0 ⟪q,e₁⟫_ℝ) (complexTriple 0 ⟪q,e₂⟫_ℝ) (complexTriple 0 ⟪q,T⟫_ℝ)

theorem ambientScalarRow_eval (q e₁ e₂ T : ℝ³) (y : ℝ²) (m : ℝ) :
    ambientScalarRow q e₁ e₂ T (complexTriple y m) =
      complexTriple 0 ⟪q,y 0 • e₁ + y 1 • e₂ + m • T⟫_ℝ := by
  rw [ambientScalarRow,columns_apply]
  ext i
  fin_cases i <;> simp [complexTriple,inner_add_right,real_inner_smul_right,Complex.ofReal_add,Complex.ofReal_mul]

theorem ambientScalarRow_smooth :
    ContDiff ℝ ∞ (fun p : ℝ³ × ℝ³ × ℝ³ × ℝ³ ↦ ambientScalarRow p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ ↦ complexTriple 0 x) :=
    (complexTriple_smooth_periodic (L := 0) IsSmoothPeriodic.zero
      ⟨contDiff_id,fun x ↦ add_zero x⟩).smooth
  let P := ℝ³ × ℝ³ × ℝ³ × ℝ³
  have h₁ : ContDiff ℝ ∞ (fun p : P ↦ complexTriple 0 ⟪p.1,p.2.1⟫_ℝ) :=
    h.comp (contDiff_fst.inner ℝ contDiff_snd.fst)
  have h₂ : ContDiff ℝ ∞ (fun p : P ↦ complexTriple 0 ⟪p.1,p.2.2.1⟫_ℝ) :=
    h.comp (contDiff_fst.inner ℝ contDiff_snd.snd.fst)
  have hT : ContDiff ℝ ∞ (fun p : P ↦ complexTriple 0 ⟪p.1,p.2.2.2⟫_ℝ) :=
    h.comp (contDiff_fst.inner ℝ contDiff_snd.snd.snd)
  change ContDiff ℝ ∞ ((fun p : ℂ³ × ℂ³ × ℂ³ ↦ columns p.1 p.2.1 p.2.2) ∘
    fun p : P ↦ (complexTriple 0 ⟪p.1,p.2.1⟫_ℝ,complexTriple 0 ⟪p.1,p.2.2.1⟫_ℝ,
      complexTriple 0 ⟪p.1,p.2.2.2⟫_ℝ))
  exact columns_smooth.comp (h₁.prodMk (h₂.prodMk hT))

def ambientScalarCoefficient (q : Path L InputJet → Path L ℝ³) (u : Path L InputJet) : Path L EndC :=
  superposition univ (fun p : ℝ³ × ℝ³ × ℝ³ × ℝ³ ↦ ambientScalarRow p.1 p.2.1 p.2.2.1 p.2.2.2)
    ((q u).prodMk ((loopFirst S u).prodMk ((loopSecond S u).prodMk (loopTangent S u))))

theorem ambientScalarCoefficient_built {U : Set (Path L InputJet)} (hU : U ⊆ loopFrameDomain S)
    {q : Path L InputJet → Path L ℝ³} (hq : Built U q) : Built U (ambientScalarCoefficient S q) :=
  (Built.global ambientScalarRow_smooth).comp (hq.pair ((loopFirst_built S).mono hU |>.pair
    (((loopSecond_built S).mono hU).pair ((loopTangent_built S).mono hU)))) (mapsTo_univ _ _)

end GPFilament.Coordinate
