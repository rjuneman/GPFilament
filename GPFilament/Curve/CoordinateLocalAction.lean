/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocalActual
public import GPFilament.Curve.CoordinateMultiplierActual

/-! # The action of the local bounded block on Fourier coefficients -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff InnerProductSpace Matrix

namespace GPFilament.Coordinate

open FieldChart FieldRecovery FieldMaps
open NormalKernel hiding columns

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "ℂ³" => EuclideanSpace ℂ (Fin 3)
local notation "EndC" => (ℂ³ →L[ℂ] ℂ³)

variable {L : ℝ} [Fact (0 < L)]
variable {r σ R K : ℝ} (S : Solver L r σ (R+1) K)
variable {a δ 𝔠 β lam : ℝ} {b : Background} {f : ℝ → ℝ²} {g : ℝ → ℝ}

theorem localDomain_retained {m : ℕ} (hm : 4 ≤ m) {u : Path L InputJet} (hu : u ∈ localVelocityDomain S) :
    retainedField m u ∈ localVelocityDomain S :=
  ⟨(ready_retainedField_iff S hm u).mpr hu.1,
    (frameDomain_retainedField_iff S (by omega : 3 ≤ m) u).mpr hu.2⟩

theorem normalMultiplicationCoefficient_eval {u : Path L InputJet} (hu : u ∈ localVelocityDomain S)
    (x : AddCircle L) :
    let p := normalCoefficientInput S u x
    normalMultiplicationCoefficient S u x = localNormalAt (p.1 0) (p.1 1) (p.1 2) (p.1 3) p.2.1 :=
  superposition_apply localNormalAt_smooth.continuousOn (normalCoefficientInput_mem S hu) x

theorem normalPrimitiveCoefficient_eval {u : Path L InputJet} (hu : u ∈ localVelocityDomain S)
    (x : AddCircle L) :
    let p := normalCoefficientInput S u x
    normalPrimitiveCoefficient S u x = localPrimitiveAt (p.1 0) (p.1 2) (p.1 3) p.2.1 p.2.2 :=
  superposition_apply localPrimitiveAt_smooth.continuousOn (normalCoefficientInput_mem S hu) x

omit [Fact (0 < L)] in
theorem tangentColumn_action (w y : ℝ²) (ψ : ℝ) :
    columns 0 0 (complexTriple w 0) (complexTriple y ψ) = complexTriple (ψ • w) 0 := by
  rw [columns_apply,smul_zero,smul_zero,zero_add,zero_add]
  ext i
  fin_cases i <;> simp [complexTriple,PiLp.smul_apply,Complex.ofReal_mul,smul_eq_mul]

theorem localNormal_action (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {w : ℝ → ℝ²} (hw : IsSmoothPeriodic L w) (βw : ℝ) :
    let u := input L b f β δ 𝔠
    let v := (retainedField 6 u,shiftedField 6 (by decide) u)
    let e := b.loopFrame L lam f g
    let k := normalCurvature lam (b.graph f g) e.1 e.2
    let a := frameConnection e.1 e.2 0
    let c := binormalFactorAt (L := L) (δ,lam,𝔠)
    let A := liftComponent L lam (b.graph f g) (loopVelocity L δ 𝔠 lam (b.graph f g))
    (multiplierMatrix (normalMultiplicationCoefficient S) v).apply (directionCoeff L w βw) =
      AddCircle.fourierCoeff (toCircle L fun s ↦
        complexTriple (c • (⟪k s,w s⟫_ℝ • rotR (k s)) + (A s*a/lam) • rotR (w s)) 0) := by
  intro u v e k a' c A
  have hv : v.1 ∈ localVelocityDomain S := localDomain_retained S (by decide) ⟨h.ready,h.loopDomain⟩
  let z (s : ℝ) := complexTriple (w s) βw
  have hz : IsSmoothPeriodic L z := complexTriple_smooth_periodic hw ⟨contDiff_const,fun _ ↦ rfl⟩
  rw [directionCoeff_eq_coefficient hw]
  have hM := multiplierMatrix_retained_action (localVelocityDomain_open S) (normalMultiplicationCoefficient_built S)
    (localVelocityDomain_translate S) hb hf (by decide : 6 < 9) hv hz
  change (multiplierMatrix (normalMultiplicationCoefficient S) v).apply (AddCircle.fourierCoeff (toCircle L z)) = _
  rw [hM]
  congr 3
  funext s
  rw [normalMultiplicationCoefficient_eval S hv,normalCoefficientInput_actual S hR hb hf hg h
    (by decide : 4 ≤ 6)]
  exact localNormalAt_eval c a' (A s) lam (k s) (w s) βw

theorem localPrimitive_action (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠)
    {φ : ℝ → ℝ} (hφ : IsSmoothPeriodic L φ) :
    let u := input L b f β δ 𝔠
    let v := (retainedField 6 u,shiftedField 6 (by decide) u)
    let e := b.loopFrame L lam f g
    let k := normalCurvature lam (b.graph f g) e.1 e.2
    let a := frameConnection e.1 e.2 0
    let c := binormalFactorAt (L := L) (δ,lam,𝔠)
    let A := liftComponent L lam (b.graph f g) (loopVelocity L δ 𝔠 lam (b.graph f g))
    (multiplierMatrix (normalPrimitiveCoefficient S) v).apply (tangentCoeff L φ) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple
        (φ s • ((c/lam) • rotR (covariantDeriv a k s) + A s • k s)) 0) := by
  intro u v e k a' c A
  have hv : v.1 ∈ localVelocityDomain S := localDomain_retained S (by decide) ⟨h.ready,h.loopDomain⟩
  let z (s : ℝ) := complexTriple 0 (φ s)
  have hz : IsSmoothPeriodic L z := complexTriple_smooth_periodic IsSmoothPeriodic.zero hφ
  have hM := multiplierMatrix_retained_action (localVelocityDomain_open S) (normalPrimitiveCoefficient_built S)
    (localVelocityDomain_translate S) hb hf (by decide : 6 < 9) hv hz
  change (multiplierMatrix (normalPrimitiveCoefficient S) v).apply (AddCircle.fourierCoeff (toCircle L z)) = _
  rw [hM]
  congr 3
  funext s
  rw [normalPrimitiveCoefficient_eval S hv,normalCoefficientInput_actual S hR hb hf hg h
    (by decide : 4 ≤ 6)]
  exact tangentColumn_action _ 0 _

end GPFilament.Coordinate
