/-
Copyright (c) 2026 Rowan Juneman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rowan Juneman
-/
module

public import GPFilament.Curve.CoordinateLocalAction

/-! # The finite-rank coefficients of the ambient derivative -/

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

theorem loopTangent_retainedField {n : ℕ} (hn : 3 ≤ n) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    loopTangent S (retainedField n u) = loopTangent S u := by
  unfold loopTangent
  rw [frameInput_retainedField S hn hu]

theorem loopFirst_retainedField {n : ℕ} (hn : 3 ≤ n) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    loopFirst S (retainedField n u) = loopFirst S u := by
  unfold loopFirst
  rw [frameInput_retainedField S hn hu]

theorem loopSecond_retainedField {n : ℕ} (hn : 3 ≤ n) {u : Path L InputJet} (hu : u ∈ loopFrameDomain S) :
    loopSecond S (retainedField n u) = loopSecond S u := by
  unfold loopSecond loopFirst loopTangent
  rw [frameInput_retainedField S hn hu]

theorem ambientScalarCoefficient_eval
    {q : Path L InputJet → Path L ℝ³} {u : Path L InputJet} (x : AddCircle L) (y : ℝ²) (ψ : ℝ) :
    ambientScalarCoefficient S q u x (complexTriple y ψ) =
      complexTriple 0 ⟪q u x,y 0 • loopFirst S u x + y 1 • loopSecond S u x + ψ • loopTangent S u x⟫_ℝ := by
  rw [ambientScalarCoefficient,superposition_apply ambientScalarRow_smooth.continuous.continuousOn
    (fun _ ↦ mem_univ _)]
  exact ambientScalarRow_eval _ _ _ _ _ _

theorem graphNormalRead_eval {q : Path L InputJet → Path L ℝ³} {u : Path L InputJet} (x : AddCircle L) :
    graphNormalRead S q u x = readComponents (loopFirst S u x) (loopSecond S u x) (q u x) :=
  superposition_apply readComponents_smooth.continuous.continuousOn (fun _ ↦ mem_univ _) x

theorem speedNormalCoefficient_eval {u : Path L InputJet} (hu : u ∈ localVelocityDomain S)
    (x : AddCircle L) (y : ℝ²) (ψ : ℝ) :
    speedNormalCoefficient S u x (complexTriple y ψ) =
      complexTriple (ψ • ((graphDelta u x / graphSpeedField S u x) • rotR (loopCurvature S u x))) 0 := by
  let D : Set (ℝ × ℝ × ℝ²) := {p | 0 < p.2.1}
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ² ↦ speedNormalAt p.1 p.2.1 p.2.2) D := by
    have hdiv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ² ↦ p.1 / p.2.1) D :=
      contDiff_fst.contDiffOn.div contDiff_snd.fst.contDiffOn fun p hp ↦ (show 0 < p.2.1 from hp).ne'
    have hcol : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ² ↦ complexTriple ((p.1 / p.2.1) • rotR p.2.2) 0) D :=
      complexNormal_smooth.comp_contDiffOn (hdiv.smul (rotR.contDiff.comp contDiff_snd.snd).contDiffOn)
    exact tangentColumn_smooth.comp_contDiffOn hcol
  rw [speedNormalCoefficient,superposition_apply hs.continuousOn (fun _ ↦ hu.1.1.2.1)]
  exact tangentColumn_action _ y ψ

theorem meanTangentNormalCoefficient_eval {u : Path L InputJet} (hu : u ∈ localVelocityDomain S)
    (x : AddCircle L) (y : ℝ²) (ψ : ℝ) :
    meanTangentNormalCoefficient S u x (complexTriple y ψ) =
      complexTriple (ψ • ((graphSpeedField S u x)⁻¹ • graphNormalRead S (ambientVelocitySpatial S) u x)) 0 := by
  let D : Set (ℝ × ℝ²) := {p | 0 < p.1}
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ meanTangentNormalAt p.1 p.2) D := by
    have hinv : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ² ↦ p.1⁻¹) D :=
      contDiff_fst.contDiffOn.inv fun p hp ↦ (show 0 < p.1 from hp).ne'
    exact tangentColumn_smooth.comp_contDiffOn
      (complexNormal_smooth.comp_contDiffOn (hinv.smul contDiff_snd.contDiffOn))
  rw [meanTangentNormalCoefficient,superposition_apply hs.continuousOn (fun _ ↦ hu.1.1.2.1)]
  exact tangentColumn_action _ y ψ

theorem localSpeed_action (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (h : RecoveredGraph S b f g β lam δ 𝔠) (μ : ℝ) :
    let u := input L b f β δ 𝔠
    let v := (retainedField 6 u,shiftedField 6 (by decide) u)
    let e := b.loopFrame L lam f g
    let k := normalCurvature lam (b.graph f g) e.1 e.2
    (multiplierMatrix (speedNormalCoefficient S) v).apply (tangentCoeff L (fun _ ↦ μ)) =
      AddCircle.fourierCoeff (toCircle L fun s ↦ complexTriple ((δ*μ/lam) • rotR (k s)) 0) := by
  intro u v e k
  let z (_ : ℝ) := complexTriple 0 μ
  have hz : IsSmoothPeriodic L z := ⟨contDiff_const,fun _ ↦ rfl⟩
  have hv : v.1 ∈ localVelocityDomain S := localDomain_retained S (by decide) ⟨h.ready,h.loopDomain⟩
  have hM := multiplierMatrix_retained_action (localVelocityDomain_open S) (speedNormalCoefficient_built S)
    (localVelocityDomain_translate S) hb hf (by decide : 6 < 9) hv hz
  change (multiplierMatrix (speedNormalCoefficient S) v).apply (AddCircle.fourierCoeff (toCircle L z)) = _
  rw [hM]
  congr 3
  funext s
  change speedNormalCoefficient S (retainedField 6 u) (s : AddCircle L) (complexTriple 0 μ) = _
  rw [speedNormalCoefficient_eval S hv,graphDelta_retained_eval hb hf,
    loopCurvature_retainedField S (by decide : 3 ≤ 6) h.loopDomain,loopCurvature_actual S hb hf h]
  have hSpeed : graphSpeedField S (retainedField 6 u) (s : AddCircle L) = lam := by
    change S.speed (read L (retainedField 6 u)) = lam
    rw [read_retainedField (by decide : 2 ≤ 6),h.speed]
  rw [hSpeed,smul_smul]
  congr 2
  ring

theorem localMeanTangent_action (hR : 0 < R) (hb : b.IsSmooth L a) (hf : IsSmoothPeriodic L f)
    (hg : IsSmoothPeriodic L g) (h : RecoveredGraph S b f g β lam δ 𝔠) (βw : ℝ) :
    let u := input L b f β δ 𝔠
    let v := (retainedField 6 u,shiftedField 6 (by decide) u)
    let e := b.loopFrame L lam f g
    let Γ := b.graph f g
    let V := constantSpeedLift L lam Γ (loopVelocity L δ 𝔠 lam Γ)
    (multiplierMatrix (meanTangentNormalCoefficient S) v).apply (tangentCoeff L (fun _ ↦ βw)) =
      AddCircle.fourierCoeff (toCircle L fun s ↦
        complexTriple ((βw/lam) • readComponents (e.1 s) (e.2 s) (deriv V s)) 0) := by
  intro u v e Γ V
  let z (_ : ℝ) := complexTriple 0 βw
  have hz : IsSmoothPeriodic L z := ⟨contDiff_const,fun _ ↦ rfl⟩
  have hv : v.1 ∈ localVelocityDomain S := localDomain_retained S (by decide) ⟨h.ready,h.loopDomain⟩
  have hM := multiplierMatrix_retained_action (localVelocityDomain_open S) (meanTangentNormalCoefficient_built S)
    (localVelocityDomain_translate S) hb hf (by decide : 6 < 9) hv hz
  change (multiplierMatrix (meanTangentNormalCoefficient S) v).apply (AddCircle.fourierCoeff (toCircle L z)) = _
  rw [hM]
  congr 3
  funext s
  change meanTangentNormalCoefficient S (retainedField 6 u) (s : AddCircle L) (complexTriple 0 βw) = _
  have hSpeed : graphSpeedField S (retainedField 6 u) (s : AddCircle L) = lam := by
    change S.speed (read L (retainedField 6 u)) = lam
    rw [read_retainedField (by decide : 2 ≤ 6),h.speed]
  have hFrame := (loop_frame_actual S hb h).2 s
  rw [meanTangentNormalCoefficient_eval S hv,hSpeed,graphNormalRead_eval,
    ambientVelocitySpatial_retainedField S (by decide : 4 < 6),loopFirst_retainedField S (by decide : 3 ≤ 6) h.loopDomain,
    loopSecond_retainedField S (by decide : 3 ≤ 6) h.loopDomain,hFrame.2.1,hFrame.2.2,
    ambientVelocitySpatial_actual S hb hf hg hR h,smul_smul,div_eq_mul_inv]

end GPFilament.Coordinate
